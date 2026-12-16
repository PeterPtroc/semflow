From Coq Require Import List ZArith Lia Strings.String.
From compcert Require Import AST Ctypes Clight Memory Memdata Values Integers Maps Errors.
From SemFlow Require Import ProcessCore ProcessSleep WriteVectors.
From SemFlow Require TraceClight.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition iovec_layout (env : composite_env) :=
  option_map (fun co => (co_sizeof co,
    field_offset env TraceClight._iov_base (co_members co),
    field_offset env TraceClight._iov_len (co_members co)))
    (PTree.get TraceClight._iovec env).

Definition linux_iovec_layout := Some (16, @OK (Z * bitfield) (0, Full), @OK (Z * bitfield) (8, Full)).

Theorem generated_iovec_layout :
  iovec_layout (prog_comp_env TraceClight.prog) = linux_iovec_layout.
Proof. vm_compute. reflexivity. Qed.

Theorem linked_iovec_layout p : ProgramLink.linked = Some p ->
  iovec_layout (prog_comp_env p) = linux_iovec_layout.
Proof.
  assert (option_map (fun program => iovec_layout (prog_comp_env program)) ProgramLink.linked =
          Some linux_iovec_layout) as Layout by (vm_compute; reflexivity).
  intro Linked. now rewrite Linked in Layout; inversion Layout.
Qed.

(* LP64 Linux iovec, two 8-byte fields. This decoder reads the explicit
   payload length, including any zero byte inside the range. *)
Fixpoint plain_bytes (values : list memval) : option (list byte) :=
  match values with
  | [] => Some []
  | Byte b :: tail => option_map (cons b) (plain_bytes tail)
  | _ => None
  end.

Fixpoint read_write_vectors m table offset (count : nat) : option (list (list byte)) :=
  match count with
  | O => Some []
  | S remaining =>
      match Mem.load Mptr m table offset, Mem.load Mint64 m table (offset + 8) with
      | Some (Vptr b start), Some (Vlong n) =>
          match Mem.loadbytes m b (Ptrofs.unsigned start) (Int64.unsigned n),
                read_write_vectors m table (offset + 16) remaining with
          | Some payload, Some tail => option_map (fun bytes => bytes :: tail) (plain_bytes payload)
          | _, _ => None
          end
      | _, _ => None
      end
  end.

Lemma plain_bytes_length values bytes : plain_bytes values = Some bytes ->
  List.length bytes = List.length values.
Proof.
  revert bytes. induction values as [|head tail IH]; intros bytes H.
  - injection H as <-. reflexivity.
  - destruct head as [|b|mv q i]; cbn [plain_bytes] in H; try discriminate.
    destruct (plain_bytes tail) as [suffix |] eqn:Tail; cbn in H; [|discriminate].
    injection H as <-. cbn. f_equal. eapply IH. reflexivity.
Qed.

Theorem write_vector_count m b ofs n vectors : read_write_vectors m b ofs n = Some vectors ->
  List.length vectors = n.
Proof.
  revert ofs vectors. induction n as [|n IH]; intros ofs vectors H; cbn [read_write_vectors] in H.
  { injection H as <-. reflexivity. }
  destruct (Mem.load Mptr m b ofs) as [[| | | | |target at_ofs]|] eqn:Base; try discriminate.
  destruct (Mem.load Mint64 m b (ofs + 8)) as [[| |len| | |]|] eqn:Len; try discriminate.
  destruct (Mem.loadbytes m target (Ptrofs.unsigned at_ofs) (Int64.unsigned len)) as [payload |] eqn:Data;
    try discriminate.
  destruct (read_write_vectors m b (ofs + 16) n) as [tail |] eqn:Tail; try discriminate.
  destruct (plain_bytes payload) as [front |] eqn:Bytes; cbn in H; [|discriminate].
  injection H as <-. cbn. f_equal. eapply IH. exact Tail.
Qed.

(* This fragment starts with a decoded live descriptor for a regular file
   at the end offset, with no external writers in the covered execution.
   The parent/open/descriptor projection is a separate obligation. The
   kernel may short-write. EINTR occurs before any transfer. The failure
   branch covers regular buffered I/O errors that transfer no bytes. *)
Inductive writev_outcome : Type :=
| Transferred (n : nat)
| WritevInterrupted
| WritevFailed (error : Z).
Definition classify_writev ret :=
  match ret with
  | Transferred n => BytesWritten n
  | WritevInterrupted => Interrupted
  | WritevFailed _ => WriteError
  end.

Inductive transfer (pr : Process) (m : mem) (vectors : list (list byte)) (out : list byte) :
  writev_outcome -> val -> mem -> list byte -> Prop :=
| TransferBytes n :
    (n <= List.length (List.concat vectors))%nat -> Z.of_nat n <= Int64.max_signed ->
    transfer pr m vectors out (Transferred n) (Vlong (Int64.repr (Z.of_nat n))) m
      (out ++ firstn n (List.concat vectors))
| TransferInterrupted m' :
    set_errno pr m 4 = Some m' ->
    transfer pr m vectors out WritevInterrupted (Vlong Int64.mone) m' out
| TransferError err m' :
    0 < err <= Int.max_signed -> err <> 4 -> set_errno pr m err = Some m' ->
    transfer pr m vectors out (WritevFailed err) (Vlong Int64.mone) m' out.

Inductive regular_file_writev pr fd out :
  Clight.state -> writev_outcome -> Clight.state -> list byte -> Prop :=
| RegularFileWritev sg args ret cc table offset count k m m' vectors result return_value out' :
    1 <= Int.signed count <= 1024 ->
    read_write_vectors m table (Ptrofs.unsigned offset) (Z.to_nat (Int.signed count)) = Some vectors ->
    transfer pr m vectors out result return_value m' out' ->
    regular_file_writev pr fd out
      (syscall "writev"%string sg args ret cc [Vint fd; Vptr table offset; Vint count] k m)
      result (Returnstate return_value k m') out'.

(* The application must prove its next pending-vector view is the one
   in write_step. This theorem checks the external byte effect of the
   actual call on that view. No whole-program file state is defined here. *)
Lemma transfer_preserves_prefix pr m vectors out result rv m' out' expected :
  transfer pr m vectors out result rv m' out' -> vectors <> [] ->
  prefix_invariant expected (Pending vectors) out ->
  exists state', write_step (Pending vectors) out (classify_writev result) state' out' /\
                 prefix_invariant expected state' out'.
Proof.
  intros Call Nonempty Inv.
  assert (exists state', write_step (Pending vectors) out (classify_writev result) state' out') as E.
  { destruct Call; cbn [classify_writev].
    - destruct n as [|n].
      + exists Failed. cbn [firstn]. rewrite app_nil_r. now constructor.
      + eexists. apply WritePositive. lia.
    - exists (Pending vectors). now constructor.
    - exists Failed. now constructor. }
  destruct E as [state' Step]. exists state'. exact (conj Step (write_step_preserves_written_prefix _ _ _ _ _ _ Inv Step)).
Qed.

Theorem writev_obeys_prefix_step pr fd out expected result s' out' table offset count sg args ret cc k m vectors :
  regular_file_writev pr fd out
    (syscall "writev"%string sg args ret cc [Vint fd; Vptr table offset; Vint count] k m)
    result s' out' ->
  read_write_vectors m table (Ptrofs.unsigned offset) (Z.to_nat (Int.signed count)) = Some vectors ->
  prefix_invariant expected (Pending vectors) out ->
  exists state', write_step (Pending vectors) out (classify_writev result) state' out' /\
                 prefix_invariant expected state' out'.
Proof.
  intros Call Decoded Inv. inversion Call; subst.
  assert (vectors0 = vectors) as -> by congruence.
  eapply transfer_preserves_prefix; [eassumption | | exact Inv].
  intro Empty. pose proof (write_vector_count _ _ _ _ _ Decoded) as Count.
  rewrite Empty in Count. cbn in Count. lia.
Qed.

Record OutputFile := output_file {
  file_owner : positive;
  file_descriptor : int;
  file_contents : list byte
}.
Record FileHost := file_host {
  file_timed_host : TimedHost;
  file_output : OutputFile
}.
Inductive FileEvent := FileTimedEvent (op : TimedEvent) | FileWritev (result : writev_outcome).

(* Extend the timed scheduler during serialization of the open, truncated
   output. Opening, descriptor lifetime and closing still need transitions
   in the program's pre- and post-serialization phases. *)
Inductive production_file_step transition : FileHost -> FileEvent -> FileHost -> Prop :=
| ScheduledTimed w w' out op :
    timed_step transition w op w' ->
    production_file_step transition (file_host w out) (FileTimedEvent op) (file_host w' out)
| ScheduledWritev w now sleeps out pr original synchronized result returned bytes shared :
    PTree.get (file_owner out) sleeps = None ->
    PTree.get (file_owner out) (processes w) = Some pr -> life pr = Running original ->
    import_shared (mapping w) (state_mem original) = Some synchronized ->
    regular_file_writev pr (file_descriptor out) (file_contents out)
      (with_mem original synchronized) result returned bytes ->
    export_shared (mapping w) (state_mem returned) = Some shared ->
    production_file_step transition (file_host (timed_host w now sleeps) out) (FileWritev result)
      (file_host
        (timed_host
          (update_life (host (processes w) shared (semaphore_set w) (adjustments w))
             (file_owner out) pr (Running returned))
          now sleeps)
        (output_file (file_owner out) (file_descriptor out) bytes)).

Definition output_clight_fragment := production_file_step clight_internal_step.

Theorem ordinary_file_step_preserves_output transition before op after :
  production_file_step transition before (FileTimedEvent op) after ->
  file_output before = file_output after.
Proof. now inversion 1. Qed.

Theorem file_step_monotone transition before op after :
  production_file_step transition before op after ->
  monotonic_now (file_timed_host before) <= monotonic_now (file_timed_host after).
Proof. destruct 1; cbn; [eapply timed_step_monotone; eassumption | lia]. Qed.

Theorem file_step_preserves_live_sleepers transition before op after :
  production_file_step transition before op after ->
  pending_sleeps_live (file_timed_host before) -> pending_sleeps_live (file_timed_host after).
Proof.
  destruct 1 as [w w' out op Step | w now sleeps out pr original synchronized result returned bytes shared Idle].
  - cbn. exact (timed_step_preserves_live_sleepers _ _ _ _ Step).
  - intros Live pid req Waiting. cbn in Waiting. destruct (Live pid req Waiting) as [Began (p & s & Present & Active)].
    assert (pid <> file_owner out) as Other by congruence.
    split; [exact Began |]. exists p, s. split; [|exact Active].
    cbn [file_timed_host timed_process_host update_life replace_processes processes]. now rewrite PTree.gso.
Qed.

Theorem production_writev_reads_pending_vectors transition before result after :
  production_file_step transition before (FileWritev result) after ->
  file_owner (file_output after) = file_owner (file_output before) /\
  file_descriptor (file_output before) = file_descriptor (file_output after) /\
  exists count vectors,
    (1 <= count <= 1024)%nat /\ List.length vectors = count /\
    forall expected, prefix_invariant expected (Pending vectors) (file_contents (file_output before)) ->
    exists state', write_step (Pending vectors) (file_contents (file_output before)) (classify_writev result)
                           state' (file_contents (file_output after)) /\
                   prefix_invariant expected state' (file_contents (file_output after)).
Proof.
  intro S. inversion S; subst; cbn [file_output file_owner file_descriptor file_contents].
  match goal with W : regular_file_writev _ _ _ _ _ _ _ |- _ => inversion W; subst end.
  repeat split.
  exists (Z.to_nat (Int.signed count)), vectors.
  split; [lia |]. split; [eapply write_vector_count; eassumption |].
  intros expected Inv. eapply transfer_preserves_prefix; [eassumption | | exact Inv].
  intro Empty. match goal with D : read_write_vectors _ _ _ _ = Some vectors |- _ =>
    pose proof (write_vector_count _ _ _ _ _ D) as Count end.
  rewrite Empty in Count. cbn in Count. lia.
Qed.
