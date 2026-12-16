From Coq Require Import List ZArith Lia Strings.String.
From compcert Require Import AST Clight Clightdefs Ctypes Globalenvs Integers Maps Memory Values Errors.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require MainClight ProductionLibc ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition sigset_type := Tstruct MainClight.__209 noattr.
Definition action_type := Tstruct MainClight._sigaction__1 noattr.
Definition sigemptyset_fn : Clight.fundef := External
  (EF_external "sigemptyset"%string (mksignature [AST.Xptr] AST.Xint cc_default))
  [tptr sigset_type] tint cc_default.
Definition sigaction_fn : Clight.fundef := External
  (EF_external "sigaction"%string (mksignature [AST.Xint; AST.Xptr; AST.Xptr] AST.Xint cc_default))
  [tint; tptr action_type; tptr action_type] tint cc_default.
Definition sigemptyset_request ptr k m := Callstate sigemptyset_fn [ptr] k m.
Definition sigaction_request ptr k m := Callstate sigaction_fn [int_arg 17; ptr; Vnullptr] k m.

Definition signal_layout (program : Clight.program) :=
  let env := prog_comp_env program in
  match PTree.get MainClight._sigaction__1 env, PTree.get MainClight.__209 env,
        PTree.get MainClight.__848 env with
  | Some action, Some mask, Some handler =>
      Some (co_sizeof mask, co_sizeof action,
        map (fun id => field_offset env id (co_members action))
            [MainClight.___sigaction_handler; MainClight._sa_mask; MainClight._sa_flags],
        field_offset env MainClight.___val (co_members mask),
        union_field_offset env MainClight._sa_handler (co_members handler))
  | _, _, _ => None
  end.

Theorem generated_signal_setup_declarations :
  PTree.get MainClight._sigemptyset (prog_defmap MainClight.prog) = Some (Gfun sigemptyset_fn) /\
  PTree.get MainClight._sigaction (prog_defmap MainClight.prog) = Some (Gfun sigaction_fn).
Proof. vm_compute. split; reflexivity. Qed.

Theorem linked_signal_setup_layout program : ProgramLink.linked = Some program ->
  signal_layout program = Some (128, 152, [OK (0, Full); OK (8, Full); OK (136, Full)],
    OK (0, Full), OK (0, Full)).
Proof.
  assert (Computed : option_map signal_layout ProgramLink.linked =
    Some (Some (128, 152, [OK (0, Full); OK (8, Full); OK (136, Full)],
      OK (0, Full), OK (0, Full)))) by (vm_compute; reflexivity).
  intro Linked. rewrite Linked in Computed. now injection Computed.
Qed.

(* The AArch64 Linux kernel mask occupies the first word of the glibc
   object. sigemptyset clears that word. With no handler, flags or old
   action destination, only that word is used by this sigaction request. *)
Definition default_child_action m b ofs :=
  Mem.load Mptr m b ofs = Some Vnullptr /\
  Mem.load Mint64 m b (ofs + 8) = Some (Vlong Int64.zero) /\
  Mem.load Mint32 m b (ofs + 136) = Some (int_arg 0).

Inductive signal_setup_reply p (configured : bool) :
  state -> ExternalReply -> state -> bool -> Prop :=
| ClearSignalSet b ofs k m m' :
    Mem.store Mint64 m b (Ptrofs.unsigned ofs) (Vlong Int64.zero) = Some m' ->
    signal_setup_reply p configured (sigemptyset_request (Vptr b ofs) k m) ExternalOK
      (Returnstate (int_arg 0) k m') configured
| NullSignalSet k m m' :
    set_errno p m 22 = Some m' ->
    signal_setup_reply p configured (sigemptyset_request Vnullptr k m) ExternalFailed
      (Returnstate (int_arg (-1)) k m') configured
| InstallChildAction b ofs k m :
    default_child_action m b (Ptrofs.unsigned ofs) ->
    signal_setup_reply p configured (sigaction_request (Vptr b ofs) k m) ExternalOK
      (Returnstate (int_arg 0) k m) true.

Theorem verified_sigemptyset_initializes_action p configured k m b ofs :
  Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8)) = Ptrofs.unsigned ofs + 8 ->
  Mem.valid_access m Mint64 b (Ptrofs.unsigned ofs + 8) Writable ->
  Mem.load Mptr m b (Ptrofs.unsigned ofs) = Some Vnullptr ->
  Mem.load Mint32 m b (Ptrofs.unsigned ofs + 136) = Some (int_arg 0) ->
  exists m', signal_setup_reply p configured
    (sigemptyset_request (Vptr b (Ptrofs.add ofs (Ptrofs.repr 8))) k m) ExternalOK
    (Returnstate (int_arg 0) k m') configured /\
    default_child_action m' b (Ptrofs.unsigned ofs).
Proof.
  intros Mask Writable Handler Flags.
  destruct (Mem.valid_access_store _ _ _ _ (Vlong Int64.zero) Writable) as [m' Store].
  exists m'. split.
  - apply ClearSignalSet. now rewrite Mask.
  - unfold default_child_action. split.
    + erewrite Mem.load_store_other; [exact Handler | exact Store |].
      right; left. change (Ptrofs.unsigned ofs + 8 <= Ptrofs.unsigned ofs + 8). lia.
    + split.
      * exact (Mem.load_store_same _ _ _ _ _ _ Store).
      * erewrite Mem.load_store_other; [exact Flags | exact Store |].
        right; right. cbn [size_chunk]. lia.
Qed.

Definition after_signal_setup s pid p returned view configured :=
  let w := host_of s in
  let w' := update_life (host (processes w) view (semaphore_set w) (adjustments w)) pid p (Running returned) in
  production_state (merge_runtime s (Some pid) (timed_host w' (monotonic_now (runtime s)) (pending_sleeps (runtime s))))
    (launch s) (active_output s) (disk_input s) (disk_output s) (acquired_resources s)
    (output_handle s) (libc s) (timeline s) configured (pending_sigkills s) (root_mapping_detached s).

Inductive scheduled_signal_setup : positive -> ExternalReply -> ProductionState -> ProductionState -> Prop :=
| ScheduleSignalSetup s pid p before imported reply after view configured :
    pid = root_pid (launch s) -> current_process s pid = Some p -> life p = Running before ->
    import_shared (visible_mapping s (Some pid)) (state_mem before) = Some imported ->
    signal_setup_reply p (sigchld_configured s) (with_mem before imported) reply after configured ->
    export_shared (visible_mapping s (Some pid)) (state_mem after) = Some view ->
    scheduled_signal_setup pid reply s (after_signal_setup s pid p after view configured).

Definition integrate_signal_setup ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => scheduled_signal_setup pid reply s s' \/ external_call ext program pid reply s s').

Definition integrate_signal_libc_files ext :=
  integrate_signal_setup (ProductionLibc.integrate_libc_files ext).

Theorem scheduled_signal_setup_projects program ext pid reply s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> scheduled_signal_setup pid reply s s' ->
  production_step program (integrate_signal_setup ext) s (ExternalEvent pid reply) s'.
Proof.
  intros Idle Step. inversion Step as
    [s0 pid0 p before imported reply0 after view configured Owner Found Life Imported Call Exported]; subst s0 pid0 reply0 s'.
  assert (Pending : exists ef args ret cc operands k m, before = Callstate (External ef args ret cc) operands k m).
  { destruct before; inversion Call; subst; repeat eexists. }
  destruct Pending as (ef & args & ret & cc & operands & k & m & ->).
  eapply ProductionExternal; [exact Found | exact Life | exact Idle | reflexivity | now left].
Qed.

Theorem scheduled_signal_setup_frames_resources pid reply s s' :
  scheduled_signal_setup pid reply s s' ->
  launch s' = launch s /\ libc s' = libc s /\ active_output s' = active_output s /\
  disk_input s' = disk_input s /\ disk_output s' = disk_output s /\
  acquired_resources s' = acquired_resources s /\ output_handle s' = output_handle s /\
  semaphore_set (host_of s') = semaphore_set (host_of s) /\ adjustments (host_of s') = adjustments (host_of s) /\
  (sigchld_configured s = true -> sigchld_configured s' = true) /\
  (forall other, other <> pid -> current_process s' other = current_process s other).
Proof.
  destruct 1 as [s pid p before imported reply after view configured Owner Found Life Imported Call Exported].
  repeat split.
  - cbn [after_signal_setup sigchld_configured]. inversion Call; subst; auto.
  - intros other Other. apply PTree.gso. exact Other.
Qed.
