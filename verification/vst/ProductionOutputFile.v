From Coq Require Import List ZArith Strings.String.
From compcert Require Import AST Clight Clightdefs Integers Maps Memory Values.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require ConfigReadReportIO MainInput Observation ProductionFileOpen ProductionInput ProductionOutputGuard.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition output_open_flags := Int.repr 526401.
Definition open_cc := {| cc_vararg := Some 2; cc_unproto := false; cc_structret := false |}.
Definition open_request path k m :=
  syscall "open"%string (mksignature [AST.Xptr; AST.Xint] AST.Xint open_cc)
    [MainInput.path_type; tint] tint open_cc [path; Vint output_open_flags; int_arg 438] k m.
Definition truncate_request fd k m :=
  syscall "ftruncate"%string (mksignature [AST.Xint; AST.Xlong] AST.Xint cc_default)
    [tint; tlong] tint cc_default [Vint fd; Vlong Int64.zero] k m.
Definition close_request fd k m :=
  syscall "close"%string (mksignature [AST.Xint] AST.Xint cc_default)
    [tint] tint cc_default [Vint fd] k m.

Record OutputEffects := output_effects {
  changed_handle : option OutputDescriptor;
  changed_writer : option OutputFile;
  input_bytes_after : list Ascii.ascii;
  output_bytes_after : option (list Ascii.ascii);
  output_acquisitions : list Observation.Resource
}.

Definition unchanged_effects s := output_effects (output_handle s) (active_output s) (disk_input s) (disk_output s) [].
Definition acquire_output s pid fd := output_effects (Some (output_descriptor pid fd)) None (disk_input s)
  (Some (match disk_output s with Some bytes => bytes | None => [] end))
  [Observation.resource Observation.FileHandle (Z.to_nat (Int.unsigned fd))].
Definition truncate_effects s pid fd :=
  let '(in_bytes, out_bytes) := write_output_bytes s [] in
  output_effects (output_handle s) (Some (output_file pid fd [])) in_bytes out_bytes [].
Definition close_effects s := output_effects None None (disk_input s) (disk_output s) [].

Definition target_report s :=
  if (ProductionOutputGuard.regular_mode (mode_bits (output_attributes (launch s))) && negb (aliased_paths (launch s)))%bool
  then ExternalOK else ExternalFailed.

(* The fstat return records whether the metadata describes a usable output.
   Its C return value is zero even when the caller rejects those attributes.
   The truncate relation also models the effect on an aliased input inode. *)
Inductive output_reply program s pid p : Clight.state -> ExternalReply -> Clight.state -> OutputEffects -> Prop :=
| OutputOpenSuccess path k m m' fd err :
    output_handle s = None -> c_string_at m path (output_path (launch s)) ->
    0 <= Int.signed fd -> ProductionFileOpen.errno_reply p m err m' ->
    output_reply program s pid p (open_request path k m) ExternalOK
      (Returnstate (Vint fd) k m') (acquire_output s pid fd)
| OutputOpenFailure path k m m' err :
    output_handle s = None -> c_string_at m path (output_path (launch s)) ->
    0 < err <= Int.max_signed -> set_errno p m err = Some m' ->
    output_reply program s pid p (open_request path k m) ExternalFailed
      (Returnstate (int_arg (-1)) k m') (unchanged_effects s)
| OutputStatSuccess fd dst k m info m' err :
    output_handle s = Some (output_descriptor pid fd) ->
    ProductionFileOpen.store_stat program (output_attributes (launch s)) m dst info ->
    ProductionFileOpen.errno_reply p info err m' ->
    output_reply program s pid p (ProductionFileOpen.fstat_input fd dst k m) (target_report s)
      (Returnstate (int_arg 0) k m') (unchanged_effects s)
| OutputStatFailure fd dst k m m' err :
    output_handle s = Some (output_descriptor pid fd) ->
    0 < err <= Int.max_signed -> set_errno p m err = Some m' ->
    output_reply program s pid p (ProductionFileOpen.fstat_input fd dst k m) ExternalFailed
      (Returnstate (int_arg (-1)) k m') (unchanged_effects s)
| OutputTruncateSuccess fd k m m' err :
    output_handle s = Some (output_descriptor pid fd) ->
    ProductionOutputGuard.regular_mode (mode_bits (output_attributes (launch s))) = true ->
    ProductionFileOpen.errno_reply p m err m' ->
    output_reply program s pid p (truncate_request fd k m) ExternalOK
      (Returnstate (int_arg 0) k m') (truncate_effects s pid fd)
| OutputTruncateFailure fd k m m' err :
    output_handle s = Some (output_descriptor pid fd) ->
    0 < err <= Int.max_signed -> set_errno p m err = Some m' ->
    output_reply program s pid p (truncate_request fd k m) ExternalFailed
      (Returnstate (int_arg (-1)) k m') (unchanged_effects s)
| OutputCloseSuccess fd k m m' err :
    output_handle s = Some (output_descriptor pid fd) ->
    ProductionFileOpen.errno_reply p m err m' ->
    output_reply program s pid p (close_request fd k m) ExternalOK
      (Returnstate (int_arg 0) k m') (close_effects s)
| OutputCloseFailure fd k m m' err :
    output_handle s = Some (output_descriptor pid fd) ->
    0 < err <= Int.max_signed -> err <> 9 -> set_errno p m err = Some m' ->
    output_reply program s pid p (close_request fd k m) CleanupFailed
      (Returnstate (int_arg (-1)) k m') (close_effects s).

Definition publish_output s pid p returned view effects :=
  let w := host_of s in
  let w' := update_life (host (processes w) view (semaphore_set w) (adjustments w)) pid p (Running returned) in
  production_state (merge_runtime s (Some pid) (timed_host w' (monotonic_now (runtime s)) (pending_sleeps (runtime s))))
    (launch s) (changed_writer effects) (input_bytes_after effects) (output_bytes_after effects)
    (acquired_resources s ++ output_acquisitions effects) (changed_handle effects) (libc s) (timeline s) (sigchld_configured s) (pending_sigkills s) (root_mapping_detached s).

Inductive output_management program : positive -> ExternalReply -> ProductionState -> ProductionState -> Prop :=
| OutputManagement s pid reply p before imported returned view effects :
    current_process s pid = Some p -> life p = Running before ->
    import_shared (visible_mapping s (Some pid)) (state_mem before) = Some imported ->
    output_reply program s pid p (with_mem before imported) reply returned effects ->
    export_shared (visible_mapping s (Some pid)) (state_mem returned) = Some view ->
    output_management program pid reply s (publish_output s pid p returned view effects).

Definition integrate_output_management ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => output_management program pid reply s s' \/ external_call ext program pid reply s s').

Theorem output_management_projects program ext pid reply s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> output_management program pid reply s s' ->
  production_step program (integrate_output_management ext) s (ExternalEvent pid reply) s'.
Proof.
  intros Idle Step. inversion Step as [s0 pid0 reply0 p before imported returned view effects Found Life Imported Call Exported]; subst.
  assert (Pending : exists ef args ret cc operands k m, before = Callstate (Ctypes.External ef args ret cc) operands k m).
  { destruct before; inversion Call; repeat eexists. }
  destruct Pending as (ef & args & ret & cc & operands & k & m & ->).
  eapply ProductionExternal; [exact Found | exact Life | exact Idle | reflexivity | now left].
Qed.

Theorem output_management_preserves_distinct_input program pid reply s s' :
  aliased_paths (launch s) = false -> output_management program pid reply s s' ->
  launch s' = launch s /\ disk_input s' = disk_input s.
Proof.
  intros Distinct Step. destruct Step as [s pid reply p before imported returned view effects Found Life Imported Call Exported].
  destruct Call; split; try reflexivity. unfold publish_output, truncate_effects, write_output_bytes.
  now rewrite Distinct.
Qed.

Theorem output_close_consumes_owned_descriptor program pid s p fd k m reply returned effects :
  output_reply program s pid p (close_request fd k m) reply returned effects ->
  changed_handle effects = None /\ changed_writer effects = None.
Proof. inversion 1; split; reflexivity. Qed.

Definition integrate_files ext := integrate_output_management
  (ProductionFileOpen.integrate_input_management (ProductionInput.integrate_reader ext)).

Theorem write_output_projection_preserves_distinct_input s host' file :
  aliased_paths (launch s) = false -> disk_input (project_output s host' file) = disk_input s.
Proof. intro Distinct. unfold project_output, write_output_bytes. now rewrite Distinct. Qed.
