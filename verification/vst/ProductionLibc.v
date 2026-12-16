From Coq Require Import List PArith Strings.String.
From compcert Require Import Clight Ctypes Maps.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require ProductionFormat ConfigEndDiagnostics ConfigHeap ProcessDiagnostics ProductionOutputFile.
Import ListNotations.

(* The parsed task IDs stay in the same allocation table after fclose.
   Diagnostics use the stderr token created by the loader. *)
Inductive libc_reply (s : ProductionState) pid p : state -> state -> LibcState -> Prop :=
| ReleaseAfterRead before after rest :
    input_stream (libc s) = None ->
    ConfigHeap.free_call (allocations (libc s)) before rest after ->
    libc_reply s pid p before after (libc_state None (diagnostics (libc s)) rest)
| ReportError before after log label attempt emitted :
    diagnostics (libc s) = Some log -> ProcessDiagnostics.stderr_owner log = pid ->
    ConfigEndDiagnostics.libc_end_report p (ProcessDiagnostics.stderr_pointer log)
      (ProcessDiagnostics.stderr_error_text log) (ConfigEndDiagnostics.FileErrorReport label)
      before attempt emitted after ->
    libc_reply s pid p before after (libc_state (input_stream (libc s))
      (Some (ProcessDiagnostics.after_end_report log attempt emitted)) (allocations (libc s)))
| FormatText before after : ProductionFormat.format_reply before after -> libc_reply s pid p before after (libc s).

Definition update_libc s pid p returned view updated :=
  let w := host_of s in
  let w' := update_life (host (processes w) view (semaphore_set w) (adjustments w)) pid p (Running returned) in
  production_state (merge_runtime s (Some pid) (timed_host w' (monotonic_now (runtime s)) (pending_sleeps (runtime s))))
    (launch s) (active_output s) (disk_input s) (disk_output s)
    (acquired_resources s) (output_handle s) updated (timeline s) (sigchld_configured s) (pending_sigkills s) (root_mapping_detached s).

Inductive scheduled_libc : positive -> ProductionState -> ProductionState -> Prop :=
| ScheduledLibc s pid p before imported after view updated :
    current_process s pid = Some p -> life p = Running before ->
    import_shared (visible_mapping s (Some pid)) (state_mem before) = Some imported ->
    libc_reply s pid p (with_mem before imported) after updated ->
    export_shared (visible_mapping s (Some pid)) (state_mem after) = Some view ->
    scheduled_libc pid s (update_libc s pid p after view updated).

Definition integrate_libc ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => (reply = ExternalOK /\ scheduled_libc pid s s') \/ external_call ext program pid reply s s').

Definition integrate_libc_files ext := integrate_libc (ProductionOutputFile.integrate_files ext).

Theorem scheduled_libc_projects program ext pid s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> scheduled_libc pid s s' ->
  production_step program (integrate_libc ext) s (ExternalEvent pid ExternalOK) s'.
Proof.
  intros Idle Step. inversion Step as [s0 pid0 p before imported after view updated Found Life Imported Call Exported]; subst.
  assert (Pending : exists ef args ret cc operands k m, before = Callstate (Ctypes.External ef args ret cc) operands k m).
  { inversion Call as [b a rest Closed Free | b a log label attempt emitted Log Owner Report | b a Format]; subst.
    - destruct before; inversion Free; subst; repeat eexists.
    - destruct before; inversion Report; subst; repeat eexists.
    - destruct before; inversion Format; subst; repeat eexists. }

  destruct Pending as (ef & args & ret & cc & operands & k & m & ->).
  eapply ProductionExternal; [exact Found | exact Life | exact Idle | reflexivity | left; now split].
Qed.

Theorem scheduled_free_after_read s pid p before imported returned view rest :
  current_process s pid = Some p -> life p = Running before ->
  import_shared (visible_mapping s (Some pid)) (state_mem before) = Some imported ->
  input_stream (libc s) = None ->
  ConfigHeap.free_call (allocations (libc s)) (with_mem before imported) rest returned ->
  export_shared (visible_mapping s (Some pid)) (state_mem returned) = Some view ->
  exists after, scheduled_libc pid s after /\ allocations (libc after) = rest /\
    disk_input after = disk_input s /\ disk_output after = disk_output s /\
    acquired_resources after = acquired_resources s.
Proof.
  intros Found Life Imported Closed Free Exported.
  exists (update_libc s pid p returned view (libc_state None (diagnostics (libc s)) rest)). split.
  - eapply ScheduledLibc; try eassumption. apply ReleaseAfterRead; assumption.
  - repeat split.
Qed.

Theorem scheduled_libc_frames_resources pid s s' :
  scheduled_libc pid s s' ->
  launch s' = launch s /\ disk_input s' = disk_input s /\ disk_output s' = disk_output s /\
  acquired_resources s' = acquired_resources s /\ output_handle s' = output_handle s /\
  sigchld_configured s' = sigchld_configured s /\
  semaphore_set (host_of s') = semaphore_set (host_of s) /\ adjustments (host_of s') = adjustments (host_of s) /\
  (forall other, other <> pid -> current_process s' other = current_process s other).
Proof. destruct 1; repeat split. intros other Other. apply PTree.gso. exact Other. Qed.
