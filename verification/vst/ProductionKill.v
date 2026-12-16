From Coq Require Import List ZArith Lia Strings.String.
From compcert Require Import AST Clight Clightdefs Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require MainClight MmapGuard ProductionSignalSetup ProgramLink WaitStatus.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition kill_fn : Clight.fundef := External
  (EF_external "kill"%string (mksignature [AST.Xint; AST.Xint] AST.Xint cc_default))
  [tint; tint] tint cc_default.
Definition kill_request child k m := Callstate kill_fn [pid_result child; int_arg 9] k m.

Theorem generated_kill_declaration :
  PTree.get MainClight._kill (prog_defmap MainClight.prog) = Some (Gfun kill_fn).
Proof. vm_compute. reflexivity. Qed.

(* Cleanup issues kill only for positive PIDs recorded in the parent's
   table. A successful call can race with the child's ordinary exit. *)
Inductive kill_reply s pid p child : state -> ExternalReply -> state -> PTree.t unit -> Prop :=
| QueueKill k m target st :
    current_process s child = Some target -> parent_pid target = Some pid -> life target = Running st ->
    kill_reply s pid p child (kill_request child k m) ExternalOK
      (Returnstate (int_arg 0) k m) (PTree.set child tt (pending_sigkills s))
| KillAlreadyZombie k m target status :
    current_process s child = Some target -> parent_pid target = Some pid -> life target = Zombie status ->
    kill_reply s pid p child (kill_request child k m) ExternalOK
      (Returnstate (int_arg 0) k m) (pending_sigkills s)
| KillNoSuchProcess k m m' :
    current_process s child = None -> set_errno p m 3 = Some m' ->
    kill_reply s pid p child (kill_request child k m) ExternalOK
      (Returnstate (int_arg (-1)) k m') (pending_sigkills s)
| KillDenied k m m' target :
    current_process s child = Some target -> parent_pid target = Some pid -> set_errno p m 1 = Some m' ->
    kill_reply s pid p child (kill_request child k m) CleanupFailed
      (Returnstate (int_arg (-1)) k m') (pending_sigkills s).

Definition after_kill_reply s pid p returned view pending :=
  let w := host_of s in
  let w' := update_life (host (processes w) view (semaphore_set w) (adjustments w)) pid p (Running returned) in
  production_state (merge_runtime s (Some pid) (timed_host w' (monotonic_now (runtime s)) (pending_sleeps (runtime s))))
    (launch s) (active_output s) (disk_input s) (disk_output s) (acquired_resources s)
    (output_handle s) (libc s) (timeline s) (sigchld_configured s) pending (root_mapping_detached s).

Inductive scheduled_kill : positive -> ExternalReply -> ProductionState -> ProductionState -> Prop :=
| ScheduleKill s pid p child before imported reply after view pending :
    pid = root_pid (launch s) -> child <> pid -> Z.pos child <= Int.max_signed ->
    current_process s pid = Some p -> life p = Running before ->
    import_shared (visible_mapping s (Some pid)) (state_mem before) = Some imported ->
    kill_reply s pid p child (with_mem before imported) reply after pending ->
    export_shared (visible_mapping s (Some pid)) (state_mem after) = Some view ->
    scheduled_kill pid reply s (after_kill_reply s pid p after view pending).

Definition integrate_kill ext := runtime_integration (kernel_points ext)
  (fun program pid reply s s' => scheduled_kill pid reply s s' \/ external_call ext program pid reply s s').

Definition integrate_kill_signal_libc_files ext :=
  integrate_kill (ProductionSignalSetup.integrate_signal_libc_files ext).

Theorem scheduled_kill_projects program ext pid reply s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> scheduled_kill pid reply s s' ->
  production_step program (integrate_kill ext) s (ExternalEvent pid reply) s'.
Proof.
  intros Idle Step. inversion Step as
    [s0 pid0 p child before imported reply0 after view pending Owner Other Pid Found Life Imported Call Exported];
    subst s0 pid0 reply0 s'.
  assert (Pending : exists m k, before = kill_request child k m).
  { destruct before; inversion Call; subst; repeat eexists. }
  destruct Pending as (m & k & ->).
  eapply ProductionExternal; [exact Found | exact Life | exact Idle | reflexivity | now left].
Qed.

Theorem queued_sigkill_enabled program ext s child target st :
  PTree.get child (pending_sigkills s) = Some tt ->
  child <> root_pid (launch s) -> current_process s child = Some target ->
  parent_pid target = Some (root_pid (launch s)) -> life target = Running st ->
  pid_enabled program ext child s.
Proof.
  intros Queued NotRoot Found Parent Running. exists (SigkillDelivered child), (deliver_sigkill s child target).
  split; [reflexivity | eapply ProductionSigkill; eassumption].
Qed.

Theorem sigkill_delivery_cancels_sleep_and_sets_wait_status program ext s child after :
  production_step program ext s (SigkillDelivered child) after ->
  PTree.get child (pending_sigkills after) = None /\ PTree.get child (pending_sleeps (runtime after)) = None /\
  exists target, current_process after child = Some target /\
    parent_pid target = Some (root_pid (launch s)) /\ life target = Zombie sigkill_wait_status.
Proof.
  inversion 1 as [| | |s0 pid target st Queued NotRoot Found Parent Running]; subst.
  cbn [deliver_sigkill pending_sigkills runtime merge_runtime pending_sleeps].
  rewrite !PTree.grs. repeat split.
  exists (process (parent_pid target) (errno_cell target) (Zombie sigkill_wait_status)).
  split; [apply PTree.gss | now split].
Qed.

Theorem sigkill_delivery_applies_exit_semantics program ext s child after :
  production_step program ext s (SigkillDelivered child) after ->
  semaphore_set (host_of after) = semaphore_set (exit_semantics (host_of s) child) /\
  adjustments (host_of after) = PTree.remove child (adjustments (host_of s)) /\
  mapping (host_of after) = (if root_mapping_detached s then
    retain_child_mapping (launch s) (host_of after) (mapping (host_of s)) else mapping (host_of s)) /\
  disk_input after = disk_input s /\ disk_output after = disk_output s /\
  (forall other, other <> child -> current_process after other = current_process s other).
Proof.
  inversion 1 as [| | |s0 pid target st Queued NotRoot Found Parent Running]; subst.
  repeat split.
  - unfold host_of at 1. cbn [deliver_sigkill runtime merge_runtime timed_process_host host_mapping mapping].
    unfold uses_shared_view. rewrite (proj2 (Pos.eqb_neq _ _) NotRoot), Bool.andb_false_r. cbn.
    destruct (root_mapping_detached s); reflexivity.
  - intros other Other. apply PTree.gso. exact Other.
Qed.

Theorem delivered_sigkill_is_waitable program ext s child killed p sg args ret cc wanted dst k m imported stored view :
  ProgramLink.linked = Some program ->
  production_step program ext s (SigkillDelivered child) killed ->
  child <> root_pid (launch s) ->
  current_process killed (root_pid (launch s)) = Some p ->
  life p = Running (syscall "waitpid"%string sg args ret cc [Vint wanted; dst; int_arg 0] k m) ->
  PTree.get (root_pid (launch s)) (pending_sleeps (runtime killed)) = None ->
  uses_shared_view killed (Some (root_pid (launch s))) = true ->
  child_waits_for wanted child ->
  import_shared (mapping (host_of killed)) m = Some imported ->
  Mem.storev Mint32 imported dst (Vint sigkill_wait_status) = Some stored ->
  export_shared (mapping (host_of killed)) stored = Some view ->
  exists reaped, production_step program ext killed
    (ProductionExecution.KernelEvent (ProcessAction (root_pid (launch s)) (Reaped child sigkill_wait_status))) reaped /\
    current_process reaped child = None /\
    WaitStatus.linux_status_code sigkill_wait_status = Int.repr (-9).
Proof.
  intros Linked Killed Distinct Found Life Idle Mapped Wanted Imported Stored Exported.
  destruct (sigkill_delivery_cancels_sleep_and_sets_wait_status _ _ _ _ _ Killed)
    as [_ [_ [target [Target [Parent Dead]]]]].
  set (pid := root_pid (launch s)) in *.
  set (updated := update_life
    (host (PTree.remove child (processes (host_of killed))) view
      (semaphore_set (host_of killed)) (adjustments (host_of killed)))
    pid p (Running (Returnstate (pid_result child) k stored))).
  assert (Wait : production_fragment_step MmapGuard.linux_step (host_of killed) pid
      (Reaped child sigkill_wait_status) updated).
  { exists program. split; [exact Linked |]. unfold updated.
    eapply Scheduled with (w' := after_reap (host_of killed) child) (p := p)
       (original := syscall "waitpid"%string sg args ret cc [Vint wanted; dst; int_arg 0] k m)
       (synchronized := imported); try eassumption.
    apply ReduceWait with (c := target); assumption. }
  set (timed := timed_host updated (monotonic_now (runtime killed)) (pending_sleeps (runtime killed))).
  assert (Timer : timed_step MmapGuard.linux_step (runtime_for killed (Some pid)) (ProcessAction pid (Reaped child sigkill_wait_status)) timed).
  { unfold runtime_for. rewrite Mapped. unfold timed. unfold host_of in Wait. destruct (runtime killed). apply ScheduleOrdinary; assumption. }
  destruct (kernel_projection_complete program ext killed (ProcessAction pid (Reaped child sigkill_wait_status)) _ Timer) as [reaped [Stepped Runtime]].
  exists reaped. split; [exact Stepped |]. split.
  - unfold current_process, host_of. rewrite Runtime. unfold timed, updated.
    cbn [merge_runtime host_mapping timed_process_host update_life replace_processes processes]. now rewrite PTree.gso, PTree.grs.
  - change (WaitStatus.linux_status_code (WaitStatus.wait_word (WaitStatus.KilledBy 9 false)) =
      WaitStatus.report_code (WaitStatus.KilledBy 9 false)).
    apply WaitStatus.linux_status_decodes. cbn. lia.
Qed.
