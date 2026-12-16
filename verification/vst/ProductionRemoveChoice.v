From compcert Require Import Clight Clightdefs Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  ProductionMainRemove ProductionMainInitialize.
From SemFlow Require IpcCreateInit MainCleanupEntry MmapGuard ProductionComposition ProductionDiagnostics
  ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation request := MainCleanupEntry.at_remove_request.
(* Select the observed reply, retaining the actual pre-state to classify
   IPC_RMID failures separately from failed SETALL requests. *)
Theorem fair_remove_choice points program call run w ep k sid m values n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) -> root_alone call ep (request k sid m) w ->
  import_shared (mapping w) m = Some m -> semaphore_set w = Some (sid,values) ->
  exists j, root_moves call run n j /\ n <= j /\ attached_resources (at_state run n) (at_state run j) /\
    ((denied_request points program call run ep j w (request k sid m) /\ ~ cleanup_available run) \/
     exists after, action_at run j = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) SemaphoreRemoved)) /\
       attached_root call after (at_state run (S j)) /\ root_alone call ep (removed_reply k sid m) after /\
       mapping after = mapping w /\ semaphore_set after = None /\ adjustments after = PTree.empty _ /\
       at_state run (S j) = project_kernel (linux points) (at_state run j) (ProcessAction (root_pid call) SemaphoreRemoved)
         (timed_host after (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j))))).
Proof.
  intros Linked Exec Fair Attached Alone Sync SetAt.
  set (root := process None ep (Running (request k sid m))).
  set (candidate := update_life (replace_set w None) (root_pid call) root (Running (removed_reply k sid m))).
  assert (Propose : schedule MmapGuard.linux_step (globalenv program) w (root_pid call) SemaphoreRemoved candidate).
  { unfold candidate. eapply Scheduled with (p := root) (original := request k sid m) (synchronized := m)
      (w' := replace_set w None) (region := mapping w).
    - unfold root_alone in Alone. rewrite Alone. apply PTree.gss.
    - reflexivity.
    - exact Sync.
    - apply ReduceRemoveSet with (values := values). exact SetAt.
    - exact (ProcessCore.shared_snapshot_round_trip _ _ _ Sync). }
  destruct (fair_attached_root_kernel_step _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Attached Alone Propose)
    as (j & kind & after & Later & Here & Frame & Event & Actual & Project & Root & Moves).
  exists j. refine (conj Moves (conj Later (conj Frame _))).
  destruct (remove_outcomes _ _ _ _ _ _ _ _ _ Alone Sync Actual) as [->|(-> & Only & Map & Empty & Adj)].
  - left. split.
    + exists after. exact (conj Here (conj Alone (conj Event (conj Actual (conj Project Root))))).
    + intro Available. apply (Available j _ Event). unfold cleanup_fault, remove_set_request.
      exists root, IpcCreateInit.semctl_signature, IpcCreateInit.setall_fixed, Ctypesdefs.tint, IpcCreateInit.setall_cc,
        (Vint sid), (MainCleanupEntry.remove_kernel_cont k sid), m.
      split; [|reflexivity]. unfold current_process,root_alone in *.
      rewrite (attached_host _ _ _ Here), Alone. apply PTree.gss.
  - right. exists after. exact (conj Event (conj Root (conj Only (conj Map (conj Empty (conj Adj Project)))))).
Qed.
