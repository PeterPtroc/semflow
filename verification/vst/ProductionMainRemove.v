From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  ProductionSpawn ProductionOutputReady.
From SemFlow Require IpcCreateInit MainCleanupEntry MmapGuard ProductionComposition ProductionDiagnostics
  ProductionMainInitialize ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation request := MainCleanupEntry.at_remove_request.
Definition removed_reply k sid m := Returnstate (Vint Int.zero) (MainCleanupEntry.remove_kernel_cont k sid) m.

Lemma remove_outcomes ge call ep k sid m w kind after :
  root_alone call ep (request k sid m) w -> import_shared (mapping w) m = Some m ->
  schedule MmapGuard.linux_step ge w (root_pid call) kind after ->
  kind = SemaphoreCallFailed \/ kind = SemaphoreRemoved /\ root_alone call ep (removed_reply k sid m) after /\
    mapping after = mapping w /\ semaphore_set after = None /\ adjustments after = PTree.empty _.
Proof.
  intros Alone Sync Move. set (source := request k sid m) in *.
  set (root := process None ep (Running source)).
  assert (Present : PTree.get (root_pid call) (processes w) = Some root).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  assert (Stock : schedule clight_internal_step ge w (root_pid call) kind after).
  { eapply linux_external_schedule_is_stock; [exact Present| |exact Move]. reflexivity. }
  inversion Stock as [before changed pid p st imported op next region Found Live Imported Reduced Export]; subst.
  assert (p = root) as -> by congruence.
  change (Running source = Running st) in Live. injection Live as <-.
  change (import_shared (mapping w) m = Some imported) in Imported. rewrite Sync in Imported. injection Imported as <-.
  unfold source, MainCleanupEntry.at_remove_request, IpcCreateInit.semctl_external in Reduced.
  cbn [with_mem] in Reduced. inversion Reduced; subst; cbn [local_c_state] in *; try contradiction.
  - change (export_shared (mapping w) m = Some region) in Export.
    rewrite (ProcessCore.shared_snapshot_round_trip _ _ _ Sync) in Export. injection Export as <-.
    right. split; [reflexivity|]. split; [|repeat split].
    eapply ProductionMainInitialize.root_running_update; [exact Alone|reflexivity].
  - left. reflexivity.
Qed.

Theorem fair_remove_set points program call run w ep k sid m values n fd tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  attached_root call w (at_state run n) -> root_alone call ep (request k sid m) w ->
  import_shared (mapping w) m = Some m -> semaphore_set w = Some (sid,values) ->
  output_ready call fd tasks (at_state run n) ->
  exists j after, root_moves call run n j /\ n <= j /\ action_at run j = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) SemaphoreRemoved)) /\
    attached_root call after (at_state run (S j)) /\ root_alone call ep (removed_reply k sid m) after /\
    output_ready call fd tasks (at_state run (S j)) /\ mapping after = mapping w /\ semaphore_set after = None /\
    adjustments after = PTree.empty _.
Proof.
  intros Linked Exec Fair Healthy Attached Alone Sync SetAt Ready.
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
    as (j & kind & after & Later & _ & Frame & Event & Actual & Project & Root & Moves).
  destruct (remove_outcomes _ _ _ _ _ _ _ _ _ Alone Sync Actual) as [->|(-> & Only & Rest)].
  { exfalso. apply Healthy. eexists _,_. exact (conj Event I). }
  exists j,after. split; [exact Moves|]. refine (conj Later (conj Event (conj Root (conj Only (conj _ Rest))))).
  rewrite Project. apply kernel_ready. exact (attached_ready _ _ _ _ _ Frame Ready).
Qed.
