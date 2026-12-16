From SemFlow Require Import ProductionSectionReplay ProductionCountedInterval ProductionSeenBound ProductionTransferCount
  ProductionParentOwners ProductionCollectedPool ProductionPermitInterval ProductionReplayCuts ProductionMutation ProductionMutationSpan ProductionChangeOrder ProductionQueueAgreement
  ProductionQueueIdentity ProductionReplaySpan ProductionSectionScan ProductionBalanceSection ProductionMutexInterval.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionBroadcast ProductionBufferAppend ProductionClosedPrefix ProductionCollectLoop ProductionDrain ProductionCritical ProductionEmitter ProductionEmptyCut ProductionExecution ProductionReplayFold
  ProductionFairCollection ProductionObservedTimeline ProductionPublicScan ProductionQueueReplay ProductionRound ProductionSections
  ProductionSemop ProductionTimeline ProductionTraceFields ProductionWorkerLog SysV.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Lemma parent_acquires_lock program run pid b cfg sid conf records tasks n u keys :
  parent_chain program run pid b cfg sid conf records tasks n u keys ->
  forall j ac, n <= j < u -> acquire_batch ac -> batch_event run j pid sid ac Committed -> ac = lock_batch.
Proof.
  induction 1 as [n u Le Gap|n t u l r L IH R IR|first last a Time Lock Quiet Release Body|
    first last lane count Time Lock Quiet Release Body]; intros j ac Range Acquire Event.
  - exfalso. exact (Gap j ac Range (proj1 Event)).
  - pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ L).
    pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ R).
    destruct (Nat.lt_ge_cases j t); [apply IH with j|apply IR with j]; try lia; assumption.
  - pose proof (ProductionParentOwners.parent_only_lock _ _ _ _ _ _ _ _ Range Quiet Release ReleaseUnlock Acquire Event) as ->.
    pose proof (proj1 Lock). pose proof (proj1 Event). congruence.
  - pose proof (ProductionParentOwners.parent_only_lock _ _ _ _ _ _ _ _ Range Quiet Release (ReleasePublish _ _) Acquire Event) as ->.
    pose proof (proj1 Lock). pose proof (proj1 Event). congruence.
Qed.

Local Lemma changed_edit conf tasks b m na nb live ac rel after xa xb out :
  queue_edit conf tasks b m na nb live ac rel after xa xb out ->
  live = out \/ (acquire_batch ac /\ ac <> lock_batch /\ transfer_cost rel = 1).
Proof.
  destruct 1; try (left; reflexivity); right; split; [constructor|split; [intro Eq; discriminate Eq|reflexivity]|
    constructor|split; [intro Eq; discriminate Eq|reflexivity]].
Qed.

Section Collection.
Context (points : ProcessSleep.TimedHost -> ProcessSleep.TimedEvent -> ProcessSleep.TimedHost -> list Observation.Point)
  (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive)
  (order : list positive) (final : list (option positive)) (last mark release : nat) (picked : nat -> Input.Task).
Let root := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let plan := fork_plan root ids actors records order picked.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Done : collected program call run conf records c start finish n sid actors tasks ids order final last mark release.
Hypothesis Owners : owner_path program run b cfg sid conf records tasks start last plan.
Hypothesis Scan : accounted_interval program run b cfg sid conf records tasks start last (balances run start plan).

Context (f : Samples).
Hypothesis Observed : observed_timeline program call run conf records c start actors tasks ids last f.
Hypothesis Valid : Input.valid_input (input_image call) conf records.

Let Client : client_interval program b run start last := proj1 (proj1 (proj2 Scan)).
Let One := one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed.

Hypothesis Healthy : ProductionComposition.fault_free run.
Hypothesis Counts : counted_timeline call run start actors ids last f.

Lemma editing_worker first stop pid ac rel : start <= first < stop -> stop < last ->
  acquire_batch ac -> ac <> lock_batch -> batch_event run first pid sid ac Committed ->
  batch_event run stop pid sid rel Committed -> In pid ids.
Proof.
  intros Time Limit Acquire Other Begin End.
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) Acquire Begin)
    as (_ & _ & na & nb & live & i & Steps & Free & Public & q & paid & Rep & Book).
  destruct (Owners first pid _ na nb live i q paid ltac:(lia) Acquire Begin Steps Free Public Rep Book)
    as [More|(j & r & xa & xb & out & index & next & _ & Member & _)].
  - exfalso. exact (proj2 (permit_owner _ _ _ _ stop More ltac:(lia)) _ (proj1 End)).
  - change (root = pid \/ In pid ids) in Member. destruct Member as [<-|H]; [|exact H].
    exfalso. apply Other. eapply parent_acquires_lock with (j := first); [eapply complete_parent; [exact Launch|exact Done]|lia|exact Acquire|exact Begin].
Qed.

(* The two outside intervals already need every one of their observed
   transfers. An unobserved edit would overdraw the exact worker count. *)
Theorem complete_coverage a d items top : free_pool conf tasks (at_state run last) b sid a d items top ->
  covers_sections run conf c start sid tasks last f.
Proof.
  intros Final first stop pid na nb live i xa xb out index Limit Steps Round Quiet.
  destruct Round as (Lt & Held & ac & rel & bytes & raw & m & after & next & base & mfinal & Begin & End & _ & _ & Edit & _).
  destruct (changed_edit _ _ _ _ _ _ _ _ _ _ _ _ _ Edit) as [Eq|(Acquire & Other & Cost)]; [exact Eq|].
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
  pose proof (editing_worker first stop pid ac rel ltac:(lia) Limit Acquire Other Begin End) as Member.
  pose proof (at_free_cut points program call run conf records c start sid actors tasks ids order last picked
    Linked Exec Scan first na nb live i ltac:(lia) Steps) as Free.
  pose proof (counted_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client Counts pid Member) as Total.
  pose proof (seen_bound points program call run conf records c start finish n sid actors tasks ids order last picked
    Linked Exec Launch Scan f Observed Valid) as Bound.
  pose proof (Bound pid first na nb live i Member ltac:(lia) Free start Lo) as Prefix.
  pose proof (Bound pid last a d items top Member ltac:(lia) Final (S stop) Limit) as Suffix.
  pose proof (transfer_held _ _ _ _ _ _ _ Lt Acquire Begin Held End) as Fee.
  rewrite (seen_split _ _ start first last ltac:(lia)), (seen_split _ _ first (S stop) last ltac:(lia)),
    (seen_quiet _ _ _ _ Quiet) in Total. lia.
Qed.
End Collection.
