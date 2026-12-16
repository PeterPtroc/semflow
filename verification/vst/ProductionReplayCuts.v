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
Hypothesis Healthy : ProductionComposition.fault_free run.

Definition replay_cuts := forall t na nb live i, t <= last -> history run b sid conf tasks start t na nb live i ->
  represents conf tasks live (queue_at f start t) /\ checked_updates conf f start start t.

Theorem cut_exits : replay_cuts -> checked_exits conf f start last.
Proof.
  intros Cuts t e status Time Here Exit Role.
  destruct (exit_cut points program call run conf records c start finish n sid actors tasks ids order final last mark release
    picked Linked Exec Launch Done Owners Scan f t e status Healthy Observed Here Exit Role)
    as (first & na & nb & live & i & Bound & Steps & Zero & Gone).
  pose proof (proj1 (Cuts first _ _ _ _ ltac:(lia) Steps)) as Rep.
  assert (Client : ProductionMutexInterval.client_interval program b run start first).
  { intros j op Bounds. apply (proj1 (proj1 (proj2 Scan))). lia. }
  destruct (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec (proj1 Scan) Client Steps)
    as (_ & _ & _ & _ & _ & bytes & raw & m & v & _ & _ & (_ & _ & _ & Buffer & _) & _).
  destruct (represented_snapshot _ _ _ _ _ _ Rep Buffer) as (A & B & _).
  eapply remains_empty; [exact (proj2 (proj2 (proj2 Observed)))| |lia|exact Gone|]; [lia|].
  apply length_zero_iff_nil. destruct (Input.kind (Observation.who e)); cbn [Observation.pick lane_count lane_bit] in Zero |- *; lia.
Qed.

Theorem replay_of_cuts na nb live i : Input.valid_input (input_image call) conf records -> replay_cuts -> history run b sid conf tasks start last na nb live i ->
  ProductionComposition.timed_history_shape conf records (interval f start last).
Proof.
  intros Valid Cuts Steps. destruct (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as (Time & _).
  eapply replay_shape; [exact Valid|
    exact (proj2 (proj2 (proj2 Observed)))|exact (proj1 (proj2 (proj2 Observed)))|].
  eapply fold_replay; [exact Time|eapply one_observation; [exact Launch|exact Observed]|
    exact (proj2 (Cuts _ _ _ _ _ (Nat.le_refl last) Steps))|exact (cut_exits Cuts)].
Qed.
End Collection.
