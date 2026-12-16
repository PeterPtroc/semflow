From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionBroadcast ProductionBufferAppend ProductionClosedPrefix ProductionCollectLoop ProductionDrain ProductionCritical ProductionExecution
  ProductionFairCollection ProductionObservedTimeline ProductionPublicScan ProductionQueueReplay ProductionRound ProductionSections
  ProductionSemop ProductionTimeline ProductionTraceFields ProductionWorkerLog SysV.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Lemma unlock_empty conf tasks b m na nb live ac rel after xa xb out lane :
  queue_edit conf tasks b m na nb live ac rel after xa xb out ->
  ac = begin_get_batch lane -> rel = unlock_batch -> lane_count (lane_bit lane) na nb = 0%Z.
Proof.
  destruct 1 as [| |t Empty| |]; intros Take Release; try discriminate Release; try discriminate Take.
  destruct t,lane; first [exact Empty|discriminate Take].
Qed.

Lemma terminal_cut points program call run b cfg sid conf records tasks start stop plan pid lane exit :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  owner_path program run b cfg sid conf records tasks start stop plan ->
  accounted_interval program run b cfg sid conf records tasks start stop (balances run start plan) ->
  exit <= stop -> empty_at run pid lane start exit ->
  exists first na nb live i, start <= first < exit /\ history run b sid conf tasks start first na nb live i /\
    lane_count (lane_bit lane) na nb = 0%Z /\ broadcast run sid lane start first.
Proof.
  intros Linked Exec Path Scan Limit (first & last & actual & Time & Early & Take & Quiet & Release).
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) (AcquireGet lane) Take)
    as (Eq & _ & na & nb & live & i & Steps & Free & Public & q & paid & Rep & Book). subst actual.
  destruct (Path first pid _ na nb live i q paid ltac:(lia) (AcquireGet lane) Take Steps Free Public Rep Book)
    as [More|(j & rel & xa & xb & out & index & next & _ & _ & End & Section & _)].
  - exfalso. exact (proj2 (permit_owner _ _ _ _ last More ltac:(lia)) _ (proj1 Release)).
  - destruct Section as (Earlier & Held & ac & r & bytes & base & m & after & raw & final & synced & Begin & Unlocked & _ & _ & Edit & _).
    assert (j = last).
    { destruct (Nat.lt_trichotomy j last) as [Lt|[Same|Gt]]; [|exact Same|]; exfalso.
      - exact (Quiet j _ ltac:(lia) (proj1 End)).
      - exact (proj2 (permit_owner _ _ _ _ last Held ltac:(lia)) _ (proj1 Release)). }
    subst j. assert (Empty : lane_count (lane_bit lane) na nb = 0%Z).
    { eapply unlock_empty; [exact Edit|pose proof (proj1 Begin); pose proof (proj1 Take); congruence|
      pose proof (proj1 Unlocked); pose proof (proj1 Release); congruence]. }
    exists first,na,nb,live,i. split; [lia|]. split; [exact Steps|]. split; [exact Empty|].
    eapply empty_take_broadcast; [exact Linked|exact Exec|exact (proj1 Scan)| |exact Steps|exact Empty|exact Take].
    intros j op Bounds. apply (proj1 (proj1 (proj2 Scan))). lia.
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

Theorem exit_cut f t e status : ProductionComposition.fault_free run ->
  observed_timeline program call run conf records c start actors tasks ids last f ->
  In e (f t) -> Observation.event e = Observation.Exit status -> Input.role (Observation.who e) = Input.Consumes ->
  let lane := Input.kind (Observation.who e) in
  exists first na nb live i, start <= first < t /\ history run b sid conf tasks start first na nb live i /\
    lane_count (lane_bit lane) na nb = 0%Z /\ producers_out conf lane (interval f start first).
Proof.
  intros Healthy Observed Here Exit Role lane.
  destruct (proj1 Observed t e Here) as (Bounds & _ & p & Member & Who & _ & cell & Range & At & Ev).
  rewrite Exit in Ev. unfold lane. rewrite Who, (assigned_cell program call run conf records c start finish n sid actors tasks ids Launch _ _ Range At) in Role |- *.
  pose proof (proj2 (exit_details _ _ _ _ _ _ _ _ _ _ _ _ _ Ev) Role) as Empty.
  destruct (terminal_cut points program call run b cfg sid conf records tasks start last plan p _ t Linked Exec Owners Scan ltac:(lia) Empty)
    as (first & na & nb & live & i & Time & Steps & Zero & Close).
  exists first,na,nb,live,i. refine (conj Time (conj Steps (conj Zero _))).
  intros a ExistsA RoleA Kind. eapply broadcast_exits; [exact Linked|exact Exec|exact Launch|exact Done|exact Owners|exact Scan|exact Healthy|
    exact Observed|lia|exact Close|exact ExistsA|exact RoleA|exact Kind].
Qed.
End Collection.
