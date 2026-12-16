From Coq Require Import Lia List PArith String ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionAllocation ProductionCast
  ProductionBalances ProductionConsumerLoop ProductionCountedInterval ProductionExecutionTimeline
  ProductionLifeSamples ProductionTransferCount SysV ProductionChangeOrder ProductionCollectLoop ProductionDrain ProductionEmitter ProductionExecution ProductionFairCollection
  ProductionLaunchLedger ProductionLifetime ProductionMutexInterval ProductionObservedTimeline ProductionResults
  ProductionRootKernel ProductionWorkerBase ProductionSleepSchedule ProductionTimeline ProductionWorkerLog.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Definition handoffb (e : Observation.Point) := match Observation.event e with
  | Observation.PublishPut | Observation.ReleaseSlot => true | _ => false end.
Definition by_worker a e := andb (Input.actor_key_eqb (Observation.who e) a) (handoffb e).
Definition handoff_op (batch : list SemOp) := match batch with
  | _ :: _ :: [] => Observation.PublishPut
  | _ => Observation.ReleaseSlot end.

Local Lemma script_transfers records a pid events : Observation.actor_history records a pid events ->
  measured (by_worker a) events = queue_points (track events a).
Proof.
  assert (Select : measured (by_worker a) events = measured handoffb (track events a)).
  { unfold measured, track, by_worker. clear. induction events as [|e es IH]; [reflexivity|].
    cbn [filter]. destruct (Input.actor_key_eqb (Observation.who e) a); cbn [filter andb];
      try exact IH. destruct (handoffb e); cbn [List.length]; congruence. }
  intros (tm & rest & E & History). rewrite Select. unfold track. rewrite E. unfold measured, queue_points.
  clear E Select. destruct (Input.role a); induction History;
    cbn [filter handoffb Observation.event Observation.stamp List.length] in *; lia.
Qed.

Local Lemma occurrence_transfer program call run c actors tasks conf i child start records t op :
  occurrence program call run c actors tasks conf i child start records t op -> handoff op ->
  exists batch, committed_by run t child = Some batch /\ transfer_cost batch = 1 /\ op = handoff_op batch.
Proof.
  destruct 1 as [t Launch|t op [Put _]|t op [Get _]|t sid job Commit|t sid Commit|t Exit Empty|t j jm index na nb Time Wait Row];
    intro Boundary; try contradiction;
    try solve [eexists; split; [apply commit_selected; exact (proj1 Commit)|split; reflexivity]].
  - destruct Put as (r & job & [] & index & jm & na & nb & _ & _ & _ & -> & _); contradiction.
  - destruct Get as (index & jm & na & nb & [(-> & _)|(r & job & x & _ & _ & _ & [(-> & _)|(-> & _)])]); contradiction.
Qed.

Section Collection.
Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point) (program : Clight.program)
  (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration) (records : list Input.InputRecord)
  (c : Collector) (start finish n : nat) (sid : int) (actors : list ConfigActors.ActorCell)
  (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat) (f : Samples).
Let actor := worker_key ids actors.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Valid : ProductionComposition.valid_invocation call conf records.
Hypothesis Healthy : ProductionComposition.fault_free run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Client : client_interval program (shared_addr c) run start last.
Hypothesis Observed : observed_timeline program call run conf records c start actors tasks ids last f.
Hypothesis Counts : counted_timeline call run start actors ids last f.
Variable child : positive.
Hypothesis Member : In child ids.
Let mark := by_worker (actor child).
Let Table : map actor ids = roster conf := assigned_actors _ _ _ _ _ _ _ _ _ _ _ _ _ Launch.
Let Unique : NoDup (map (fun p => Input.actor_name (actor p)) ids) :=
  ltac:(rewrite <- map_map, Table; exact (roster_names _ _ _ Valid)).

Lemma observed_transfer t e : In e (f t) -> mark e = true ->
  exists batch, committed_by run t child = Some batch /\ transfer_cost batch = 1 /\
    e = Observation.stamp (actor child) (Z.pos child) (run_time run t) (handoff_op batch).
Proof.
  intros Here Match. unfold mark, by_worker in Match. apply Bool.andb_true_iff in Match as [Key Hand].
  destruct (proj1 Observed t e Here) as (_ & Time & p & InIds & Who & PID & cell & _ & _ & Occ).
  fold actor in Who. rewrite Who in Key. unfold Input.actor_key_eqb in Key. apply String.eqb_eq in Key.
  assert (Same : actor p = actor child).
  { apply (name_unique _ _ _ Valid); [apply roster_spec; rewrite <- Table; now apply in_map|apply roster_spec;
      rewrite <- Table; now apply in_map|exact Key]. }
  pose proof (ProductionLifeSamples.self_cast ids actor p Unique InIds) as P.
  rewrite Same, (ProductionLifeSamples.self_cast ids actor child Unique Member) in P. injection P as <-.
  assert (Boundary : handoff (Observation.event e)) by
    (unfold handoffb in Hand; destruct (Observation.event e); try discriminate Hand; exact I).
  destruct (occurrence_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ Occ Boundary) as (batch & Act & Fee & Op).
  exists batch. split; [exact Act|]. split; [exact Fee|]. rewrite <- Op, <- Who, <- PID, <- Time. now destruct e.
Qed.

Theorem transfer_sample t batch : start <= t < last -> committed_by run t child = Some batch ->
  transfer_cost batch = 1 -> f t = [Observation.stamp (actor child) (Z.pos child) (run_time run t) (handoff_op batch)].
Proof.
  intros T Commit Cost. pose proof (one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed) as One.
  pose proof (counted_interval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client Counts child Member) as Total.
  assert (Exists : Input.actor_exists conf (actor child)) by (apply roster_spec; rewrite <- Table; now apply in_map).
  pose proof (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 Observed)))) _ Exists)) as Life.
  unfold seen in Total. fold actor in Total. rewrite <- (script_transfers _ _ _ _ Life) in Total.
  assert (Step : forall j, start <= j < last -> transfers run child j + measured mark (f j) <= transfers run child (S j)).
  { intros j J. cbn [transfers]. destruct (f j) as [|e es] eqn:Here; [unfold measured; cbn; lia|].
    assert (InList : In e (f j)) by (rewrite Here; now left).
    pose proof (single_point f j e One InList) as Single. rewrite Here in Single. injection Single as ->.
    unfold measured. cbn [filter]. destruct (mark e) eqn:Selected; [|cbn; lia].
    destruct (observed_transfer _ _ InList Selected) as (b & Chosen & Fee & _). rewrite Chosen, Fee. reflexivity. }
  pose proof (saturated_samples f mark (transfers run child) start last Step Total t T) as Meter.
  cbn [transfers] in Meter. rewrite Commit,Cost in Meter. unfold measured in Meter.
  destruct (f t) as [|e es] eqn:Here; [cbn in Meter; lia|].
  assert (InList : In e (f t)) by (rewrite Here; now left).
  pose proof (single_point f t e One InList) as Single. rewrite Here in Single. injection Single as ->.
  cbn [filter] in Meter. destruct (mark e) eqn:Selected; [|cbn in Meter; lia].
  destruct (observed_transfer _ _ InList Selected) as (b & Chosen & Fee & Eq). congruence.
Qed.
End Collection.
