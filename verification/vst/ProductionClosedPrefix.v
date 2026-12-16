From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import MainReapTable ProcessCore ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionBroadcast ProductionBroadcastOwner ProductionCloseOrder ProductionCollectLoop ProductionExecution
  ProductionFairCollection ProductionLifetime ProductionMutexInterval ProductionObservedTimeline ProductionPublicScan
  ProductionSemop ProductionSpawn ProductionTimeline ProductionWorkerBase ProductionWorkerLog.
From SemFlow Require Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Lemma producer_exit a p d start jobs h : Observation.producer_history a p d start jobs h ->
  exists e, In e h /\ Observation.exited_producer a e.
Proof.
  induction 1.
  - eexists. split; [left; reflexivity|split; reflexivity].
  - eexists. split; [right; right; right; left; reflexivity|split; reflexivity].
  - destruct IHproducer_history as (e & Member & Done). exists e. split; [right; right; right; exact Member|exact Done].
Qed.

#[local] Existing Instance ConfigActors.actor_cell_default.
Lemma exit_details program call run c actors tasks conf i child start records t status :
  occurrence program call run c actors tasks conf i child start records t (Observation.Exit status) ->
  action_at run t = Some (KernelEvent (ProcessAction child (Exited Int.zero))) /\
  (Input.role (ConfigActors.actor_key (Znth i actors)) = Input.Consumes ->
    empty_at run child (Input.kind (ConfigActors.actor_key (Znth i actors))) start t).
Proof.
  intro Ev. inversion Ev; subst.
  1,2: match goal with H : ProductionMutation.located_row _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as [Row _] end.
  - match goal with H : ProductionProducerRecord.producer_row _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (j & job & [] & index & jm & na & nb & _ & _ & _ & Eq & _); discriminate Eq end.
  - match goal with H : ProductionConsumerRecord.consumer_row _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (index & jm & na & nb & [(Eq & _)|(j & job & x & _ & _ & _ & [(Eq & _)|(Eq & _)])]); discriminate Eq end.
  - split; [match goal with H : ProductionWorkerExit.successful_exit _ _ _ _ _ |- _ => exact (proj1 H) end|assumption].
Qed.

Lemma actual_exit program call run c actors tasks conf i child start records t :
  occurrence program call run c actors tasks conf i child start records t (Observation.Exit 0) ->
  action_at run t = Some (KernelEvent (ProcessAction child (Exited Int.zero))).
Proof. intro Occurs. exact (proj1 (exit_details _ _ _ _ _ _ _ _ _ _ _ _ _ Occurs)). Qed.

Lemma exit_before_wait program ext call run b start n last p j t :
  execution program ext call run -> client_interval program b run start last -> fork_window call run start n (S last) ->
  start <= n <= j -> t < last -> action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Reaped p Int.zero))) ->
  action_at run t = Some (KernelEvent (ProcessAction p (Exited Int.zero))) -> t < j.
Proof.
  intros Exec Client Window Time Limit Wait Exit. destruct (Nat.lt_ge_cases t j); [assumption|].
  exfalso. pose proof (action_running _ _ _ _ _ _ _ Exec Exit) as Active.
  destruct (running_source program ext call run b j t p Exec ltac:(intros i op B; apply Client; lia) ltac:(lia) Active)
    as [Before|(birth & parent & Earlier & Created & Live)].
  - exact (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Wait (Before j ltac:(lia))).
  - destruct (Window birth parent p ltac:(lia) Created). lia.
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

Theorem broadcast_reaped lane stop p : stop <= last -> broadcast run sid lane start stop -> In p ids ->
  Input.role (worker_key ids actors p) = Input.Produces -> Input.kind (worker_key ids actors p) = lane ->
  exists j, n <= j < stop /\ action_at run j = Some (KernelEvent (ProcessAction root (Reaped p Int.zero))).
Proof.
  intros Limit (first & k & pid & amount & (Range & Bound) & _ & Lock & Held & End) Member Role Kind.
  pose proof (broadcast_parent points program call run b cfg sid conf records tasks start last ids actors order picked
    first k pid lane amount Linked Exec Owners Scan Range ltac:(lia) Lock Held End) as ->.
  destruct Launch as [_ _ _ _ _ _ _ _ Size Slots History _ Trace _]. destruct Done as [Parent _ _ _ _ _ _ _].
  assert (After : n <= k).
  { destruct (Nat.lt_ge_cases k n); [|assumption]. exfalso. exact (deadline_launch_quiet _ _ _ _ _ _ Trace k _ ltac:(lia) (proj1 End)). }
  rewrite <- (proj2 (spawn_fills_pid_table ids)) in Member.
  destruct (publication_after_wait program call run c sid conf records tasks ids actors _ start finish _ _
    _ n order final last k lane amount p Size (proj1 (launch_history_index _ _ _ _ History)) Parent Slots
    ltac:(lia) End Member Role Kind) as (j & T & Reaped). exists j. split; [lia|exact Reaped].
Qed.

Theorem broadcast_exits lane stop f : ProductionComposition.fault_free run ->
  observed_timeline program call run conf records c start actors tasks ids last f ->
  stop <= last -> broadcast run sid lane start stop ->
  forall a, Input.actor_exists conf a -> Input.role a = Input.Produces -> Input.kind a = lane ->
    Exists (Observation.exited_producer a) (interval f start stop).
Proof.
  intros Healthy (At & _ & _ & _ & Hist & _) Limit Close a ExistsA Role Kind.
  destruct (Hist a ExistsA) as (_ & birth & h & Eq & Life). rewrite Role in Life.
  destruct (producer_exit _ _ _ _ _ _ Life) as (e & Member & Key & Op).
  assert (Seen : In e (interval f start last)).
  { assert (InTrack : In e (filter (fun x => Input.actor_key_eqb (Observation.who x) a) (interval f start last)))
      by (rewrite Eq; right; exact Member). apply filter_In in InTrack. exact (proj1 InTrack). }
  apply interval_members in Seen as (t & Within & Here).
  destruct (At t e Here) as (_ & _ & p & Child & Who & _ & i & _ & _ & Occurs).
  rewrite Op in Occurs. rewrite <- Key, Who in Role, Kind.
  destruct (broadcast_reaped _ _ _ Limit Close Child Role Kind) as (j & Time & Wait).
  pose proof (proj1 (proj1 (proj2 Scan))) as Client.
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client) as Window.
  assert (Le : start <= n).
  { destruct Launch as [_ _ _ _ _ _ _ _ _ _ History Later _ _].
    assert (start <= finish) by (clear -History; induction History; lia). lia. }
  pose proof (exit_before_wait program _ call run b start n last p j t Exec Client Window ltac:(lia) (proj2 Within) Wait
    (actual_exit _ _ _ _ _ _ _ _ _ _ _ _ Occurs)) as Earlier.
  apply Exists_exists. exists e. split; [apply interval_members; exists t; split; [lia|exact Here]|exact (conj Key Op)].
Qed.
End Collection.
