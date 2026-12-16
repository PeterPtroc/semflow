From Coq Require Import Classical_Prop Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers.
From SemFlow Require Import MainForkEntry ProcessCore ProcessMutex ProcessSleep ProductionAllocation
  ProductionAttachedPool ProductionBalances ProductionBalanceScan ProductionClientInduction ProductionCollectLoop
  ProductionCollectStart ProductionConsumerSearch ProductionCritical ProductionExecution ProductionFairCollection
  ProductionInitialPool ProductionLifetime ProductionMutexInterval ProductionMutexSchedule ProductionParentOwners
  ProductionPermitInterval ProductionPrivateSteps ProductionPublicScan ProductionSemop ProductionWorkerTarget SysV TraceMutex.
From SemFlow Require ConfigActors ConfigTask Input ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation commit run t pid batch :=
  (action_at run t = Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed)))).
Local Notation client run t pid batch :=
  (mutex_request (host_of (at_state run t)) pid (SemopEnded batch Committed)).

(* The client invariant ends before the observed syscall. Its nonempty
   batch and successful result come from the actual kernel reduction. *)
Lemma cut_commit points program call run b cfg sid conf records tasks start j stock who batch :
  execution program (linux points) call run -> (start <= j)%nat ->
  accounted_interval program run b cfg sid conf records tasks start j stock -> commit run j who batch ->
  batch_replay (at_state run j) who -> batch_event run j who sid batch Committed.
Proof.
  intros Exec Time (Initial & [Client _] & _) Action Replay.
  destruct (initial_free_pool _ _ _ _ _ _ Initial) as (Attached & Live & _).
  pose proof (attached_interval_backing _ _ _ _ start j _ _ Exec Time Attached
    ltac:(intros t e B A; destruct (Client t e B A) as (op & -> & _); now exists op)) as Full.
  destruct (interval_live_mutex _ _ _ _ _ _ _ _ _ Exec Time Live Client) as (owner & At & _).
  pose proof (proj2 (attached_commit_action _ _ _ _ _ _ _ _ Exec Full Action)) as Stock.
  destruct (proj1 At) as (v & Values & _).
  destruct (production_batch_commit _ _ _ _ _ _ _ Stock Values) as (After & Check & Undo).
  split; [exact Action|]. exists v, (sum_batch batch v). refine (conj Values (conj After (conj _ Replay))). rewrite Undo.
  destruct batch; [|constructor; exact Check]. exfalso.
  destruct Stock as (prog & Link & Schedule). inversion Schedule as [x y self current original synced op life region Look Run In Red Out]; subst.
  exact (reduce_semop_nonempty _ _ _ _ _ _ _ _ _ _ Red eq_refl).
Qed.

Lemma bad_frontier program run b cfg sid conf records tasks start plan j who batch :
  commit run j who batch -> (batch_replay (at_state run j) who -> ~ client run j who batch) ->
  commit_frontier program run b cfg sid conf records tasks start j plan j who j.
Proof.
  intros Act Bad. split; [lia|]. split; intros actual other (At & v & a & _ & _ & _ & Replay) TypeOf; specialize (Bad Replay);
    assert (other = batch) as -> by congruence.
  - exfalso. apply Bad. now left.
  - intro Held. apply Bad. now right.
Qed.

Section Steps.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let cut := cut_state program call run conf records c start sid actors tasks ids.
Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Valid : Input.valid_input (input_image call) conf records)
  (Launch : launched program call run conf records c start finish n sid actors tasks ids).

Theorem worker_boundary_client j who cell birth done rest picked :
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  worker_boundary run who j -> nth_error ids cell = Some who ->
  (start <= birth < finish)%nat -> (birth < j)%nat -> 0 <= Z.of_nat cell < Zlength actors ->
  collector_launch call run c actors tasks (Z.of_nat cell) who birth -> live_through run who (S birth) j ->
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)) ->
  cut j done rest picked -> exists batch, batch_event run j who sid batch Committed /\ client run j who batch.
Proof.
  intros plan Event At Time Early Index Child Alive Grant (Interval & Schedule & Labels & Past & Scan).
  apply NNPP. intro Bad.
  assert (Query : commit_frontier program run b cfg sid conf records tasks start j plan j who j).
  { destruct (classic (exists batch, commit run j who batch)) as [(batch & Act)|No].
    - apply (bad_frontier _ _ _ _ _ _ _ _ _ _ _ _ _ Act). intros Replay Good. apply Bad. exists batch.
      split; [exact (cut_commit _ _ _ _ _ _ _ _ _ _ start j _ _ _ Exec ltac:(lia) Scan Act Replay)|exact Good].
    - split; [lia|]. split; intros actual batch [Act _]; exfalso; apply No; now exists batch. }
  destruct Launch as [_ Prefix (_ & Cfg & _) _ Text _ _ Count _ _ _ _ _ _].
  exact (frontier_worker_target points program call run (collector_errno c) b (Kseq reap_tail (caller c)) (collector_env c)
    (run_addr c) cfg (flag_addr c) actors tasks (Z.of_nat cell) who birth conf records start j plan j sid j
    Linked Exec Healthy Valid Prefix eq_refl eq_refl Cfg Text Index (proj2 Count) Child ltac:(lia) (Nat.le_refl _) Alive
    (or_intror (nth_error_In _ _ At)) Grant Labels Interval Query Event Past Scan).
Qed.

Theorem worker_commit_client j batch who cell birth done rest picked :
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  commit run j who batch -> nth_error ids cell = Some who ->
  (start <= birth < finish)%nat -> (birth < j)%nat -> 0 <= Z.of_nat cell < Zlength actors ->
  collector_launch call run c actors tasks (Z.of_nat cell) who birth -> live_through run who (S birth) j ->
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)) ->
  cut j done rest picked -> client run j who batch.
Proof.
  intros plan Act At Time Early Index Child Alive Grant Cut.
  destruct (worker_boundary_client _ _ _ _ _ _ _ (commit_boundary _ _ _ _ Act) At Time Early Index Child Alive Grant Cut)
    as (actual & [Event _] & Good). now replace batch with actual by congruence.
Qed.

Theorem worker_event_client j event who cell birth done rest picked :
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  action_at run j = Some event -> event_process event = Some who -> nth_error ids cell = Some who ->
  (start <= birth < finish)%nat -> (birth < j)%nat -> 0 <= Z.of_nat cell < Zlength actors ->
  collector_launch call run c actors tasks (Z.of_nat cell) who birth -> live_through run who (S birth) j ->
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)) ->
  cut j done rest picked -> exists op, event = KernelEvent op /\ timer_client (host_of (at_state run j)) op /\ replay_op (at_state run j) op.
Proof.
  intros plan Act Selected At Time Early Index Child Alive Grant Cut.
  destruct (classic (worker_local (at_state run j) event)) as [Local|Other].
  - destruct event as [op| | |]; try contradiction. exists op. split; [reflexivity|].
    split.
    + destruct op as [|p action| |]; try exact I. destruct action; try contradiction; try exact I.
      destruct ret; try contradiction; exact I.
    + destruct op as [|p action|p|p wake]; try exact Local; try contradiction.
      * destruct action; try exact Local; try contradiction. destruct ret; exact Local || contradiction.
      * intros req Pending. exact (proj2 (Local req Pending)).
  - destruct (worker_boundary_client j who cell birth done rest picked
      (ex_intro _ event (conj Act (conj Selected Other))) At Time Early Index Child Alive Grant Cut)
      as (batch & (Event & v & a & _ & _ & _ & Replay) & Good).
    rewrite Act in Event. injection Event as ->. eexists. exact (conj eq_refl (conj Good Replay)).
Qed.

Local Lemma locked_commit_client first last rel j batch stock :
  (start <= first <= j /\ j <= last)%nat -> batch_event run first pid sid lock_batch Committed ->
  permit_interval run (Some pid) (S first) last -> batch_event run last pid sid rel Committed -> release_batch rel ->
  accounted_interval program run b cfg sid conf records tasks start j stock -> commit run j pid batch ->
  client run j pid batch.
Proof.
  intros Range Lock Quiet Release Class Scan Act.
  destruct (Nat.eq_dec first j) as [->|Earlier].
  { destruct Lock as [At _]. assert (batch = lock_batch) as -> by congruence. left. constructor. }
  destruct (Nat.eq_dec last j) as [->|Later].
  2: { exfalso. exact (proj2 (permit_owner _ _ _ _ j Quiet ltac:(lia)) batch Act). }
  destruct Release as [At _]. assert (batch = rel) as -> by congruence. right. split; [exact Class|].
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) AcquireLock Lock)
    as (_ & Interval & na & nb & live & i & _ & (Attached & Live & _) & _).
  destruct (critical_prefix _ _ _ _ first j _ _ _ _ Exec ltac:(lia) Attached Live AcquireLock Lock
    ltac:(intros t e B; apply (proj1 Interval); lia) Quiet) as (_ & _ & _ & Held).
  apply (holds_iff _ _ _ _ (proj1 Held)). reflexivity.
Qed.

Lemma parent_commit_client lo hi keys j batch stock :
  parent_chain program run pid b cfg sid conf records tasks lo hi keys -> (start <= lo)%nat -> (lo <= j < hi)%nat ->
  accounted_interval program run b cfg sid conf records tasks start j stock -> commit run j pid batch ->
  client run j pid batch.
Proof.
  induction 1 as [lo hi Le Gap|lo mid hi l r L IH R IR|first last a Time Lock Quiet Release Body|
    first last lane count Time Lock Quiet Release Body]; intros Born Range Scan Act.
  - exfalso. exact (Gap j batch Range Act).
  - destruct (Nat.lt_ge_cases j mid); [apply IH|apply IR]; try assumption; try lia.
    pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ L). lia.
  - exact (locked_commit_client first last _ j batch stock ltac:(lia) Lock Quiet Release ReleaseUnlock Scan Act).
  - exact (locked_commit_client first last _ j batch stock ltac:(lia) Lock Quiet Release (ReleasePublish _ _) Scan Act).
Qed.

Theorem root_commit_client stop j batch done rest picked :
  root_window program call run conf records c start finish n sid actors tasks ids stop -> (start <= j < stop)%nat ->
  commit run j pid batch -> cut j done rest picked -> client run j pid batch.
Proof.
  intros Window Range Act (_ & _ & _ & _ & Scan).
  destruct (window_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Window)
    as (past & future & _ & edge & Chain & End).
  destruct (Nat.lt_ge_cases j edge).
  - exact (parent_commit_client start edge _ j batch _ Chain (Nat.le_refl _) ltac:(lia) Scan Act).
  - destruct End as [Bound|[[Lock _] Held]]; [lia|]. destruct (Nat.eq_dec edge j) as [->|Ne].
    + assert (batch = lock_batch) as -> by congruence. left. constructor.
    + exfalso. exact (proj2 (permit_owner _ _ _ _ j Held ltac:(lia)) batch Act).
Qed.
End Steps.
