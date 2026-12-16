From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers.
From SemFlow Require Import MainForkEntry ProcessCore ProcessMutex ProcessSleep ProductionAllocation
  ProductionBalances ProductionBalanceScan ProductionBirth ProductionCollectLoop ProductionCollectStart
  ProductionExecution ProductionFairCollection ProductionFamily ProductionHeldEntry ProductionGetLabels ProductionLifetime
  ProductionMutexInterval ProductionOwnerInduction ProductionParentOwners ProductionPermitInterval
  ProductionTraceBudget ProductionTraceReserve ProductionPublicImage ProductionPublicScan ProductionQueueReplay ProductionPublicOrigin ProductionCritical ProductionSemop ProductionSpawn ProductionWorkerTarget SysV.
From SemFlow Require ConfigActors ConfigTask Input ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Section Prefix.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let key := worker_key ids actors.
Let chain := parent_chain program run pid b cfg sid conf records tasks.
Let interval := public_interval program b cfg tasks run start.
Let launched_here := launched program call run conf records c start finish n sid actors tasks ids.

(* The root may still hold the mutex at the cut. In that case the
   unfinished call costs no credit yet and cannot contain another lock. *)
Definition root_schedule stop done rest := Permutation ids (done ++ rest) /\ exists edge,
  chain start edge (map key done) /\ ((stop <= edge)%nat \/
    batch_event run edge pid sid lock_batch Committed /\ permit_interval run (Some pid) (S edge) stop).

Lemma root_schedule_cut stop done rest t : root_schedule stop done rest -> (t <= stop)%nat -> root_schedule t done rest.
Proof.
  intros (Perm & edge & Chain & End) Le. split; [exact Perm|]. exists edge. split; [exact Chain|].
  destruct End as [Bound|[Lock Held]]; [left; lia|right; split; [exact Lock|]]. intros j who op B. apply Held. lia.
Qed.

Lemma root_cut_owners stop done rest picked :
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  root_schedule stop done rest -> interval stop -> parent_step program call run b cfg sid conf records tasks start stop plan.
Proof.
  intros plan (_ & edge & Chain & End) Interval target ac na nb live i q paid Range Acquire Event _ Free Public Rep Book _ _.
  destruct (Nat.lt_ge_cases target edge) as [Earlier|Later].
  - assert (Credit : balance run start plan pid start = map Report (map key done ++ map key rest)).
    { rewrite balance_start, <- map_app. unfold plan, fork_plan. cbn [grant]. destruct Pos.eq_dec; [reflexivity|contradiction]. }
    exact (parent_target _ _ _ _ _ _ _ _ _ start stop plan _ _ _ Chain (Nat.le_refl _) eq_refl (or_introl eq_refl)
      Interval (map key rest) Credit target ac na nb live i q paid ltac:(lia) (proj2 Range) Acquire Event Free Public Rep Book).
  - destruct End as [Bound|[Lock Held]]; [lia|]. destruct (Nat.eq_dec target edge) as [->|Other]; [now left|].
    exfalso. exact (proj2 (permit_owner _ _ _ _ target Held ltac:(lia)) ac (proj1 Event)).
Qed.

Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Valid : Input.valid_input (input_image call) conf records)
  (Launch : launched_here) (Origin : launch_origin program call conf records (at_state run start) b sid cfg tasks).

Lemma cut_spawning stop : interval stop -> spawning run start (Nat.min stop finish).
Proof.
  intros [Client _] j who child raw Range Act.
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client) as Window.
  assert (Root : root_forks run pid start stop) by
    (intros i p q B A; exact (proj1 (Window i p q ltac:(lia) A))).
  pose proof (deadline_family _ _ _ _ _ _ _ _ _ _ Exec (proj1 Origin) Client Root j ltac:(lia)) as All.
  pose proof (deadline_family_wait _ _ _ _ _ _ _ _ Exec All Act) as ->.
  destruct Launch as [_ _ _ _ _ _ _ _ _ _ _ Later Trace _].
  destruct (Trace j _ ltac:(lia) Act eq_refl) as [[Bad _]|(p & _ & _ & Bad & _)]; discriminate Bad.
Qed.

Lemma cut_grant stop order picked who cell birth :
  let plan := fork_plan pid ids actors records order picked in
  interval stop -> nth_error ids cell = Some who -> (start <= birth < finish)%nat -> (birth < stop)%nat ->
  action_at run birth = Some (KernelEvent (ProcessAction pid (Forked who))) ->
  0 <= Z.of_nat cell < Zlength actors /\
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)).
Proof.
  intros plan Interval At Time Early Fork.
  pose proof (cut_spawning stop Interval) as Spawn.
  destruct Launch as [_ _ _ _ _ _ _ _ Size _ History _ _ _].
  assert (Index : 0 <= Z.of_nat cell < Zlength actors).
  { rewrite <- Size, Zlength_correct. assert (cell < length ids)%nat by (apply nth_error_Some; congruence). lia. }
  split; [exact Index|].
  pose proof (participant_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ History) as Unique.
    rewrite (fork_balance program _ call run start (Nat.min stop finish) b pid who birth plan Exec
      ltac:(intros j e B; apply (proj1 Interval); lia) Spawn ltac:(lia) Fork).
    unfold plan, pid. rewrite (fork_grant _ _ _ records order picked _ _ Size Unique At). reflexivity.
Qed.

Theorem cut_owners stop done rest picked :
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  root_schedule stop done rest -> interval stop -> get_labels run b sid conf records tasks stop picked ->
  owner_step program run b cfg sid conf records tasks start stop plan.
Proof.
  intros plan Schedule Interval Labels first who ac na nb live i q paid Range Acquire Event Steps Free
    Public Rep Book Past Scan.
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch (proj1 Interval)) as Window.
  pose proof (action_running _ _ _ _ _ _ _ Exec (proj1 Event)) as Active.
  destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Launch (proj1 Range)
    ltac:(intros t e B; apply (proj1 Interval); lia) ltac:(intros t p x B; apply Window; lia) Active)
    as [(-> & Before)|(cell & birth & At & Time & Early & Child & Alive)].
  - exact (root_cut_owners _ _ _ picked Schedule Interval first ac na nb live i q paid Range Acquire Event Steps
      Free Public Rep Book Past Scan).
  - destruct (cut_grant stop (done ++ rest) picked who cell birth Interval At Time ltac:(lia) (proj1 Child)) as [Index Grant].
    destruct Launch as [_ Prefix (_ & Cfg & _) _ Text _ _ Count _ _ _ _ _ _].
    exact (deadline_worker_target points program call run (collector_errno c) b (Kseq reap_tail (caller c)) (collector_env c)
      (run_addr c) cfg (flag_addr c) actors tasks (Z.of_nat cell) who birth conf records start stop plan first sid ac
      Linked Exec Healthy Valid Prefix eq_refl eq_refl Cfg Text Index (proj2 Count) Child ltac:(lia) (proj2 Range) Alive
      (or_intror (nth_error_In _ _ At)) Grant Labels Interval Acquire Event Past Scan na nb live i q paid Free Public Rep Book).
Qed.

Theorem cut_account stop done rest : (start <= stop)%nat -> root_schedule stop done rest -> interval stop ->
  exists picked, let plan := fork_plan pid ids actors records (done ++ rest) picked in
  get_labels run b sid conf records tasks stop picked /\ owner_path program run b cfg sid conf records tasks start stop plan /\
  accounted_interval program run b cfg sid conf records tasks start stop (balances run start plan).
Proof.
  intros Time Schedule Interval. pose proof Launch as [_ Prefix _ _ _ Unique _ _ Size _ History _ _ _].
  destruct (finite_get_labels _ run b sid conf records tasks stop Valid Unique) as (picked & Labels).
  exists picked. split; [exact Labels|]. set (plan := fork_plan pid ids actors records (done ++ rest) picked).
  assert (Scan : forall t, (start <= t <= stop)%nat -> owner_path program run b cfg sid conf records tasks start t plan ->
      accounted_interval program run b cfg sid conf records tasks start t (balances run start plan)).
  { intros t Bound Past. exact (fork_scan _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ _ _ _ _ _ picked Exec Valid Prefix (proj1 Origin) Size
      History (proj1 Schedule) (proj2 Origin) (public_slice _ _ _ _ _ _ _ start t Interval ltac:(lia) ltac:(lia)) Past). }
  pose proof (owner_induction _ _ _ _ _ _ _ _ _ _ _ Scan (cut_owners _ _ _ _ Schedule Interval Labels)) as Path.
  exact (conj Path (Scan stop ltac:(lia) Path)).
Qed.
End Prefix.
