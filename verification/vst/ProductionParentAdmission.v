From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps.
From SemFlow Require Import MainClight MainForkEntry MainReapTable ProcessCore ProcessMutex ProcessSleep
  ProductionAllocation ProductionAttachedPool ProductionBalances ProductionBalanceScan ProductionCollectBack
  ProductionCollectCounts ProductionCollectDispatch ProductionCollectLoop ProductionCollectResume ProductionCollectStart
  ProductionCommitSpan ProductionCritical ProductionExecution ProductionFairClose ProductionFairEvent ProductionFairReport
  ProductionGetLabels ProductionHeldEntry ProductionMutexInterval ProductionOwnerInduction ProductionParentFrame
  ProductionParentHistory ProductionParentOwners ProductionParentPrefix ProductionPrivateSteps ProductionPublicImage
  ProductionPublicOrigin ProductionPublicScan ProductionQueueReplay ProductionReapReport ProductionReapSlots
  ProductionSemop ProductionSpawn ProductionTraceBudget ProductionTraceReserve SysV.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input Observation ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.

Section Admission.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (c : Collector) (sid : int)
  (conf : Input.Configuration) (records : list Input.InputRecord) (tasks : list ConfigTask.TaskEntry)
  (ids : list positive) (actors : list ConfigActors.ActorCell) (start finish : nat).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let key := worker_key ids actors.
Let prior := parent_prefix program call run c sid conf records tasks ids actors start.
Let chain := parent_chain program run pid b cfg sid conf records tasks.
Let payload := live_payload c sid conf actors tasks.

(* Limit the client obligations to actual call sites. In particular a
   no-commit suffix extending into teardown is not a new entry point. *)
Definition parent_site slots t :=
  (exists i child te jm, 0 <= i < Zlength slots /\ Znth i slots = Some child /\
    PTree.get _index te = Some (counter i) /\ PTree.get _pid__1 te = Some (pid_result child) /\
    back_site call run c (upd_Znth i slots None) (payload slots) te jm (report_control (caller c) (pid_addr c)
      (counts_addr c) (status_addr c) te (run_addr c) cfg i child) t) \/
  (exists bit te jm, live_count actors slots bit = 0 /\ back_site call run c slots (payload slots) te jm (close_at c te bit) t).

Definition parent_clients := forall slots t, prior slots t -> tracks_forks ids slots -> parent_site slots t ->
  client_interval program b run start t /\ pending_clients program b run pid t /\
  forall first, (t < first)%nat -> private_span run pid t first -> batch_event run first pid sid lock_batch Committed ->
    public_interval program b cfg tasks run start (S first) /\ while_held program b run pid first.

Definition prefix_workers := forall first done rest picked,
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  chain start first (map key done) -> Permutation ids (done ++ rest) -> batch_event run first pid sid lock_batch Committed ->
  public_interval program b cfg tasks run start (S first) -> get_labels run b sid conf records tasks (S first) picked ->
  parent_step program call run b cfg sid conf records tasks start (S first) plan ->
  owner_step program run b cfg sid conf records tasks start (S first) plan.

Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (ProductionDiagnostics.linux_integration points) call run)
  (Valid : Input.valid_input (input_image call) conf records)
  (Prefix : ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks))
  (Origin : pool_origin call conf records (at_state run start) b sid) (Size : Zlength ids = Zlength actors)
  (History : launch_history (collector_launch call run c actors tasks) start ids finish)
  (Inputs : forall ep st, current_process (at_state run start) pid = Some (process None ep (Running st)) ->
    ProductionMainChildren.mapped_inputs program b cfg tasks ep (state_mem st))
  (Unique : NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)))
  (Workers : prefix_workers).

Theorem funded_parent_lock first done rest : chain start first (map key done) -> Permutation ids (done ++ rest) ->
  public_interval program b cfg tasks run start (S first) -> batch_event run first pid sid lock_batch Committed ->
  exists na nb live i used pending, free_pool conf tasks (at_state run first) b sid na nb live i /\
    reserve conf records i used (map Report (map key rest) ++ pending).
Proof.
  intros Chain Perm Interval Lock. pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ Chain) as Range.
  destruct (finite_get_labels _ run b sid conf records tasks (S first) Valid Unique) as (picked & Labels).
  set (plan := fork_plan pid ids actors records (done ++ rest) picked).
  destruct (prefix_owners program call run c sid conf records tasks ids actors start first done rest picked Chain Interval)
    as (Parent & Balance).
  pose proof (Workers first done rest picked Chain Perm Lock Interval Labels Parent) as Step.
  assert (Scan : forall t, (start <= t <= S first)%nat -> owner_path program run b cfg sid conf records tasks start t plan ->
      accounted_interval program run b cfg sid conf records tasks start t (balances run start plan)).
  { intros t Bound Past. exact (fork_scan _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ _ _ _ _ _ picked Exec Valid Prefix Origin Size
      History Perm Inputs (public_slice _ _ _ _ _ _ _ start t Interval ltac:(lia) ltac:(lia)) Past). }
  pose proof (Scan (S first) ltac:(lia) (owner_induction _ _ _ _ _ _ _ _ _ _ _ Scan Step)) as Account.
  pose proof (balance_available run start plan pid first _ (or_introl eq_refl) Balance) as Funds.
  destruct (funded_acquisition _ _ _ _ _ _ _ _ _ _ start (S first) _ first _ _ _ _ Linked Exec Account ltac:(lia)
    AcquireLock Lock Funds) as (_ & na & nb & live & i & q & used & pending & Free & _ & _ & Paid).
  exists na,nb,live,i,used,(pending ++ due q). split; [exact Free|]. unfold booked in Paid. now rewrite <- app_assoc in Paid.
Qed.
Context (Clients : parent_clients).

Lemma admit_site slots t (credit : Z -> Prop) : prior slots t -> tracks_forks ids slots -> parent_site slots t ->
  (forall done, Permutation ids (done ++ outstanding slots) -> exists rest, Permutation ids (done ++ rest) /\
    forall i used pending, reserve conf records i used (map Report (map key rest) ++ pending) -> credit i) ->
  parent_admission program call run c sid conf tasks t credit.
Proof.
  intros Prior Tracked Site Charge.
  destruct (Clients slots t Prior Tracked Site) as (Before & Pending & During).
  destruct Prior as (done & Perm & Chain & _). pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ Chain) as Range.
  split.
  - eapply attached_interval_backing; [exact Exec|exact Range|exact (proj1 Origin)|].
    intros j e B A. destruct (Before j e B A) as (op & Eq & _). now exists op.
  - split.
    + destruct (interval_live_mutex _ _ _ _ start t b sid None Exec Range
        ltac:(split; [exact (proj1 (proj2 (proj2 Origin)))|intros p Eq; discriminate Eq]) Before) as (owner & Mutex & _).
      eapply pending_private_set; [exact Exec|exact Mutex|exact Pending].
    + intros first Later Wait Lock. destruct (During first Later Wait Lock) as (Interval & Held). split; [exact Held|].
      destruct (Charge done Perm) as (rest & Order & Pay).
      assert (Prior : chain start first (map key done)).
      { rewrite <- (app_nil_r (map key done)). eapply ProductionParentOwners.parent_join; [exact Chain|].
        apply parent_gap; [lia|now apply quiet_private]. }
      destruct (funded_parent_lock first done rest Prior Order Interval Lock) as (na & nb & live & i & used & pending & Free & Paid).
      exists na,nb,live,i. exact (conj Free (Pay i used pending Paid)).
Qed.

Theorem admit_parent : report_admission program call run c sid conf records tasks ids actors prior /\
  close_admission program call run c sid conf tasks ids actors prior.
Proof.
  split.
  - intros slots i child te jm t Prior Tracked Range Entry Id Pid Site.
    eapply admit_site; [exact Prior|exact Tracked|left; exists i,child,te,jm; auto|].
    intros done Perm. exists (child :: outstanding (upd_Znth i slots None)). split.
    + eapply Permutation_trans; [exact Perm|]. apply Permutation_app_head. exact (remove_reported ids slots i child Tracked Range Entry).
    + intros index used pending Paid. cbn [map app] in Paid. unfold key in Paid.
      rewrite (reaped_actor _ _ _ _ _ Size (proj1 (launch_history_index _ _ _ _ History)) Tracked Range Entry) in Paid.
      eexists; eexists; exact Paid.
  - intros slots bit te jm t Prior Tracked Zero Site.
    eapply admit_site; [exact Prior|exact Tracked|right; exists bit,te,jm; auto|].
    intros done Perm. exists (outstanding slots). split; [exact Perm|intros; exact I].
Qed.
End Admission.
