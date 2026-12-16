From Coq Require Import Classical_Prop Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Coqlib Integers Maps Memory Values.
From SemFlow Require Import ClightStackPrivate ProductionAttachedPool ProductionStackPrivate ProductionPublicStack ProductionPublicOrigin ProductionIntervalPool ProductionPoolFrame ProductionClientRoot ProductionClientMemory ProductionControl.
From SemFlow Require MainMmap MainChildEntry MainForkEntry MainIpcReturn ProductionMainRead ScalarImage.
From SemFlow Require Import MainReapTable ProcessCore ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionClientFrame ProductionClientCommit ProductionFamily ProductionPrivateReply ProductionWriteSites ProductionClientInduction ProductionClientPrefix ProductionCollectLoop ProductionCollectStart ProductionCommitSpan ProductionExecution
  ProductionFairClose ProductionFairCollection ProductionFairEvent ProductionGetLabels ProductionLifetime
  ProductionMutexSchedule ProductionPrivateSchedule ProductionMutexInterval ProductionOwnerInduction ProductionParentAdmission ProductionParentFrame ProductionParentHistory
  ProductionParentOwners ProductionParentPrefix ProductionPermitInterval ProductionPrivateSteps ProductionPublicImage ProductionPublicScan
  ProductionReapSlots ProductionRootKernel ProductionSemop ProductionSpawn ProductionWorkerBase SysV.
From SemFlow Require ConfigActors ConfigTask Input ProcessWritev ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Section Frames.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let cut := cut_state program call run conf records c start sid actors tasks ids.
Let protect j := protected program b cfg tasks (at_state run j).
Let writes j who op := forall a, protect j who a -> write_site program a (at_state run j) op.
Let window := root_window program call run conf records c start finish n sid actors tasks ids.

Definition worker_csteps := forall j who cell birth done rest picked,
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  action_at run j = Some (KernelEvent (ProcessAction who CStep)) -> nth_error ids cell = Some who ->
  (start <= birth < finish)%nat -> (birth < j)%nat -> 0 <= Z.of_nat cell < Zlength actors ->
  collector_launch call run c actors tasks (Z.of_nat cell) who birth -> live_through run who (S birth) j ->
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)) ->
  cut j done rest picked -> writes j who (ProcessAction who CStep).

Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Valid : ProductionComposition.valid_invocation call conf records)
  (Launch : launched program call run conf records c start finish n sid actors tasks ids)
  (Origin : launch_origin program call conf records (at_state run start) b sid cfg tasks).

(* A mapped block must exist in the source, even if the latest writes
   have not yet been exported by the current holder. *)
Lemma cut_block_valid j locus who a t other p st : (start <= t <= j)%nat ->
  public_interval program b cfg tasks run start j -> protect locus who a ->
  current_process (at_state run t) other = Some p -> life p = Running st -> Mem.valid_block (state_mem st) a.
Proof.
  intros Time Interval Protect Found Running.
  destruct (public_origin _ _ _ _ _ _ _ _ _ Valid (proj1 Origin) (proj2 Origin))
    as (_ & bytes & common & _ & _ & State & _).
  assert (Used : public_pool program b cfg tasks other a <> None).
  { assert (H : public_domain program b cfg tasks a = true).
    { apply public_selected. destruct Protect as [[-> _]|[Read _]]; [now left|now right]. }
    unfold public_pool, public_image, ScalarImage.image_injection. rewrite H. discriminate. }
  destruct (classic (Mem.valid_block (state_mem st) a)) as [Live|Free]; [exact Live|exfalso]. apply Used.
  eapply public_slot_private with (t:=t) (start:=start); [exact Linked|exact Exec|lia|exact State| |].
  { destruct Interval as [Client Read]; split; intros i e B; [apply Client|apply Read]; lia. }
  intros f data target mem Images. destruct (Images other _ _ Found Running) as (_ & synced & Import & Inj).
  eapply Mem.mi_freeblocks; [exact Inj|]. unfold Mem.valid_block in *.
  rewrite (Mem.nextblock_storebytes _ _ _ _ _ Import). exact Free.
Qed.

Lemma collector_apart j who a : protect j who a -> apart_env a (collector_env c).
Proof.
  intro Protect. destruct (collector_slots_private _ _ _ _ _ _ _ _ _ _ _ _ _ Launch j who a Protect) as (P & C & S).
  intros id x ty Eq. unfold collector_env, MainChildEntry.child_env in Eq.
  repeat (rewrite PTree.gsspec in Eq; destruct (peq _ _); [injection Eq as <- <-; congruence|]).
  rewrite PTree.gempty in Eq. discriminate Eq.
Qed.

Lemma worker_stack j locus who a cell birth : (start <= birth < j)%nat ->
  public_interval program b cfg tasks run start j -> protect locus who a ->
  collector_launch call run c actors tasks cell who birth -> live_through run who (S birth) j ->
  stack_frame below_main a who (runtime (at_state run j)).
Proof.
  intros Time Interval Protect (_ & _ & _ & te & jm & _ & _ & _ & At & _) Alive.
  eapply stack_interval with (born:=S birth); [exact Linked|exact Exec| |lia|exact Alive| |exact At|].
  - intros i e B. apply (proj1 Interval); lia.
  - intros t p st B. exact (cut_block_valid j locus who a t who p st ltac:(lia) Interval Protect).
  - intro m. pose proof Launch as [(le & regs & fd & Caller & _) _ _ _ _ _ _ _ _ _ _ _ _ _].
    rewrite Caller. split; [intros _; exact (collector_apart locus who a Protect)|].
    split; [intro Bad; exact (False_rect _ (Bad eq_refl))|exact I].
Qed.

Lemma ticket_writes j who : (start <= j)%nat -> public_interval program b cfg tasks run start j ->
  c_ticket (at_state run j) who -> (forall a, protect j who a -> stack_frame below_main a who (runtime (at_state run j))) ->
  writes j who (ProcessAction who CStep).
Proof.
  intros Time Interval Ticket Stack a Protect.
  destruct (attached_interval_backing _ _ _ _ start j _ _ Exec Time (proj1 (proj1 Origin))
    ltac:(intros t e B A; destruct (proj1 Interval t e B A) as (op & -> & _); now exists op))
    as (Attached & (bytes & Map & _) & _).
  assert (Visible : visible_mapping (at_state run j) (Some who) = mapping (host_of (at_state run j)))
    by (unfold visible_mapping, uses_shared_view; now rewrite Attached).
  destruct Ticket as [Ticket _]. specialize (Ticket program a Linked Visible (fun p st Found Running =>
    conj (cut_block_valid j j who a j who p st ltac:(lia) Interval Protect Found Running)
      (proj1 (Stack a Protect) p st Found Running)) True).
  assert (Permit : True -> forall data, mapping (host_of (at_state run j)) = Some (shared_view a data) ->
       ~ holds (host_of (at_state run j)) who).
  { intros _ data Eq. rewrite Map in Eq. injection Eq as <- <-. destruct Protect as [[_ Away]|[_ Bad]];
      [exact Away|contradiction (Bad eq_refl)]. }
  intros p st fresh Found Running Sync next reduced Reduce AttachedMap.
  destruct (Ticket Permit p st fresh Found Running Sync next reduced Reduce AttachedMap) as [Keep|[Bad _]];
    [|exact (False_rect _ (Bad I))].
  eapply Mem.unchanged_on_implies; [exact Keep|]. intros x z Eq _. exact (conj Eq (or_introl I)).
Qed.

Theorem actual_root_csteps : root_csteps program call run conf records c start finish n sid actors tasks ids.
Proof.
  intros stop j done rest picked Window Range Act Alive Cut.
  pose proof (window_actions _ _ _ _ _ _ _ _ _ _ _ _ _ Launch stop Window j _ Range Act eq_refl) as Ticket.
  apply (ticket_writes j pid (proj1 Range) (proj1 Cut) Ticket).
  intros a Protect.
  pose proof Launch as [(le & regs & fd & Caller & _ & _ & _ & _ & _ & _ & _ & _ & _ & ep & base & te & At) _ _ _ _ _ _ _ _ _ _ _ _ _].
  eapply stack_interval with (born:=start); [exact Linked|exact Exec|exact (proj1 (proj1 Cut))|lia|exact Alive| |exact At|].
  - intros t p st B. exact (cut_block_valid j j pid a t pid p st ltac:(lia) (proj1 Cut) Protect).
  - intro m. rewrite Caller. split; [intros _; exact (collector_apart j pid a Protect)|].
    split; [intro Bad; exact (False_rect _ (Bad eq_refl))|exact I].
Qed.

Theorem actual_worker_csteps : worker_csteps.
Proof.
  intros j who cell birth done rest picked plan Act At Time Early Index Child Alive Grant Cut.
  apply (ticket_writes j who ltac:(lia) (proj1 Cut)).
  - apply NNPP. intro No. assert (Bad : worker_boundary run who j) by (eexists; exact (conj Act (conj eq_refl No))).
    destruct (worker_boundary_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch
      j who cell birth done rest picked Bad At Time Early Index Child Alive Grant Cut) as (batch & [Event _] & _).
    rewrite Act in Event. discriminate Event.
  - intros a Protect. exact (worker_stack j j who a (Z.of_nat cell) birth ltac:(lia) (proj1 Cut) Protect Child Alive).
Qed.

Theorem worker_csteps_writes : worker_csteps -> worker_writes program call run conf records c start finish sid actors tasks ids.
Proof.
  intros Steps j op who cell birth done rest picked plan Act Actor At Time Early Index Child Alive Grant Cut Client Cases.
  destruct Cases as [->|(wake & ->)].
  { exact (Steps j who cell birth done rest picked Act At Time Early Index Child Alive Grant Cut). }
  assert (LocalStep : worker_local (at_state run j) (KernelEvent (LeftSleep who wake))).
  { apply NNPP. intro No. assert (Bad : worker_boundary run who j) by (eexists; exact (conj Act (conj eq_refl No))).
    destruct (worker_boundary_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch
      j who cell birth done rest picked Bad At Time Early Index Child Alive Grant Cut) as (batch & [Event _] & _).
    rewrite Act in Event. discriminate Event. }
  intros a Protect req Pending.
  destruct (proj1 (LocalStep req Pending)) as (dst & f & e & te & k & id & slot & ty & ofs & Cont & Vars & Lookup & Ptr).
  pose proof (proj2 (worker_stack j j who a (Z.of_nat cell) birth ltac:(lia) (proj1 Cut) Protect Child Alive) req Pending) as Saved.
  rewrite Cont in Saved. rewrite Ptr. assert (Below : below_main f) by (intro Eq; subst f; discriminate Vars).
  exact (proj1 Saved Below id slot ty Lookup).
Qed.
End Frames.

Theorem stack_collection points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids,
    let interval := public_interval program (shared_addr c) (config_addr c) tasks run start in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) (shared_addr c) sid (config_addr c) tasks /\
    exists order final last mark release,
       collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
       (interval last /\ replayed program call run conf records c start finish n sid actors tasks ids order last /\
         exists st, root_alone call (collector_errno c) st (host_of (at_state run last))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (root_collection _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & Launch & Origin & Loop).
  exists c,start,finish,n,sid,actors,tasks,ids. split; [exact Launch|]. split; [exact Origin|].
  pose proof (actual_root_csteps _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Launch Origin) as Root.
  pose proof (actual_worker_csteps _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin) as Worker.
  exact (Loop Root (worker_csteps_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin Worker)).
Qed.
