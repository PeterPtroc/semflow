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

From SemFlow Require Import ProductionClientStack ProductionCountWord.

Section Frames.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let cut := cut_state program call run conf records c start sid actors tasks ids.
Let protect j := protected program b cfg tasks (at_state run j).
Let window := root_window program call run conf records c start finish n sid actors tasks ids.

Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Valid : ProductionComposition.valid_invocation call conf records)
  (Launch : launched program call run conf records c start finish n sid actors tasks ids)
  (Origin : launch_origin program call conf records (at_state run start) b sid cfg tasks).

(* Stack and errno separation depend on the block, not on the current
   mutex credit. At launch the mapping is protected for every process. *)
Local Lemma start_protect who : protect start who b.
Proof.
  left. split; [reflexivity|]. intro H.
  apply (holds_iff _ _ _ _ (proj1 (proj2 (proj2 (proj1 Origin))))) in H. discriminate H.
Qed.

Lemma selected_guard stop j op : window stop -> (start <= j < stop)%nat ->
  public_interval program b cfg tasks run start j -> action_at run j = Some (KernelEvent op) ->
  count_guard program b (at_state run j) op.
Proof.
  intros Window Range Prefix Act. pose proof (proj2 Exec j) as Step. rewrite Act in Step.
  assert (Err := cut_errno _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Origin
    j start pid b (proj1 Range) Prefix (start_protect pid)).
  assert (Other : write_site program b (at_state run j) op -> private_timer program b (runtime (at_state run j)) op)
    by exact (write_site_private _ _ _ _ _ _ (proj2 Step) Err).
  destruct (timed_actor op) as [who|] eqn:Actor.
  2: { destruct op; try discriminate Actor; exact I. }
  assert (Self : event_process (KernelEvent op) = Some who) by exact Actor.
  destruct (window_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Window) as (done & rest & Whole).
  pose proof (root_schedule_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Whole (Nat.lt_le_incl _ _ (proj2 Range))) as Schedule.
  destruct (cut_account _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin j done rest
    (proj1 Range) Schedule Prefix) as (picked & Replay).
  assert (Cut : cut j done rest picked) by exact (conj Prefix (conj Schedule Replay)).
  pose proof (selected_running _ _ _ _ _ _ _ Exec Act Self) as Active.
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch (proj1 Prefix)) as WindowFork.
  assert (Block : forall t p st, (start <= t <= j)%nat -> current_process (at_state run t) who = Some p ->
      life p = Running st -> Mem.valid_block (state_mem st) b).
  { intros t p st B. exact (cut_block_valid _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Origin j start who b t who p st
      B Prefix (start_protect who)). }
  destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ j who Exec Launch (proj1 Range) (proj1 Prefix)
    ltac:(intros t p x B; apply WindowFork; lia) Active) as [(-> & Before)|(cell & birth & At & Time & Early & Child & Alive)].
  - pose proof (window_actions _ _ _ _ _ _ _ _ _ _ _ _ _ Launch stop Window j _ Range Act Self) as Legal.
    destruct op as [|p action| |]; try contradiction. injection Actor as ->.
    destruct action; try solve [apply Other; exact I].
    + split; [exact Legal|]. intros proc st Found Live. split; [exact (Block j proc st ltac:(lia) Found Live)|].
      assert (Stack : stack_frame below_main b pid (runtime (at_state run j))).
      { pose proof Launch as [(le & regs & fd & Caller & _ & _ & _ & _ & _ & _ & _ & _ & _ & ep & base & te & Site) _ _ _ _ _ _ _ _ _ _ _ _ _].
        eapply stack_interval with (born:=start); [exact Linked|exact Exec|exact (proj1 Prefix)|lia|exact Before| |exact Site|].
        - intros t p st' B. exact (Block t p st' ltac:(lia)).
        - intro m. rewrite Caller. split; [intros _; exact (collector_apart _ _ _ _ _ _ _ _ _ _ _ _ _ Launch start pid b (start_protect pid))|].
          split; [intro Bad; exact (False_rect _ (Bad eq_refl))|exact I]. }
      exact (proj1 Stack proc st Found Live).
    + apply Other. intros proc st Found Live. destruct (proj2 Legal proc st Found Live) as (fd & arg & args & k & m & ->).
      exact (not_eq_sym (proj2 (proj2 (collector_slots_private _ _ _ _ _ _ _ _ _ _ _ _ _ Launch start pid b (start_protect pid))))).
  - destruct (cut_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Origin j (done ++ rest) picked
      who cell birth Prefix At Time Early (proj1 Child)) as [Index Grant].
    pose proof (worker_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Launch Origin j start who b
      (Z.of_nat cell) birth ltac:(lia) Prefix (start_protect who) Child Alive) as Stack.
    destruct (classic (worker_local (at_state run j) (KernelEvent op))) as [Legal|No].
    2: { assert (Bad : worker_boundary run who j) by (eexists; exact (conj Act (conj Self No))).
         destruct (worker_boundary_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch
           j who cell birth done rest picked Bad At Time Early Index Child Alive Grant Cut) as (batch & [Event _] & _).
         rewrite Act in Event. injection Event as ->. apply Other. exact I. }
    destruct op as [|p action| |p reason]; try solve [apply Other; exact I]; injection Actor as ->.
    + destruct action; try contradiction; try solve [apply Other; exact I]. split; [exact Legal|].
      intros proc st Found Live. exact (conj (Block j proc st ltac:(lia) Found Live) (proj1 Stack proc st Found Live)).
    + apply Other. intros req Pending.
      destruct (proj1 (Legal req Pending)) as (dst & f & e & te & k & id & slot & ty & ofs & Cont & Vars & Lookup & Ptr).
      pose proof (proj2 Stack req Pending) as Saved. rewrite Cont in Saved. rewrite Ptr.
      assert (Below : below_main f) by (intro Eq; subst f; discriminate Vars). exact (proj1 Saved Below id slot ty Lookup).
Qed.
Theorem window_monotone stop j : window stop -> (start <= j < stop)%nat ->
  public_interval program b cfg tasks run start stop -> (log_meter run j <= log_meter run (S j))%nat.
Proof.
  intros Window Range Public.
  assert (Prefix : public_interval program b cfg tasks run start j).
  { split; intros t e T; [apply (proj1 Public)|apply (proj2 Public)]; lia. }
  pose proof (proj2 Exec j) as Step. destruct (action_at run j) as [event|] eqn:Act.
  2: { unfold log_meter. rewrite (proj1 Step). apply Nat.le_refl. }
  destruct (proj1 Public j event Range Act) as (op & -> & _).
  pose proof (attached_interval_backing _ _ _ _ start j _ _ Exec (proj1 Range) (proj1 (proj1 Origin))
    ltac:(intros t e B A; destruct (proj1 Prefix t e B A) as (x & -> & _); now exists x)) as Back.
  exact (count_kernel _ _ _ _ _ _ _ Linked (proj2 Step) Back ltac:(change (792 <= 18328); lia)
    (selected_guard stop j op Window Range Prefix Act)).
Qed.
End Frames.
