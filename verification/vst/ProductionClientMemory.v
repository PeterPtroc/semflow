From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps.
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

Definition protected program b cfg tasks s who a :=
  (a = b /\ ~ holds (host_of s) who) \/ (In a (public_reads program cfg tasks) /\ a <> b).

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

Definition worker_writes := forall j op who cell birth done rest picked,
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  action_at run j = Some (KernelEvent op) -> timed_actor op = Some who -> nth_error ids cell = Some who ->
  (start <= birth < finish)%nat -> (birth < j)%nat -> 0 <= Z.of_nat cell < Zlength actors ->
  collector_launch call run c actors tasks (Z.of_nat cell) who birth -> live_through run who (S birth) j ->
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)) ->
  cut j done rest picked -> timer_client (host_of (at_state run j)) op -> (op = ProcessAction who CStep \/ exists wake, op = LeftSleep who wake) -> writes j who op.

Definition root_writes := root_control program call run conf records c start finish n sid actors tasks ids /\ forall stop j op done rest picked, window stop -> (start <= j < stop)%nat ->
  action_at run j = Some (KernelEvent op) -> timed_actor op = Some pid -> live_through run pid start j ->
  cut j done rest picked -> timer_client (host_of (at_state run j)) op -> (op = ProcessAction pid CStep \/ (exists child status, op = ProcessAction pid (Reaped child status)) \/
   exists wake, op = LeftSleep pid wake) -> writes j pid op.

Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Valid : Input.valid_input (input_image call) conf records)
  (Launch : launched program call run conf records c start finish n sid actors tasks ids)
  (Origin : launch_origin program call conf records (at_state run start) b sid cfg tasks).

Lemma collector_slots_private j who a : protect j who a ->
  a <> pid_addr c /\ a <> counts_addr c /\ a <> status_addr c.
Proof.
  destruct Launch as [(le & regs & fd & _ & _ & _ & _ & Slots & _) _ (Table & _ & _ & Status & _) (_ & Counts & _) _ _ _ _ _ _ _ _ _ _].
  intros [[-> _]|[Read _]]; [unfold b; intuition congruence|]. apply Slots. now apply public_member.
Qed.

Theorem cut_errno j locus who a : (start <= j)%nat -> public_interval program b cfg tasks run start j ->
  protect locus who a -> forall other p, current_process (at_state run j) other = Some p -> away a (errno_cell p).
Proof.
  intros Time [Client _] Protect.
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client) as Window.
  assert (Root : root_forks run pid start j) by
    (intros i p q B A; exact (proj1 (Window i p q ltac:(lia) A))).
  destruct Origin as ((_ & _ & _ & bytes & jm & ep & st & Only & _) & Inputs).
  assert (Found : current_process (at_state run start) pid = Some (process None ep (Running st))).
  { unfold current_process, pid. unfold root_alone in Only. now rewrite Only, PTree.gss. }
  destruct (Inputs _ _ Found) as (before & (Apart & _) & _ & Err).
  assert (Base : away a ep).
  { destruct ep as [| | | | |eb eo]; try exact I. cbn [away].
    destruct Protect as [[-> _]|[Read _]]; [exact (Err _ _ eq_refl)|].
    destruct (Apart _ _ eq_refl) as (Cfg & Dash & Text).
    apply public_member in Read as [->|[D|(e & Member & ->)]]; [congruence|congruence|].
    exact (not_eq_sym (Text e Member)). }
  exact (deadline_inherited _ _ _ _ _ _ _ _ _ (fun _ _ ptr => away a ptr)
    Exec Only Client Root Base (fun _ _ _ H => H) j ltac:(lia)).
Qed.

Lemma cut_writes j who op : (start <= j)%nat -> public_interval program b cfg tasks run start j ->
  action_at run j = Some (KernelEvent op) -> writes j who op -> step_frame program b cfg tasks run j who op.
Proof.
  intros Time Interval Act Sites. pose proof (proj2 Exec j) as Step. rewrite Act in Step.
  assert (Safe : forall a, protect j who a -> private_timer program a (runtime (at_state run j)) op).
  { intros a A. exact (write_site_private _ _ _ _ _ _ (proj2 Step) (cut_errno j j who a Time Interval A) (Sites a A)). }
  split; [intros Free; exact (Safe b (or_introl (conj eq_refl Free)))|].
  intros a Read Other. exact (Safe a (or_intror (conj Read Other))).
Qed.

Theorem worker_writes_frame : worker_writes -> worker_frame program call run conf records c start finish sid actors tasks ids.
Proof.
  intros Sites j op who cell birth done rest picked plan Act Actor At Time Early Index Child Alive Grant Cut Client.
  apply cut_writes; [lia|exact (proj1 Cut)|exact Act|].
  specialize (Sites j op who cell birth done rest picked Act Actor At Time Early Index Child Alive Grant Cut Client).
  destruct op as [|p action|p|p wake]; cbn [timed_actor] in Actor; [discriminate Actor| | |]; injection Actor as ->.
  - destruct action; try solve [intros a A; exact I].
    + apply Sites. now left.
    + exfalso. assert (Bad : worker_boundary run who j) by (eexists; exact (conj Act (conj eq_refl (fun H => H)))).
      destruct (worker_boundary_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch
        j who cell birth done rest picked Bad At Time Early Index Child Alive Grant Cut) as (batch & [Event _] & _).
      rewrite Act in Event. discriminate Event.
  - intros a A. exact I.
  - apply Sites. right. now exists wake.
Qed.

Theorem root_writes_frame : root_writes -> root_frame program call run conf records c start finish n sid actors tasks ids.
Proof.
  intros [Control Sites]. split; [exact Control|]. intros stop j op done rest picked Window Range Act Actor Live Cut Client.
  apply cut_writes; [lia|exact (proj1 Cut)|exact Act|].
  specialize (Sites stop j op done rest picked Window Range Act Actor Live Cut Client).
  destruct op as [|p action|p|p wake]; cbn [timed_actor] in Actor; [discriminate Actor| | |]; injection Actor as ->.
  - destruct action; try solve [intros a A; exact I].
    + apply Sites. now left.
    + apply Sites. right. left. do 2 eexists. reflexivity.
  - intros a A. exact I.
  - apply Sites. right. right. now exists wake.
Qed.
End Frames.

Theorem memory_collection points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids,
    let interval := public_interval program (shared_addr c) (config_addr c) tasks run start in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) (shared_addr c) sid (config_addr c) tasks /\
    (root_writes program call run conf records c start finish n sid actors tasks ids ->
     worker_writes program call run conf records c start finish sid actors tasks ids ->
     exists order final last mark release,
       collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
       (interval last /\ replayed program call run conf records c start finish n sid actors tasks ids order last /\
         exists st, root_alone call (collector_errno c) st (host_of (at_state run last)))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (framed_collection _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & Launch & Origin & Loop).
  exists c,start,finish,n,sid,actors,tasks,ids. split; [exact Launch|]. split; [exact Origin|]. intros Root Worker.
  apply Loop.
  - exact (root_writes_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Origin Root).
  - exact (worker_writes_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin Worker).
Qed.
