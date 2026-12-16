From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps.
From SemFlow Require Import MainReapTable ProcessCore ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionClientPrefix ProductionCollectLoop ProductionCollectStart ProductionCommitSpan ProductionExecution
  ProductionFairClose ProductionFairCollection ProductionFairEvent ProductionGetLabels ProductionLifetime
  ProductionMutexInterval ProductionOwnerInduction ProductionParentAdmission ProductionParentFrame ProductionParentHistory
  ProductionParentOwners ProductionParentPrefix ProductionPermitInterval ProductionPrivateSteps ProductionPublicImage ProductionPublicScan
  ProductionReapSlots ProductionRootKernel ProductionSemop ProductionSpawn ProductionWorkerBase SysV.
From SemFlow Require ConfigActors ConfigTask Input ProcessWritev ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Local Lemma table_for s actor : processes (timed_process_host (runtime_for s actor)) = processes (host_of s).
Proof. unfold runtime_for. destruct uses_shared_view; reflexivity. Qed.

Lemma step_running program ext s event after who : production_step program ext s event after ->
  event_process event = Some who -> running_at who s.
Proof.
  intro Move.
  destruct Move as [s op next Step | s output next output' result Open Step |
    s s' pid code pr ef args ret cc operands k m Found Running Idle Clock External |
    s pid pr state Queued Child Found Parent Running]; cbn [event_process]; intro Actor.
  - change (timed_actor op = Some who) in Actor. unfold running_at, current_process.
    rewrite <- (table_for s (timed_actor op)). generalize dependent (runtime_for s (timed_actor op)).
    intros rt Step. destruct Step; cbn [timed_actor] in Actor; [discriminate Actor| | |]; injection Actor as ->.
    + destruct H0 as (prog & Link & Schedule). inversion Schedule; subst. eexists _,_. split; eassumption.
    + eexists _,_. split; eassumption.
    + eexists _,_. split; eassumption.
  - injection Actor as <-. unfold running_at, current_process.
    rewrite <- (table_for s (Some (ProcessWritev.file_owner output))).
    inversion Step; subst.
    eexists _,_. split; eassumption.
  - injection Actor as <-. eexists _,_. exact (conj Found Running).
  - injection Actor as <-. eexists _,_. exact (conj Found Running).
Qed.

Lemma selected_running program ext call run j event who : execution program ext call run ->
  action_at run j = Some event -> event_process event = Some who -> running_at who (at_state run j).
Proof.
  intros Exec Act. pose proof (proj2 Exec j) as Step. rewrite Act in Step. destruct Step as [_ Move].
  exact (step_running _ _ _ _ _ _ Move).
Qed.

Section Windows.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let interval := public_interval program b cfg tasks run start.
Let prior := parent_prefix program call run c sid conf records tasks ids actors start.
Let site := parent_site call run c sid conf tasks actors.
Let schedule := root_schedule program call run conf records c start sid actors tasks ids.
Let launched_here := launched program call run conf records c start finish n sid actors tasks ids.

(* The upper bound comes from a real parent call or the completed
   collection. A quiet suffix alone could extend into IPC removal. *)
Inductive root_window : nat -> Prop :=
| awaiting slots t u : prior slots t -> tracks_forks ids slots -> site slots t ->
    (t <= u)%nat -> private_span run pid t u -> root_window u
| holding slots t first u : prior slots t -> tracks_forks ids slots -> site slots t ->
    (t < first)%nat -> private_span run pid t first -> batch_event run first pid sid lock_batch Committed ->
    (first < u)%nat -> permit_interval run (Some pid) (S first) u ->
    parent_actions run pid (S first) u -> root_window u
| returning order final last mark release :
    collected program call run conf records c start finish n sid actors tasks ids order final last mark release -> root_window last.

Lemma window_schedule stop : launched_here -> root_window stop -> exists done rest, schedule stop done rest.
Proof.
  intros Launch Window. destruct Window as [slots t u Prior Tracks Site Time Span|
    slots t first u Prior Tracks Site Time Span Lock Bound Held Acts|order final last mark release Done].
  - destruct Prior as (done & Perm & Chain & _). exists done,(outstanding slots). split; [exact Perm|].
    exists u. split; [|left; lia]. rewrite <- (app_nil_r (map (worker_key ids actors) done)).
    eapply ProductionParentOwners.parent_join; [exact Chain|]. apply parent_gap; [lia|now apply quiet_private].
  - destruct Prior as (done & Perm & Chain & _). exists done,(outstanding slots). split; [exact Perm|].
    exists first. split; [|right; now split]. rewrite <- (app_nil_r (map (worker_key ids actors) done)).
    eapply ProductionParentOwners.parent_join; [exact Chain|]. apply parent_gap; [lia|now apply quiet_private].
  - destruct Launch as [_ _ _ _ _ _ _ _ Size Tracks History Later Trace _]. destruct Done as [Run Perm _ _ _ _ _ _].
    exists order,nil. split; [now rewrite app_nil_r|]. exists last. split; [|left; lia].
    pose proof (fair_parent_calls program call run c sid conf records tasks actors) as Calls.
    pose proof (proj1 (launch_history_index _ _ _ _ History)) as Distinct.
    assert (Time : (start <= finish)%nat) by (clear -History; induction History; lia).
    eapply ProductionParentOwners.parent_join with (left := []) (right := map (worker_key ids actors) order) (t := n).
    + apply parent_gap; [lia|exact (deadline_launch_quiet _ _ _ _ _ _ Trace)].
    + exact (collection_chain program call run c sid conf records tasks ids actors _ start finish _ _ _ _ _ _ _ _ _
        Size Distinct Calls Run Tracks).
Qed.

Let step_ok j := public_interval program b cfg tasks run j (S j).
Definition cut_state j done rest picked :=
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  interval j /\ schedule j done rest /\ get_labels run b sid conf records tasks j picked /\
  owner_path program run b cfg sid conf records tasks start j plan /\
  accounted_interval program run b cfg sid conf records tasks start j (balances run start plan).

Definition root_step := forall stop j event done rest picked, root_window stop -> (start <= j < stop)%nat ->
  action_at run j = Some event -> event_process event = Some pid -> live_through run pid start j ->
  cut_state j done rest picked -> step_ok j.

Definition worker_step := forall j event who cell birth done rest picked,
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  action_at run j = Some event -> event_process event = Some who -> nth_error ids cell = Some who ->
  (start <= birth < finish)%nat -> (birth < j)%nat -> 0 <= Z.of_nat cell < Zlength actors ->
  collector_launch call run c actors tasks (Z.of_nat cell) who birth -> live_through run who (S birth) j ->
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)) ->
  cut_state j done rest picked -> step_ok j.

Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Valid : Input.valid_input (input_image call) conf records)
  (Launch : launched_here) (Origin : launch_origin program call conf records (at_state run start) b sid cfg tasks)
  (Root : root_step) (Worker : worker_step).

Lemma client_next stop j : root_window stop -> (start <= j < stop)%nat -> interval j -> step_ok j.
Proof.
  intros Window Range Prefix. destruct (action_at run j) as [event|] eqn:Act.
  2: { split; intros t op B A; replace t with j in A by lia; congruence. }
  destruct (event_process event) as [who|] eqn:Actor.
  2: { destruct event as [op| | |]; try discriminate Actor. destruct op; try discriminate Actor.
       split; intros t op B A; replace t with j in A by lia; rewrite Act in A.
       - injection A as <-. exists Tick. repeat split.
       - injection A as <-. intros; exact I. }
  destruct (window_schedule _ Launch Window) as (done & rest & Whole).
  pose proof (root_schedule_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Whole (Nat.lt_le_incl _ _ (proj2 Range))) as Schedule.
  destruct (cut_account _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin j done rest
    (proj1 Range) Schedule Prefix) as (picked & Replay).
  assert (Cut : cut_state j done rest picked) by exact (conj Prefix (conj Schedule Replay)).
  pose proof (selected_running _ _ _ _ _ _ _ Exec Act Actor) as Active.
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch (proj1 Prefix)) as WindowFork.
  destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ j who Exec Launch (proj1 Range) (proj1 Prefix)
    ltac:(intros t p x B; apply WindowFork; lia) Active) as [(-> & Before)|(cell & birth & At & Time & Early & Child & Alive)].
  - exact (Root _ _ _ _ _ _ Window Range Act Actor Before Cut).
  - destruct (cut_grant _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Origin j (done ++ rest) picked
      who cell birth Prefix At Time Early (proj1 Child)) as [Index Grant].
    exact (Worker _ _ _ _ _ _ _ _ Act Actor At Time Early Index Child Alive Grant Cut).
Qed.

Theorem window_public stop : root_window stop -> interval stop.
Proof.
  intro Window. assert (Build : forall j, (j <= stop)%nat -> interval j).
  { induction j as [|j IH]; intros B; [split; intros t op Range; lia|].
    specialize (IH ltac:(lia)). split; intros t op Range A.
    - destruct (Nat.eq_dec t j) as [->|Other]; [apply (proj1 (client_next stop j Window ltac:(lia) IH) j op)|
        apply (proj1 IH t op)]; [lia|exact A|lia|exact A].
    - destruct (Nat.eq_dec t j) as [->|Other]; [apply (proj2 (client_next stop j Window ltac:(lia) IH) j op)|
        apply (proj2 IH t op)]; [lia|exact A|lia|exact A]. }
  apply Build. lia.
Qed.

Theorem window_clients : parent_clients program call run c sid conf records tasks ids actors start.
Proof.
  intros slots t Prior Tracks Site. pose proof Prior as (done & Perm & Chain & _).
  pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ Chain) as Time.
  split.
  - apply (proj1 (window_public t (awaiting slots t t Prior Tracks Site (Nat.le_refl _) ltac:(intros j e B; lia)))).
  - split.
    + intros u Later Span j e B. apply (proj1 (window_public u (awaiting slots t u Prior Tracks Site Later Span))). lia.
    + intros first Later Span Lock. split.
      * apply window_public. eapply holding; [exact Prior|exact Tracks|exact Site|exact Later|exact Span|exact Lock|lia| |].
        -- intros j who op B. lia.
        -- intros j e B. lia.
      * intros u Bound Held Acts j e B. apply (proj1 (window_public u (holding slots t first u Prior Tracks Site Later Span Lock Bound Held Acts))). lia.
Qed.
End Windows.

Theorem client_collection points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids,
    let interval := public_interval program (shared_addr c) (config_addr c) tasks run start in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) (shared_addr c) sid (config_addr c) tasks /\
    (root_step program call run conf records c start finish n sid actors tasks ids ->
     worker_step program call run conf records c start finish sid actors tasks ids ->
     exists order final last mark release,
       collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
       (interval last /\ replayed program call run conf records c start finish n sid actors tasks ids order last /\
         exists st, root_alone call (collector_errno c) st (host_of (at_state run last)))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (deadline_collection _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & Launch & Origin & Loop).
  exists c,start,finish,n,sid,actors,tasks,ids. split; [exact Launch|]. split; [exact Origin|]. intros Root Worker.
  pose proof (window_clients _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin Root Worker) as Clients.
  destruct (Loop Clients) as (order & final & last & mark & release & Done & Replay).
  exists order,final,last,mark,release. split; [exact Done|].
  pose proof (window_public _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin Root Worker last
    (returning _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done)) as Interval.
  exact (conj Interval (Replay Interval)).
Qed.
