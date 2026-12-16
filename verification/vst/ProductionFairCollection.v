From SemFlow Require Import ProductionRootActions.
From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainReapTable ProcessCore ProcessSleep ProductionActionSpan ProductionAllocation
  ProductionBalances ProductionBalanceScan ProductionBirth ProductionCollectFinish ProductionCollectHistory
  ProductionCollectLoop ProductionCollectResume ProductionCollectStart ProductionCollectedWorkers ProductionExecution
  ProductionFairClose ProductionFairReport ProductionGetLabels ProductionParentAdmission ProductionParentHistory
  ProductionParentPrefix ProductionPublicImage ProductionPublicOrigin ProductionPublicScan ProductionReapSlots ProductionSpawn.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainIpcReturn ProductionComposition
  ProductionDiagnostics ProductionMainRead ProgramLink.
From SemFlow Require Import ProductionParentOwners ProductionSemop SysV.
From SemFlow Require Import ProductionFamily ProductionRootKernel ProductionLifetime.
From SemFlow Require ProductionCallRegion ProductionParentRegion ProductionLaunchLedger ProductionWorkerRegion.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Section Collection.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let launch := collector_launch call run c actors tasks.
Let payload := live_payload c sid conf actors tasks.
Let reported := reported_chain program call run c sid conf records tasks actors.
Let closed := closed_chain program call run c sid conf records tasks.

Record launched : Prop := {
  main_frame : exists le regs fd,
    caller c = MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program (config_addr c) tasks (pid_addr c) (counts_addr c) (status_addr c) /\
      ProductionSpawn.root_entry call run start (shared_addr c) (caller c) (collector_env c) le
        (run_addr c) (config_addr c) (flag_addr c) fd tasks);
  parsed : ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks);
  private_frame : collector_private c;
  private_blocks : run_addr c <> b /\ counts_addr c <> b /\ flag_addr c <> b;
  private_text : forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b;
  unique_text : NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks));
  initial_pool : pool_origin call conf records (at_state run start) b sid;
  actor_bounds : 4 <= Zlength actors <= 32;
  table_size : Zlength ids = Zlength actors;
  initial_table : tracks_forks ids (map Some ids);
  all_forks : launch_history launch start ids finish;
  after_forks : (finish <= n)%nat;
  root_launch : launch_projection run pid start finish n ids;
  root_wait : collect_boundary call run c (map Some ids) (collector_data c sid conf actors tasks (initial_counts conf)) n
}.

Definition fork_window stop := forall j who child, (start <= j < stop)%nat ->
  action_at run j = Some (KernelEvent (ProcessAction who (Forked child))) -> who = pid /\ (j < n)%nat.

(* A live process at any cut is the original root or a particular
   incarnation of a worker. No future client interval is required. *)
Lemma running_launch points j who :
  execution program (linux points) call run -> launched -> (start <= j)%nat ->
  ProductionMutexInterval.client_interval program b run start j -> fork_window j ->
  ProductionWorkerBase.running_at who (at_state run j) ->
  (who = pid /\ live_through run who start j) \/
  exists cell birth, nth_error ids cell = Some who /\ (start <= birth < finish)%nat /\ (birth < j)%nat /\
    launch (Z.of_nat cell) who birth /\ live_through run who (S birth) j.
Proof.
  intros Exec [_ _ _ _ _ _ Origin _ _ _ History Later Trace _] Range Client Window Active.
  destruct (running_source program _ call run b start j who Exec Client Range Active)
    as [Before|(birth & parent & Earlier & Created & Live)].
  - left. split; [|exact Before]. destruct (Pos.eq_dec who pid) as [Same|Other]; [exact Same|].
    destruct (Before start ltac:(lia)) as (p & st & Found & _).
    destruct Origin as (_ & _ & _ & bytes & jm & ep & s & Alone & _).
    unfold current_process in Found. unfold root_alone in Alone.
    rewrite Alone, PTree.gso, PTree.gempty in Found by exact Other. discriminate Found.
  - destruct (Window birth parent who Earlier Created) as [-> Bound].
    destruct (Trace birth _ ltac:(lia) Created eq_refl) as [[Bad _]|(p & Early & Member & Eq & _)]; [discriminate Bad|].
    injection Eq as <-. destruct (In_nth_error _ _ Member) as (cell & At).
    destruct (proj2 (launch_history_index _ _ _ _ History) cell who At) as (forked & Time & Launch).
    assert (birth = forked) as Same.
    { eapply ProductionLaunchLedger.launch_unique; [exact Exec|exact Origin|exact Trace|lia|lia|exact Created|exact (proj1 Launch)]. }
    subst forked. right. exists cell,birth. exact (conj At (conj Time (conj (proj2 Earlier) (conj Launch Live)))).
Qed.

(* The candidate fork at the right endpoint is itself outside the
   assumed prefix. This also covers cuts inside the creation loop. *)
Theorem actual_fork_window points stop :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  launched -> ProductionMutexInterval.client_interval program b run start stop -> fork_window (S stop).
Proof.
  intros Linked Exec Healthy Launch Client j.
  induction j as [j IH] using lt_wf_ind. intros who child Range Fork.
  pose proof (action_running _ _ _ _ _ _ _ Exec Fork) as Active.
  assert (Window : fork_window j) by (intros i p q B; apply (IH i (proj2 B)); lia).
  destruct (running_launch points j who Exec Launch (proj1 Range) ltac:(intros t e B; apply Client; lia) Window Active)
    as [(-> & Before)|(cell & birth & At & Time & Early & Child & Live)].
  - split; [reflexivity|]. destruct (Nat.lt_ge_cases j n) as [Early|Late]; [exact Early|exfalso].
    destruct Launch as [(le & regs & fd & Caller & Fd & Code & Layout & _) _ _ _ _ _ _ Count Size _ History Later _ Head].
    destruct Head as (_ & te & jm & old & _ & _ & _ & At).
    unfold collector_at in At. rewrite (proj2 (spawn_fills_pid_table ids)), Caller in At.
    destruct ids; [rewrite Zlength_nil in Size; lia|].
    assert (start <= finish)%nat by (clear -History; induction History; lia).
    eapply ProductionCallRegion.region_excludes_fork; [exact Linked|exact Exec| |exact Late| |exact At| |exact Fork].
    + intros t e B. apply Client. lia.
    + intros t B. apply Before. lia.
    + intro m. now apply ProductionParentRegion.parent_region.
  - exfalso. eapply ProductionWorkerRegion.launched_worker_no_fork;
      [exact Linked|exact Exec|exact Healthy|exact Child| |exact Early|exact Live|exact Fork].
    intros t e B. apply Client. lia.
Qed.

Theorem deadline_launch_coverage ext stop : execution program ext call run -> launched -> (n <= stop)%nat ->
  public_interval program b cfg tasks run start stop -> fork_window stop ->
  spawning run start finish /\ fork_coverage run start finish stop ids /\ family pid (host_of (at_state run stop)).
Proof.
  intros Exec [_ _ _ _ _ _ Origin _ _ _ History Later Trace _] Time [Client _] Window.
  assert (Range : (start <= finish)%nat) by (clear -History; induction History; lia).
  assert (Root : root_forks run pid start stop) by (intros j who child R Act; exact (proj1 (Window j who child R Act))).
  split.
  - eapply deadline_family_spawn; [exact Exec|exact Origin| | |exact Later|exact Trace].
    + intros j e R. apply Client. lia.
    + intros j who child R. apply Root. lia.
  - split.
    + intros j who child R Act. destruct (Window j who child R Act) as [-> Bound].
      destruct (Trace j _ ltac:(lia) Act eq_refl) as [[Bad _]|(p & Early & Member & Eq & _)]; [discriminate Bad|].
      injection Eq as ->. now split.
    + exact (deadline_family _ _ _ _ _ _ _ _ _ _ Exec Origin Client Root stop ltac:(lia)).
Qed.

(* The parent does not issue a successful semop until the launch loop
   has finished. The first such lock is therefore already late enough
   to use the whole launch table, regardless of the order of waits. *)
Theorem deadline_prefix_workers points :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> launched ->
  (forall first, (n <= first)%nat -> batch_event run first pid sid lock_batch Committed ->
    public_interval program b cfg tasks run start (S first) -> fork_window (S first)) ->
  prefix_workers program call run c sid conf records tasks ids actors start.
Proof.
  intros Linked Exec Healthy Valid Launched Cover first done rest picked plan Chain Perm Lock Interval Labels Parent.
  pose proof Launched as [_ Prefix Private _ Text _ Origin Count Size _ History Later Quiet _].
  pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ Chain) as Range.
  assert (After : (n <= first)%nat).
  { destruct (Nat.le_gt_cases n first); [assumption|]. exfalso. exact (deadline_launch_quiet _ _ _ _ _ _ Quiet first lock_batch ltac:(lia) (proj1 Lock)). }
  destruct (deadline_launch_coverage _ (S first) Exec Launched ltac:(lia) Interval (Cover first After Lock Interval))
    as (Spawn & Covered & _).
  exact (deadline_fork_owner_step points program call run c actors tasks conf records start finish (S first) sid ids (done ++ rest)
    picked Linked Exec Healthy Valid Prefix Private Text Origin (proj2 Count) Size History ltac:(lia) Spawn
    Covered Labels Interval Parent).
Qed.

Record collected order final last mark release : Prop := {
  parent_run : collection call run c launch start finish payload
    (fun table i child forked j t v => call_history call run actors reported closed table i child forked j t v /\
      collected_worker program call run c start conf records actors tasks i child forked j) (map Some ids) n order final last;
  actual_order : Permutation ids order;
  final_table : tracks_forks ids final /\ outstanding final = [];
  both_closes : forall bit, observed_close call run ids actors reported closed n last bit;
  final_times : (n <= last <= mark)%nat /\ (mark < release)%nat;
  flag_store : action_at run mark = Some (KernelEvent (ProcessAction pid CStep));
  frame_release : action_at run release = Some (KernelEvent (ProcessAction pid CStep));
  successful_return : children_returned call run c sid conf actors tasks (S release)
}.

Definition replayed order last := exists picked,
  let plan := fork_plan pid ids actors records order picked in
  get_labels run b sid conf records tasks last picked /\ balance run start plan pid last = [] /\
  owner_path program run b cfg sid conf records tasks start last plan /\
  accounted_interval program run b cfg sid conf records tasks start last (balances run start plan) /\
  forall child, In child ids -> observed_child call run ids actors launch start finish reported
    (complete_child call run c actors tasks conf records) n last child.

Lemma deadline_collected_root order final last mark release : collected order final last mark release ->
  family pid (host_of (at_state run last)) -> exists st, root_alone call (collector_errno c) st (host_of (at_state run last)).
Proof.
  intros [Trace _ [_ Empty] _ _ _ _ _] All.
  assert (Boundary : collect_boundary call run c final (payload final) last).
  { clear -Trace. induction Trace; assumption. }
  destruct Boundary as (Ledger & te & jm & old & _ & _ & _ & bytes & current & archived & Found & _).
  rewrite Empty in Ledger. eexists. eapply deadline_family_empty; [exact All|exact Ledger|exact Found].
Qed.

Definition collection_contract :=
  prefix_workers program call run c sid conf records tasks ids actors start ->
  parent_clients program call run c sid conf records tasks ids actors start ->
  exists order final last mark release, collected order final last mark release /\
    (spawning run start finish -> fork_coverage run start finish last ids ->
      public_interval program b cfg tasks run start last -> replayed order last).
End Collection.

Theorem fair_collection points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids,
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) (shared_addr c) sid (config_addr c) tasks /\
    collection_contract program call run conf records c start finish n sid actors tasks ids.
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_collected_workers _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & le & regs & fd & sid & actors & tasks & ids & Caller & Fd & Result & Prefix & Private &
        Run & Prod & Flag & Text & Unique & (Origin & Inputs) & Bounds & Size & Tracks & History & Later & Quiet & Head & Loop).
  exists c,start,finish,n,sid,actors,tasks,ids. split.
  { constructor; [exists le,regs,fd; auto|exact Prefix|exact Private|auto|exact Text|exact Unique|exact Origin|
      exact Bounds|exact Size|exact Tracks|exact History|exact Later|exact Quiet|exact Head]. }
  split; [exact (conj Origin Inputs)|].
  pose proof (root_gap_launch _ _ (status_addr c) _ _ _ _ Quiet) as InitialActions.
  apply deadline_launch_quiet in Quiet.
  intros Workers Clients.
  destruct (admit_parent program call run c sid conf records tasks ids actors start finish points Linked Exec Valid Prefix
    Origin Size History Inputs Unique Workers Clients) as (Report & Close).
  assert (Time : (start <= finish)%nat) by (clear -History; induction History; lia).
  pose proof (prefix_start program call run c sid conf records tasks ids actors start n ltac:(lia) InitialActions) as Seed.
  pose proof (prefix_guard program call run c sid conf records tasks ids actors start Size
    (proj1 (launch_history_index _ _ _ _ History))) as Guard.
  destruct (Loop _ _ _ Seed Guard
    (fair_report_contract _ _ _ _ _ _ _ _ _ _ points _ Linked Exec Allowed Healthy Valid Private Size (proj2 Bounds) Report)
    (fair_close_contract _ _ _ _ _ _ _ _ _ _ points _ Linked Exec Allowed Healthy Valid Private Close))
    as (order & final & last & mark & release & Trace & Perm & Tracked & Empty & Closed & Times & Mark & FlagStep & FreeStep &
        Return & (picked & Labels) & Replay).
  exists order,final,last,mark,release. split.
  { constructor; [exact Trace|exact Perm|auto|exact Closed|auto|exact FlagStep|exact FreeStep|exact Return]. }
  intros Spawn Cover Interval. exists picked. split; [exact Labels|].
  pose proof (fair_parent_calls program call run c sid conf records tasks actors) as Calls.
  destruct (collection_owners program call run c sid conf records tasks ids actors _ start finish _ _ _ _ n order final last picked
    Size History Later Quiet Tracks Calls Trace Interval) as (Parent & Paid).
  split; [exact Paid|]. apply (Replay picked Inputs Spawn Interval). right. exact (conj Cover (conj Labels (or_introl Parent))).
Qed.

(* Entry to the normal loop. Coverage is derived on each public prefix,
   without quantifying over an eventual successful wait for a worker. *)
Theorem deadline_collection points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids,
    let interval := public_interval program (shared_addr c) (config_addr c) tasks run start in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) (shared_addr c) sid (config_addr c) tasks /\
    (parent_clients program call run c sid conf records tasks ids actors start ->
     exists order final last mark release,
       collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
       (interval last -> replayed program call run conf records c start finish n sid actors tasks ids order last /\
         exists st, root_alone call (collector_errno c) st (host_of (at_state run last)))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_collection _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & Launch & Origin & Loop).
  exists c,start,finish,n,sid,actors,tasks,ids. split; [exact Launch|]. split; [exact Origin|]. intro Clients.
  pose proof (actual_fork_window program call run conf records c start finish n sid actors tasks ids points) as Window.
  assert (Fork : forall stop, (n <= stop)%nat -> public_interval program (shared_addr c) (config_addr c) tasks run start stop ->
    fork_window call run start n stop).
  { intros stop Time Interval j who child Range. apply (Window stop Linked Exec Healthy Launch (proj1 Interval)). lia. }
  assert (Workers : prefix_workers program call run c sid conf records tasks ids actors start).
  { eapply deadline_prefix_workers; [exact Linked|exact Exec|exact Healthy|exact Valid|exact Launch|].
    intros first Time Lock Interval. apply Fork; [lia|exact Interval]. }
  destruct (Loop Workers Clients) as (order & final & last & mark & release & Done & Replay).
  exists order,final,last,mark,release. split; [exact Done|]. intro Interval.
  pose proof Done as [_ _ _ _ [[Time _] _] _ _ _].
  destruct (deadline_launch_coverage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Launch Time Interval
    (Fork last Time Interval)) as (Spawn & Cover & All).
  split; [exact (Replay Spawn Cover Interval)|]. eapply deadline_collected_root; eassumption.
Qed.
