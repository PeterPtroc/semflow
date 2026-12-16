From SemFlow Require Import ProductionActionSpan.
From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainForkEntry MainReapTable ProcessCore ProcessSleep ProductionAllocation
  ProductionBalances ProductionBalanceScan ProductionBirth ProductionCollectCounts ProductionCollectDispatch
  ProductionCollectFinish ProductionCollectHistory ProductionCollectLoop ProductionCollectResume ProductionCollectStart
  ProductionParentHistory ProductionParentOwners ProductionExecution ProductionGetLabels ProductionHeldEntry ProductionOwnerInduction ProductionPublicImage
  ProductionPublicOrigin ProductionPublicScan ProductionReapSlots
  ProductionSpawn ProductionWorkerCredits ProductionWorkerRun ProductionWorkerTarget ProductionLifetime ProductionWorkerBase
  ProductionMutexInterval ProductionSemop ProcessMutex SysV ProductionSections ProductionCritical ProductionQueueReplay.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainIpcReturn ProductionComposition
  ProductionDiagnostics ProductionMainRead ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition complete_child call run c actors tasks conf records :=
  scanned_finish call run (collector_errno c) (shared_addr c) (config_addr c) actors tasks conf records.

Definition fork_coverage run start finish last ids := forall j parent child,
  (start <= j < last)%nat -> action_at run j = Some (KernelEvent (ProcessAction parent (Forked child))) ->
  (j < finish)%nat /\ In child ids.

(* Match the incarnation which acquired the lock to the one in the
   parent's table. The kernel itself permits PID reuse after wait. *)
Lemma collected_birth program ext call run b start finish target child forked parent birth :
  execution program ext call run -> client_interval program b run start finish -> spawning run start finish ->
  (start <= forked < finish)%nat -> action_at run forked = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))) ->
  running_at child (at_state run (S forked)) -> (start <= birth < finish)%nat -> (birth < target)%nat ->
  action_at run birth = Some (KernelEvent (ProcessAction parent (Forked child))) ->
  live_through run child (S birth) target -> birth = forked.
Proof.
  intros Exec Client Spawn Time Fork Active Range Before Created Live.
  destruct (Nat.lt_trichotomy birth forked) as [Earlier|[Same|Later]]; [|exact Same|].
  - destruct (Live (S birth) ltac:(lia)) as (p & st & Present & _).
    rewrite (absent_before_fork _ _ _ _ _ _ _ _ _ _ Exec Client Spawn Time Fork (S birth) ltac:(lia)) in Present.
    discriminate Present.
  - destruct Active as (p & st & Present & _).
    rewrite (absent_before_fork _ _ _ _ _ _ _ _ _ _ Exec Client Spawn Range Created (S forked) ltac:(lia)) in Present.
    discriminate Present.
Qed.

(* The prefix scan only needs the launch table. A child may still be
   running when the parent locks to report a different child. *)
Theorem deadline_fork_owner_step points program call run c actors tasks conf records start finish last sid ids order picked :
  let b := shared_addr c in let cfg := config_addr c in let launch := collector_launch call run c actors tasks in
  let plan := fork_plan (root_pid call) ids actors records order picked in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  collector_private c -> (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  pool_origin call conf records (at_state run start) b sid -> Zlength actors <= 32 -> Zlength ids = Zlength actors ->
  launch_history launch start ids finish -> (finish <= last)%nat ->
  spawning run start finish -> fork_coverage run start finish last ids ->
  get_labels run b sid conf records tasks last picked -> public_interval program b cfg tasks run start last ->
  parent_step program call run b cfg sid conf records tasks start last plan ->
  owner_step program run b cfg sid conf records tasks start last plan.
Proof.
  intros b cfg launch plan Linked Exec Healthy Valid Prefix (_ & Cfg & _) Text Origin Count Size History Time
    Spawn Cover Labels Interval Parent first pid ac na nb live i q paid Range Acquire Event Steps Free
    Public Rep Book Past Scan.
  destruct (Pos.eq_dec pid (root_pid call)) as [->|Other].
  { exact (Parent first ac na nb live i q paid Range Acquire Event Steps Free Public Rep Book Past Scan). }
  pose proof (action_running _ _ _ _ _ _ _ Exec (proj1 Event)) as Active.
  destruct (running_source program _ call run b start first pid Exec ltac:(intros j e B; apply (proj1 Interval); lia)
    (proj1 Range) Active) as [Before|(birth & parent & Earlier & Created & Live)].
  { destruct (Before start ltac:(lia)) as (p & st & Found & _).
    destruct Origin as (_ & _ & _ & bytes & jm & ep & s & Alone & _).
    unfold current_process in Found. unfold ProductionRootKernel.root_alone in Alone.
    rewrite Alone, PTree.gso, PTree.gempty in Found by exact Other. discriminate Found. }
  destruct (Cover birth parent pid ltac:(lia) Created) as (Early & Member).
  destruct (In_nth_error _ _ Member) as (cell & At).
  destruct (proj2 (launch_history_index _ _ _ _ History) cell pid At) as (forked & Bound & Launch).
  assert (Index : 0 <= Z.of_nat cell < Zlength actors).
  { rewrite <- Size, Zlength_correct. assert (cell < length ids)%nat by (apply nth_error_Some; congruence). lia. }
  assert (Client : client_interval program b run start finish) by (intros k e B; apply (proj1 Interval); lia).
  assert (Started : running_at pid (at_state run (S forked))).
  { destruct Launch as (_ & _ & _ & te & jm & _ & _ & _ & Control & _). eapply control_running. exact Control. }
  pose proof (collected_birth program _ call run b start finish first pid forked parent birth Exec Client Spawn Bound (proj1 Launch) Started
    ltac:(lia) (proj2 Earlier) Created Live) as Same. subst birth.
  assert (Grant : balance run start plan pid (S forked) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors))).
  { pose proof (participant_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ History) as Unique.
    rewrite (fork_balance _ _ _ _ _ _ _ _ _ _ plan Exec Client Spawn Bound (proj1 Launch)).
    unfold plan. rewrite (fork_grant _ _ _ records order picked _ _ Size Unique At). reflexivity. }
  exact (deadline_worker_target points program call run (collector_errno c) b (Kseq reap_tail (caller c)) (collector_env c)
    (run_addr c) cfg (flag_addr c) actors tasks (Z.of_nat cell) pid forked conf records start last plan first sid ac
    Linked Exec Healthy Valid Prefix eq_refl eq_refl Cfg Text Index Count Launch ltac:(lia) ltac:(lia) Live
    (or_intror Member) Grant Labels Interval Acquire Event Past Scan na nb live i q paid Free Public Rep Book).
Qed.

Theorem collected_owner_step points program call run c actors tasks conf records start finish n last sid ids order
    reported replay picked :
  let b := shared_addr c in let cfg := config_addr c in let launch := collector_launch call run c actors tasks in
  let plan := fork_plan (root_pid call) ids actors records order picked in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  collector_private c -> (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  pool_origin call conf records (at_state run start) b sid -> Zlength actors <= 32 -> Zlength ids = Zlength actors ->
  launch_history launch start ids finish -> (finish <= n <= last)%nat ->
  (forall child, In child ids -> observed_child call run ids actors launch start finish reported replay n last child) ->
  spawning run start finish -> fork_coverage run start finish last ids ->
  get_labels run b sid conf records tasks last picked -> public_interval program b cfg tasks run start last ->
  parent_step program call run b cfg sid conf records tasks start last plan ->
  owner_step program run b cfg sid conf records tasks start last plan.
Proof.
  intros b cfg launch plan L E H V P C T O B S History Time Observed Spawn Cover Labels Interval Parent.
  exact (deadline_fork_owner_step points program call run c actors tasks conf records start finish last sid ids order picked
    L E H V P C T O B S History ltac:(lia) Spawn Cover Labels Interval Parent).
Qed.

(* Consume the very same fork, wait, and report witnesses selected by
   the parent. Its permanent table remains valid for arbitrary wait order. *)
Theorem complete_collection points program call run c actors tasks conf records start finish n last sid ids order
    reported replay picked :
  let b := shared_addr c in let cfg := config_addr c in let launch := collector_launch call run c actors tasks in
  let plan := fork_plan (root_pid call) ids actors records order picked in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  collector_private c -> (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  pool_origin call conf records (at_state run start) b sid -> Zlength actors <= 32 -> Zlength ids = Zlength actors ->
  launch_history launch start ids finish -> (finish <= n <= last)%nat -> Permutation ids order ->
  (forall child, In child ids -> observed_child call run ids actors launch start finish reported replay n last child) ->
  (forall ep st, current_process (at_state run start) (root_pid call) = Some (process None ep (Running st)) ->
    ProductionMainChildren.mapped_inputs program b cfg tasks ep (state_mem st)) -> spawning run start finish ->
  public_interval program b cfg tasks run start last -> owner_path program run b cfg sid conf records tasks start last plan ->
  accounted_interval program run b cfg sid conf records tasks start last (balances run start plan) /\
  forall child, In child ids -> observed_child call run ids actors launch start finish reported
    (complete_child call run c actors tasks conf records) n last child.
Proof.
  intros b cfg launch plan Linked Exec Healthy Valid Prefix (_ & Cfg & _) Text Origin Count Size History Time Perm
    Observed Inputs Spawn Interval Owners.
  pose proof (fork_scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Valid Prefix Origin Size History Perm Inputs
    Interval Owners) as Scan. split; [exact Scan|].
  pose proof (participant_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ History) as Unique.
  intros child Member. destruct (Observed child Member) as (i & forked & j & u & t & s & Index & At & Bound & Launch &
    Events & Times & Report & _).
  exists i,forked,j,u,t,s. refine (conj Index (conj At (conj Bound (conj Launch (conj Events (conj Times (conj Report _))))))).
  destruct Events as (Wait & Step & Reap & _).
  eapply (scanned_worker points program call run (collector_errno c) b (Kseq reap_tail (caller c)) (collector_env c)
    (run_addr c) cfg (flag_addr c) actors tasks i child forked j conf records start last sid plan
    Linked Exec Healthy Valid Prefix eq_refl eq_refl Cfg Text Index Count Launch ltac:(lia) Reap ltac:(lia) Scan Owners).
  - right. exact Member.
  - assert (Client : ProductionMutexInterval.client_interval program b run start finish)
      by (intros k e Range; apply (proj1 Interval); lia).
    rewrite (fork_balance _ _ _ _ _ _ _ _ _ _ plan Exec Client Spawn Bound (proj1 Launch)).
    unfold plan. rewrite (fork_grant _ _ _ records order picked _ _ Size Unique At), Z2Nat.id by lia. reflexivity.
Qed.

(* The parent chooses the order by its actual waitpid returns. Only then
   is this order used to assign its report credits for the prefix scan. *)
Theorem fair_collected_workers points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n le regs fd sid actors tasks ids,
    let b := shared_addr c in let cfg := config_addr c in let launch := collector_launch call run c actors tasks in
    let payload := live_payload c sid conf actors tasks in
    caller c = MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program (config_addr c) tasks (pid_addr c) (counts_addr c) (status_addr c) /\
      ProductionSpawn.root_entry call run start (shared_addr c) (caller c) (collector_env c) le
        (run_addr c) (config_addr c) (flag_addr c) fd tasks) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    collector_private c /\ run_addr c <> b /\ counts_addr c <> b /\ flag_addr c <> b /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) /\
    launch_origin program call conf records (at_state run start) b sid (config_addr c) tasks /\
    4 <= Zlength actors <= 32 /\ Zlength ids = Zlength actors /\ tracks_forks ids (map Some ids) /\
    launch_history launch start ids finish /\ (finish <= n)%nat /\ launch_projection run (root_pid call) start finish n ids /\
    collect_boundary call run c (map Some ids) (collector_data c sid conf actors tasks (initial_counts conf)) n /\
    forall reported closed (inv : loop_guard), inv (map Some ids) n -> call_guard call run c ids reported closed inv ->
      report_call_contract call run c ids payload reported inv -> close_call_contract call run c ids actors payload closed inv ->
      exists order final last mark release,
        collection call run c launch start finish payload
          (fun table i child forked j t v => call_history call run actors reported closed table i child forked j t v /\
            collected_worker program call run c start conf records actors tasks i child forked j) (map Some ids) n order final last /\
        Permutation ids order /\ tracks_forks ids final /\ outstanding final = [] /\
        (forall bit, observed_close call run ids actors reported closed n last bit) /\
        (n <= last <= mark)%nat /\ (mark < release)%nat /\
        action_at run mark = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
        action_at run release = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
        children_returned call run c sid conf actors tasks (S release) /\
        (exists picked, get_labels run b sid conf records tasks last picked) /\
        forall picked, let plan := fork_plan (root_pid call) ids actors records order picked in
          (forall ep st, current_process (at_state run start) (root_pid call) = Some (process None ep (Running st)) ->
            ProductionMainChildren.mapped_inputs program b cfg tasks ep (state_mem st)) -> spawning run start finish ->
          public_interval program b cfg tasks run start last ->
          (owner_step program run b cfg sid conf records tasks start last plan \/
            (fork_coverage run start finish last ids /\ get_labels run b sid conf records tasks last picked /\
              (parent_step program call run b cfg sid conf records tasks start last plan \/
                parent_calls program call run c sid conf records tasks actors reported closed))) ->
          owner_path program run b cfg sid conf records tasks start last plan /\
          accounted_interval program run b cfg sid conf records tasks start last (balances run start plan) /\
          forall child, In child ids -> observed_child call run ids actors launch start finish reported
            (complete_child call run c actors tasks conf records) n last child.
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_collect_history _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & le & regs & fd & sid & actors & tasks & ids & Caller & Fd & Result & Prefix & Private &
        Run & Prod & Flag & Text & Unique & Origin & _ & Bounds & Size & Tracks & History & Later & Quiet & Head & Loop).
  exists c,start,finish,n,le,regs,fd,sid,actors,tasks,ids. cbn zeta.
  refine (conj Caller (conj Fd (conj Result (conj Prefix (conj Private (conj Run (conj Prod (conj Flag
    (conj Text (conj Unique (conj Origin (conj Bounds (conj Size (conj Tracks (conj History (conj Later (conj Quiet (conj Head _)))))))))))))))))).
  apply proj1 in Origin.
  intros reported closed inv Seed Guard Report Close.
  destruct (Loop reported closed inv Seed Guard Report Close) as (order & final & last & mark & release & Trace & Perm & Tracked &
    Empty & Observed & Closed & Times & Mark & FlagStep & FreeStep & Return).
  exists order,final,last,mark,release.
  refine (conj Trace (conj Perm (conj Tracked (conj Empty (conj Closed (conj Times (conj Mark
    (conj FlagStep (conj FreeStep (conj Return _)))))))))).
  split; [exact (finite_get_labels _ _ _ _ _ _ _ _ Valid Unique)|].
  intros picked Inputs Spawn Interval Cases. set (plan := fork_plan (root_pid call) ids actors records order picked).
  assert (Step : owner_step program run (shared_addr c) (config_addr c) sid conf records tasks start last plan).
  { destruct Cases as [Step|(Cover & Labels & Cases)]; [exact Step|].
    assert (Parent : parent_step program call run (shared_addr c) (config_addr c) sid conf records tasks start last plan).
    { destruct Cases as [Parent|Calls]; [exact Parent|].
      exact (proj1 (collection_owners program call run c sid conf records tasks ids actors _ start finish _
        reported closed _ n order final last picked Size History Later (deadline_launch_quiet _ _ _ _ _ _ Quiet) Tracks Calls Trace Interval)). }
    exact (collected_owner_step points program call run c actors tasks conf records start finish n last sid ids order
      reported _ picked Linked Exec Healthy Valid Prefix Private Text Origin (proj2 Bounds) Size History ltac:(lia)
      Observed Spawn Cover Labels Interval Parent). }
  assert (Owners : owner_path program run (shared_addr c) (config_addr c) sid conf records tasks start last plan).
  { apply owner_induction; [|exact Step]. intros t Bound Past.
    exact (fork_scan _ _ _ _ _ _ t _ _ _ _ _ _ _ _ _ _ _ _ _ _ picked Exec Valid Prefix Origin Size History Perm Inputs
      (public_slice _ _ _ _ _ _ _ start t Interval ltac:(lia) ltac:(lia)) Past). }
  split; [exact Owners|]. exact (complete_collection points program call run c actors tasks conf records start finish n last sid ids
    order reported _ picked Linked Exec Healthy Valid Prefix Private Text Origin (proj2 Bounds) Size History ltac:(lia) Perm Observed
    Inputs Spawn Interval Owners).
Qed.
