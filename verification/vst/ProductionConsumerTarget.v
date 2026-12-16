From Coq Require Import Classical_Prop Lia List ZArith.
From SemFlow Require Import ClightControl.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionBalanceScan ProductionBalances ProductionCommitSpan
  ProductionConsumerHistory ProductionConsumerSearch ProductionControl ProductionExecution ProductionGetLabels
  ProductionHeldEntry ProductionLifetime ProductionOwnerInduction ProductionParent ProductionPrivateSteps
  ProductionPublicImage ProductionPublicScan ProductionPublicStack ProductionReap ProductionRoleEntry ProductionRoleHead
  ProductionSemop ProductionSpawn ProductionTraceBudget ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry
  ProductionWorkerRole ProductionWorkerStartup SysV.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainClight MainForkReturn ProductionComposition
  ProductionDiagnostics ProgramLink WorkerActorResources WorkerClight.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation worker := MainForkReturn.worker_cont.
Local Notation delay := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.

(* The launch and startup part is common to both roles. *)
Theorem deadline_dispatch points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    target :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (forked < target)%nat ->
  private_deadline run child target ->
  exists te dispatch base, (forked < dispatch <= target)%nat /\ no_commit run child (S forked) dispatch /\
    worker_snapshot ep b rb cfg actors tasks base /\
    at_control child (Some (root_pid call)) ep b (m_dry base)
      (at_role_call (worker k ve te) rb cfg cell (delay a) child (role a)) (at_state run dispatch).
Proof.
  intros a Linked Exec Healthy Prefix Symbol Cfg Text Index Size
    (_ & _ & _ & te & jm & (Run & Config & _ & Counter) & Snapshot & _ & Start & _) Time End.
  pose proof (proj1 (parsed_delays_in_range _ _ _ _ _ _ Prefix Index)) as Delay.
  pose proof (fork_to_worker_body program k ve te rb cfg cell Linked Symbol Run Config Counter) as Path.
  destruct (deadline_private_guarded_path _ _ _ _ (S forked) target _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy
    Time End (fun _ _ _ => I) (ClightControl.control_path_guard _ _ _ _ Path) Start) as (body & B & Early & At).
  pose proof (worker_snapshot_fields _ _ _ _ _ _ _ cell Snapshot Index Size Delay) as Fields.
  destruct (deadline_private_guarded_path _ _ _ _ body target _ _ _ _ _ _ _ _ Linked Exec Healthy (proj2 B) End
    (worker_fields_refresh _ _ _ _ _ Cfg Fields) (worker_startup_path program k ve te rb cfg cell a Linked ltac:(lia)) At)
    as (request & Order & Before & Call).
  set (cont := worker k ve te).
  destruct (deadline_snapshot_delay _ _ _ _ request target _ _ _ _ _ _ _ _ _ (startup_cont cont rb cfg cell (delay a)) (delay a)
    Linked Exec Healthy (proj2 Order) End Delay Snapshot Call) as (done & after & D & Quiet & _ & Saved & Return).
  pose proof (worker_snapshot_fields _ _ _ _ _ _ _ cell Saved Index Size Delay) as Loads.
  destruct (deadline_worker_dispatch _ _ _ _ done target _ _ _ _ _ cont rb cfg cell a
    Linked Exec Healthy (proj2 D) End Cfg Loads Return) as (j & t & Later & Bound & _ & Late & Role).
  exists te,t,after. split; [lia|]. split; [|exact (conj Saved Role)].
  exact (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ (span_join _ _ _ _ _ Early Before))
    (quiet_join _ _ _ _ _ Quiet (quiet_private _ _ _ _ Late))).
Qed.

Theorem target_dispatch points program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records
    target sid ac :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (forked < target < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  batch_event run target child sid ac Committed ->
  exists te dispatch base, (forked < dispatch <= target)%nat /\ no_commit run child (S forked) dispatch /\
    worker_snapshot ep b rb cfg actors tasks base /\
    at_control child (Some (root_pid call)) ep b (m_dry base)
      (at_role_call (worker k ve te) rb cfg cell (delay a) child (role a)) (at_state run dispatch).
Proof.
  intros a Linked Exec Healthy Prefix Symbol Cfg Text Index Size Launch Time _ Event.
  exact (deadline_dispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Prefix Symbol Cfg Text
    Index Size Launch (proj1 Time) (or_intror (commit_boundary _ _ _ _ (proj1 Event)))).
Qed.

Theorem frontier_consumer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid prior :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> role a = false ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (target <= horizon)%nat ->
  live_through run child (S forked) target -> In child (participants plan) ->
  balance run start plan child (S forked) = [FirstGet (ConfigActors.actor_key a)] ->
  get_labels run b sid conf records tasks horizon (taken_at plan) -> public_interval program b cfg tasks run start horizon ->
  commit_frontier program run b cfg sid conf records tasks start horizon plan target child prior ->
  worker_boundary run child target ->
  owner_path program run b cfg sid conf records tasks start prior plan ->
  accounted_interval program run b cfg sid conf records tasks start prior (balances run start plan) ->
  False.
Proof.
  intros a Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Consumer Launch Time Limit Alive
    Member Ready Labels Interval Query Event Past Scan.
  assert (End : private_deadline run child target) by (right; exact Event).
  destruct (deadline_dispatch points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records target
    Linked Exec Healthy Prefix Symbol Cfg Text Index Size Launch (proj2 Time) End)
    as (te & dispatch & base & D & Early & Saved & At).
  fold a in At. rewrite Consumer in At. set (cont := worker k ve te) in *.
  destruct Saved as (Live & eb & eo & sem & header & producers & status & children & cells &
    Ptr & Err & Align & Table & Config & Private & Owned).
  pose proof (spawn_frame_outside children cells cfg (Zlength actors) b _ Table Config Private) as Outside.
  destruct (deadline_consumer_allocation _ _ _ _ dispatch target _ _ _ _ _ cont rb cfg cell (delay a) _
    Linked Exec Healthy ltac:(lia) End Live Outside Owned At)
    as (j & x & J & B & Slot & Fresh & Allocate & Action & stack & Entry & Frame & Preserve).
  assert (Snapshot : role_snapshot ep b rb cfg actors tasks (Some x) stack).
  { split; [exact (Preserve Live)|]. exists eb,eo,sem,header,producers,status,children,cells.
    exact (conj Ptr (conj Err (conj Align (conj Table (conj Config (conj Private Frame)))))). }
  destruct (proj1 (proj1 (proj2 (proj2 Scan)))) as (bytes & common & State).
  pose proof (public_slot_private points program call run start j b cfg tasks bytes common child x Linked Exec ltac:(lia)
    State (public_slice _ _ _ _ _ _ _ start j Interval ltac:(lia) ltac:(lia)) Fresh) as Hidden.
  pose proof (role_field_loads _ _ _ _ _ _ _ _ cell Snapshot Index Size) as Fields.
  destruct (deadline_private_guarded_path _ _ _ _ (S j) target _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (role_fields_refresh _ _ _ _ _ Cfg Fields) (consumer_request_path _ cont rb cfg cell a child x Linked) Entry)
    as (t & T & Span & Log).
  pose proof (quiet_join _ _ _ _ _ Early (quiet_join _ _ _ _ _ Allocate (quiet_private _ _ _ _ Span))) as Quiet.
  refine (frontier_consumer_request_owner points program call run conf records tasks b sid child (Some (root_pid call)) ep cont rb cfg
    cell actors x start horizon plan (S forked) target t stack prior Linked Exec Healthy Valid ltac:(lia) ltac:(lia)
    Slot Hidden Index Size (proj2 (parsed_delays_in_range _ _ _ _ _ _ Prefix Index)) Member Labels Interval
    Query Event Past Scan _ Snapshot Log (eq_trans (balance_quiet run start plan child (S forked) t ltac:(lia) Quiet) Ready)).
  intros finish dry F Returned.
  destruct (deadline_private_guarded_path _ _ _ _ finish target _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy ltac:(lia) End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (consumer_done_path _ cont rb cfg cell (delay a) child I)) Returned) as (u & U & Tail & Done).
  exact (boundary_before_worker_return points program call run child (Some (root_pid call)) ep b (S forked) target
    k ve te u dry Linked Exec Healthy Alive ltac:(lia) Free Event Done).
Qed.

Theorem deadline_consumer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid ac :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> role a = false ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (target < horizon)%nat ->
  live_through run child (S forked) target -> In child (participants plan) ->
  balance run start plan child (S forked) = [FirstGet (ConfigActors.actor_key a)] ->
  get_labels run b sid conf records tasks horizon (taken_at plan) -> public_interval program b cfg tasks run start horizon ->
  acquire_batch ac -> batch_event run target child sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  target_owner program run b cfg sid conf records tasks start horizon plan target child.
Proof.
  intros a Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Consumer Launch Time Limit Alive
    Member Ready Labels Interval Acquire Event Past Scan. apply NNPP. intro Missing.
  pose proof (owner_frontier program run b cfg sid conf records tasks start horizon plan target child ac
    ltac:(lia) Acquire Event Missing) as Query.
  exact (frontier_consumer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid (S target)
    Linked Exec Healthy Valid
    Prefix Symbol Free Cfg Text Index Size Consumer Launch Time ltac:(lia) Alive Member Ready Labels Interval
    Query (commit_boundary _ _ _ _ (proj1 Event)) Past Scan).
Qed.

Theorem consumer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records
    start horizon plan target sid ac :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> role a = false ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (forked < stop <= horizon)%nat -> action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  live_through run child (S forked) target -> In child (participants plan) ->
  balance run start plan child (S forked) = [FirstGet (ConfigActors.actor_key a)] ->
  get_labels run b sid conf records tasks horizon (taken_at plan) -> public_interval program b cfg tasks run start horizon ->
  acquire_batch ac -> batch_event run target child sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  target_owner program run b cfg sid conf records tasks start horizon plan target child.
Proof.
  intros a Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Consumer Launch Time Bound Reap Alive
    Member Ready Labels Interval Acquire Event Past Scan.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  assert (Limit : (target < stop)%nat) by (destruct (Nat.lt_ge_cases target stop); [assumption|exfalso; apply End, Alive; lia]).
  exact (deadline_consumer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid ac Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Consumer Launch Time
    ltac:(lia) Alive Member Ready Labels Interval Acquire Event Past Scan).
Qed.
