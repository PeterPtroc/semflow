From Coq Require Import Classical_Prop Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionAllocation ProductionBalanceScan ProductionBalances
  ProductionConsumerSearch ProductionConsumerTarget ProductionControl ProductionExecution ProductionGetLabels ProductionHeldProducer
  ProductionLifetime ProductionOwnerInduction ProductionProducerHistory ProductionProducerLoop ProductionProducerPlan
  ProductionProducerRequest ProductionProducerScan ProductionProducerSearch ProductionPublicImage ProductionPublicScan
  ProductionReap ProductionRoleHead ProductionSemop ProductionSpawn ProductionTaskLoads ProductionTraceBudget
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerRole ProductionWorkerStartup SysV.
From SemFlow Require Import ProductionRoleEntry ProductionPrivateSteps ProductionPrivateProgress ProductionCommitSpan.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainClight MainForkReturn ProductionComposition
  ProductionDiagnostics ProgramLink WorkerActorResources WorkerClight.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation worker := MainForkReturn.worker_cont.
Local Notation delay := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.

(* Returning before the designated commit contradicts the lifetime of
   this worker. The scan covers an empty plan by the same return case. *)
Theorem frontier_producer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid prior :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> role a = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (target <= horizon)%nat ->
  live_through run child (S forked) target -> In child (participants plan) ->
  producer_balance run start plan child (S forked) (plan_for records a) ->
  public_interval program b cfg tasks run start horizon -> commit_frontier program run b cfg sid conf records tasks start horizon plan target child prior ->
  worker_boundary run child target ->
  accounted_interval program run b cfg sid conf records tasks start prior (balances run start plan) ->
  False.
Proof.
  intros a Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Producer Launch Time Limit Alive
    Member Ready Interval Query Event Scan.
  assert (End : private_deadline run child target) by (right; exact Event).
  destruct (deadline_dispatch points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records target
    Linked Exec Healthy Prefix Symbol Cfg Text Index Size Launch (proj2 Time) End)
    as (te & dispatch & after & Times & Early & Saved & At).
  fold a in At. rewrite Producer in At.
  destruct (deadline_role_entry _ _ _ _ dispatch target _ _ _ _ _ (worker k ve te) rb cfg cell (delay a) true _ _
    Linked Exec Healthy (proj2 Times) End Saved At) as (j & [x|] & stack & J & Bound & Enter & Kind & _ & Snapshot & Entry).
  { destruct Kind as (Bad & _). discriminate Bad. }
  destruct (progress_path _ _ _ _ _ _ (S j) _ _ _ _ _ (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) Bound
    (producer_head_path _ (worker k ve te) rb cfg cell (delay a) child Linked ltac:(lia)) Entry) as (n & N & Cut & Late & Head).
  pose proof (quiet_join _ _ _ _ _ Early (quiet_join _ _ _ _ _ Enter (quiet_private _ _ _ _ Late))) as Quiet.
  set (cont := worker k ve te) in *. set (parent := Some (root_pid call)) in *.
  pose proof (balance_stable run start plan child forked (proj1 Time)) as Stable.
  pose proof (frontier_searching_dispatch points program call run forked child parent ep b
    (role_cont cont rb cfg cell (delay a) child true) rb cfg cell actors tasks conf records start horizon plan target sid prior
    Linked Exec Healthy Valid Cfg Index Size Prefix (proj1 Time) Limit Member Interval Query Event Scan) as Segment.
  assert (Initial : producer_balance run start plan child (S forked) (plan_for records a)) by exact Ready.
  destruct (deadline_producer_loop _ _ _ _ forked target child parent ep b cont rb cfg cell (delay a) _ _ _ _ _ _ _
    Linked Exec Healthy End Cfg I Index Size Prefix Stable Segment n stack _ 0 false ltac:(lia)
    ltac:(pose proof (Zlength_nonneg (assignments conf records)); lia)
    ltac:(rewrite (initial_plan _ _ _ _ _ _ Prefix Index Producer); exact (Stable (S forked) n _ ltac:(lia) Quiet Initial))
    Snapshot (scan_initial_regs _ _ _ _) Head) as (finish & returned & history & F & _ & Returned & _ & _).
  exact (boundary_before_worker_return points program call run child parent ep b (S forked) target k ve te finish
    (m_dry returned) Linked Exec Healthy Alive ltac:(lia) Free Event Returned).
Qed.

Theorem deadline_producer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid ac :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> role a = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (target < horizon)%nat ->
  live_through run child (S forked) target -> In child (participants plan) ->
  producer_balance run start plan child (S forked) (plan_for records a) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target child sid ac Committed ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  target_owner program run b cfg sid conf records tasks start horizon plan target child.
Proof.
  intros a Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Producer Launch Time Limit Alive
    Member Ready Interval Acquire Event Scan. apply NNPP. intro Missing.
  pose proof (owner_frontier program run b cfg sid conf records tasks start horizon plan target child ac
    ltac:(lia) Acquire Event Missing) as Query.
  exact (frontier_producer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid (S target)
    Linked Exec Healthy Valid
    Prefix Symbol Free Cfg Text Index Size Producer Launch Time ltac:(lia) Alive Member Ready Interval
    Query (commit_boundary _ _ _ _ (proj1 Event)) Scan).
Qed.

Theorem producer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records
    start horizon plan target sid ac :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> role a = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (forked < stop <= horizon)%nat -> action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  live_through run child (S forked) target -> In child (participants plan) ->
  producer_balance run start plan child (S forked) (plan_for records a) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target child sid ac Committed ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  target_owner program run b cfg sid conf records tasks start horizon plan target child.
Proof.
  intros a Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Producer Launch Time Bound Reap Alive
    Member Ready Interval Acquire Event Scan.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  assert (Limit : (target < stop)%nat) by (destruct (Nat.lt_ge_cases target stop); [assumption|exfalso; apply End, Alive; lia]).
  exact (deadline_producer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid ac Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Producer Launch Time
    ltac:(lia) Alive Member Ready Interval Acquire Event Scan).
Qed.

Theorem frontier_worker_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid prior :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (target <= horizon)%nat ->
  live_through run child (S forked) target -> In child (participants plan) ->
  balance run start plan child (S forked) = worker_grant records (ConfigActors.actor_key (Znth cell actors)) ->
  get_labels run b sid conf records tasks horizon (taken_at plan) -> public_interval program b cfg tasks run start horizon ->
  commit_frontier program run b cfg sid conf records tasks start horizon plan target child prior ->
  worker_boundary run child target ->
  owner_path program run b cfg sid conf records tasks start prior plan ->
  accounted_interval program run b cfg sid conf records tasks start prior (balances run start plan) ->
  False.
Proof.
  intros Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Launch Time Limit Alive Member Ready
    Labels Interval Query Event Past Scan. unfold worker_grant in Ready.
  destruct (role (Znth cell actors)) eqn:Role.
  - refine (frontier_producer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
      start horizon plan target sid prior Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Role Launch Time Limit
      Alive Member _ Interval Query Event Scan).
    unfold WorkerActorResources.actor_is_producer in Role.
    destruct (Input.role (ConfigActors.actor_key (Znth cell actors))); [exact Ready|discriminate Role].
  - refine (frontier_consumer_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
      start horizon plan target sid prior Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Role Launch Time Limit
      Alive Member _ Labels Interval Query Event Past Scan).
    unfold WorkerActorResources.actor_is_producer in Role.
    destruct (Input.role (ConfigActors.actor_key (Znth cell actors))); [discriminate Role|exact Ready].
Qed.

Theorem deadline_worker_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid ac :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (target < horizon)%nat ->
  live_through run child (S forked) target -> In child (participants plan) ->
  balance run start plan child (S forked) = worker_grant records (ConfigActors.actor_key (Znth cell actors)) ->
  get_labels run b sid conf records tasks horizon (taken_at plan) -> public_interval program b cfg tasks run start horizon ->
  acquire_batch ac -> batch_event run target child sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  target_owner program run b cfg sid conf records tasks start horizon plan target child.
Proof.
  intros Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Launch Time Limit Alive Member Ready
    Labels Interval Acquire Event Past Scan. apply NNPP. intro Missing.
  pose proof (owner_frontier program run b cfg sid conf records tasks start horizon plan target child ac
    ltac:(lia) Acquire Event Missing) as Query.
  exact (frontier_worker_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid (S target)
    Linked Exec Healthy Valid
    Prefix Symbol Free Cfg Text Index Size Launch Time ltac:(lia) Alive Member Ready Labels Interval
    Query (commit_boundary _ _ _ _ (proj1 Event)) Past Scan).
Qed.

Theorem worker_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records
    start horizon plan target sid ac :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (start <= forked < target)%nat ->
  (forked < stop <= horizon)%nat -> action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  live_through run child (S forked) target -> In child (participants plan) ->
  balance run start plan child (S forked) = worker_grant records (ConfigActors.actor_key (Znth cell actors)) ->
  get_labels run b sid conf records tasks horizon (taken_at plan) -> public_interval program b cfg tasks run start horizon ->
  acquire_batch ac -> batch_event run target child sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  target_owner program run b cfg sid conf records tasks start horizon plan target child.
Proof.
  intros Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Launch Time Bound Reap Alive Member Ready
    Labels Interval Acquire Event Past Scan.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  assert (Limit : (target < stop)%nat) by (destruct (Nat.lt_ge_cases target stop); [assumption|exfalso; apply End, Alive; lia]).
  exact (deadline_worker_target points program call run ep b k ve rb cfg reaped actors tasks cell child forked conf records
    start horizon plan target sid ac Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Launch Time
    ltac:(lia) Alive Member Ready Labels Interval Acquire Event Past Scan).
Qed.
