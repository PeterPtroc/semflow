From Coq Require Import Lia List ZArith Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl MainClight MainForkEntry MainForkSchedule ProcessCore ProcessSleep
  ProductionControl ProductionExecution ProductionFirstFork ProductionMainChildren ProductionRootKernel.
From SemFlow Require ConfigActors ConfigDelayRefinement ConfigLibc ConfigOwned ConfigReadPrefix ConfigReadState
  ConfigTask Input MainChildEntry MainForkReturn MainIpcReturn ProcessFork ProductionComposition
  ProductionDiagnostics ProductionMainRead ProgramLink SharedProjection WorkerActorResources WorkerEntry
  WorkerSpawnResources WritevMemory.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition bounded_delay d := 0 <= Input.startup_ms d <= 3000 /\ 0 <= Input.work_ms d <= 3000.

Lemma parsed_delays_in_range tokens conf records actors tasks i :
  ConfigReadPrefix.prefix_matches tokens (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  0 <= i < Zlength actors -> bounded_delay (ConfigActors.actor_delay (Znth i actors)).
Proof.
  intros (Tokens & _ & Delays & _) Index.
  unfold ConfigDelayRefinement.current_delays in Delays.
  rewrite ((proj1 (Forall_forall _ _) Delays) _ (Znth_In _ _ Index)).
  set (a := ConfigActors.actor_key (Znth i actors)).
  unfold Input.effective_delay. inversion Tokens; subst.
  match goal with Data : Input.data_records _ _ _ |- _ =>
    assert (Start : bounded_delay (Input.delay 0 0)) by (split; cbn; lia);
    revert Start; generalize (Input.delay 0 0); clear - Data a;
    induction Data as [|name start work key u v rest rs Name Exists Start Work Data IHData
                       |id typ p value number lane prod v rest rs Id Pos TypeName Prod Value Data IHData]
  end.
  - intros d Good. exact Good.
  - intros d Good. cbn [fold_left]. apply IHData. destruct (Input.actor_key_eqb a key); [|exact Good].
    unfold Input.bounded in *. split; cbn; lia.
  - intros d Good. now apply IHData.
Qed.

Lemma fork_child_control call w child ep k ve te m b bytes s :
  let root := process None ep (Running (fork_callstate k ve te m)) in
  attached_root call (successful_fork w (root_pid call) root child k ve te m) s ->
  child <> root_pid call -> mapping w = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) m = Some m ->
  at_control child (Some (root_pid call)) ep b m (Returnstate (Vint Int.zero) (fork_cont k ve te)) s.
Proof.
  intros root [Host Launch Idle Attached Closed] Other Map Import.
  exists bytes, bytes, m. split.
  - unfold current_process. rewrite Host. unfold successful_fork. cbn [update_life replace_processes processes].
    rewrite PTree.gso by exact Other.
    exact (proj1 (fork_child_inherits_snapshot w (root_pid call) child root (fork_cont k ve te) m)).
  - rewrite Idle, PTree.gempty. split; [reflexivity|]. split; [|now split].
    unfold visible_mapping, uses_shared_view. rewrite Attached, Host. exact Map.
Qed.

Theorem fork_to_worker_body program k ve te rb cfg i :
  ProgramLink.linked = Some program -> PTree.get _worker_run ve = None ->
  PTree.get _run te = Some (Vptr rb Ptrofs.zero) -> PTree.get _config te = Some (Vptr cfg Ptrofs.zero) ->
  PTree.get _i te = Some (counter i) ->
  control_path (globalenv program) (Returnstate (Vint Int.zero) (fork_cont k ve te))
    (WorkerSpawnResources.worker_body_at k ve te rb cfg i).
Proof.
  intros Linked Local Run Config Index. apply clos_rt_rt1n.
  eapply Relation_Operators.rt_trans; apply clos_rt1n_rt.
  - exact (MainForkReturn.child_dispatch_control _ k _ _ _ _ _ Linked Local Run Config Index).
  - next_control ltac:(apply WorkerSpawnResources.worker_body_entry). apply Relation_Operators.rt1n_refl.
Qed.

Definition worker_inputs rb cfg actors tasks i jm :=
  let worker := WorkerActorResources.selected_worker rb cfg actors i in
  WorkerEntry.worker_ok worker /\
  (WorkerEntry.start_cell worker * WorkerEntry.role_cell worker * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) /\
  Forall (fun e => ConfigLibc.dry_cstring (m_dry jm) (ConfigOwned.id_pointer (ConfigTask.entry_location e))
    (ConfigTask.key e)) tasks.

Definition worker_ready pid parent ep b (c : control) rb cfg actors tasks i s :=
  exists archived bytes jm,
    current_process s pid = Some (process parent ep (Running (c archived))) /\
    PTree.get pid (pending_sleeps (runtime s)) = None /\
    visible_mapping s (Some pid) = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) archived = Some (m_dry jm) /\
    worker_inputs rb cfg actors tasks i jm.

Theorem worker_control_refresh pid parent ep b c rb cfg actors tasks i jm s :
  cfg <> b -> (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> bounded_delay (ConfigActors.actor_delay (Znth i actors)) ->
  (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) ->
  at_control pid parent ep b (m_dry jm) c s -> worker_ready pid parent ep b c rb cfg actors tasks i s.
Proof.
  intros Different Private Index Count (Start & Work) Owned (old & bytes & archived & At & Idle & Map & Size & Import).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (WorkerActorResources.selected_worker_owns_entry_fields jm rb cfg actors i _ Index Count Start Owned)
    as (rest & OK & Table & Cells).
  set (region := Some (shared_view b bytes)) in *.
  assert (Fields : forall shared, region = Some shared -> cfg <> shared_block shared).
  { intros shared Eq. unfold region in Eq. injection Eq as <-. exact Different. }
  assert (Texts : Forall (fun e => ProcessFork.private_id region (ConfigTask.entry_location e)) tasks).
  { apply Forall_forall. intros e InTasks. apply Private. now apply in_map. }
  destruct (WorkerSpawnResources.refresh_worker_inputs region jm fresh rb cfg actors tasks i (rest * TT)%logic
    Fields Texts OK ltac:(eapply WritevMemory.use_derives; [|exact Cells]; cancel) Direct)
    as (ready & Dry & Inputs & Strings).
  exists archived, bytes, ready. rewrite Dry. refine (conj At (conj Idle (conj Map (conj Refresh _)))).
  unfold worker_inputs. rewrite Dry. exact (conj OK (conj Inputs Strings)).
Qed.

Theorem fair_worker_enters_body points program call run n pid ep b k ve te rb cfg actors tasks i jm :
  let parent := Some (root_pid call) in
  let body := WorkerSpawnResources.worker_body_at k ve te rb cfg i in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  PTree.get _worker_run ve = None -> PTree.get _run te = Some (Vptr rb Ptrofs.zero) ->
  PTree.get _config te = Some (Vptr cfg Ptrofs.zero) -> PTree.get _i te = Some (counter i) ->
  cfg <> b -> (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> bounded_delay (ConfigActors.actor_delay (Znth i actors)) ->
  (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) ->
  at_control pid parent ep b (m_dry jm) (Returnstate (Vint Int.zero) (fork_cont k ve te)) (at_state run n) ->
  live_at_return call run pid parent ep n \/
  exists j, (n <= j)%nat /\ at_control pid parent ep b (m_dry jm) body (at_state run j) /\
    worker_ready pid parent ep b body rb cfg actors tasks i (at_state run j).
Proof.
  intros parent body Linked Exec Fair Healthy Local Run Config Index Cfg Private Range Count Delay Owned At.
  pose proof (fork_to_worker_body program k ve te rb cfg i Linked Local Run Config Index) as Path.
  destruct (fair_control_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Path At)
    as [Done|(j & Later & Reached)]; [now left|].
  right. exists j. split; [exact Later|]. split; [exact Reached|].
  exact (worker_control_refresh _ _ _ _ _ rb _ _ _ _ _ _ Cfg Private Range Count Delay Owned Reached).
Qed.

(* The observed PID, parsed records and refreshed call arguments are tied
   to one execution. The return alternative still carries the live child. *)
Theorem fair_valid_input_first_worker points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists j child ep b k ve te rb cfg actors tasks jm,
    let parent := Some (root_pid call) in
    let body := WorkerSpawnResources.worker_body_at k ve te rb cfg 0 in
    action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))) /\
    child <> root_pid call /\ Z.pos child <= Int.max_signed /\
    ConfigReadPrefix.prefix_matches (Input.lex nil (input_image call))
      (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    at_control child parent ep b (m_dry jm) (Returnstate (Vint Int.zero) (fork_cont k ve te)) (at_state run (S j)) /\
    (live_at_return call run child parent ep (S j) \/
     exists t, (j < t)%nat /\ at_control child parent ep b (m_dry jm) body (at_state run t) /\
       worker_ready child parent ep b body rb cfg actors tasks 0 (at_state run t)).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_first_fork _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (mapped & created & configured & j & child & ep & le & regs & fd & rb & cfg & reaped & b & sid & [block bytes] &
        w & jm & actors & tasks & children & producers & status & eb & eo & _ & _ & _ & _ & _ & _ & Event & _ & _ & Other & Fits & _ &
        After & Map & Block & _ & _ & Import & _ & Cfg & _ & _ & Private & _ & Bounds & Prefix & _ & _ & _ & _ & _ & _ & _ &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Owned).
  cbn [shared_block] in Block. subst block.
  set (k := Kseq reap_tail (MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b
    (Input.capacity conf) sid)) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (te := first_test rb cfg reaped conf (Zlength actors)) in *.
  pose proof (fork_child_control call w child ep k ve te _ _ _ _ After Other Map Import) as At.
  exists j, child, ep, b, k, ve, te, rb, cfg, actors, tasks, jm. cbn zeta.
  refine (conj Event (conj Other (conj Fits (conj Prefix (conj At _))))).
  eapply (fair_worker_enters_body points program call run (S j) child ep b k ve te rb cfg actors tasks 0 jm);
    [exact Linked|exact Exec|exact (proj1 Allowed)|exact Healthy|reflexivity|reflexivity|reflexivity|reflexivity|
     exact Cfg|exact Private|lia|lia|eapply parsed_delays_in_range; [exact Prefix|lia]| |exact At].
  eapply WritevMemory.use_derives; [|exact Owned].
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  rewrite <- Room. unfold first_fork_frame, children_resources, workload_resources.
  cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.
