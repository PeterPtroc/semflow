From SemFlow Require Import ProductionActionSpan ProductionRootSpan.
From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps res_predicates.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainForkSchedule ProcessCore ProcessSleep ProductionConcurrentFork
  ProductionControl ProductionExecution ProductionFirstFork ProductionLedger ProductionMainChildren ProductionParent
  ProductionRootKernel ProductionStartupFrame ProductionWorkerEntry.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainChildCounts MainChildEntry MainClose
  MainForkReturn MainIpcReturn MainSpawnLoop Observation ProcessFork ProductionComposition ProductionDiagnostics ProductionMainRead
  ProgramLink Protocol SharedInit SharedImportJuicy WorkerSpawnResources WritevMemory.
From SemFlow Require ConfigInit MainReapFinish MainSharedInit ProcessMutex ProductionConfigStorage ProductionTimedFrame ScalarImage.

Import ListNotations.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainIpcReturn.linked_run_children.
Local Notation pid_table := MainSpawnLoop.spawned_pid_table.
#[local] Existing Instance ConfigActors.actor_cell_default.

Local Lemma array_private {cs : compspecs} region sh t path lo hi v cfg :
  (forall shared, region = Some shared -> cfg <> shared_block shared) ->
  WorkerSpawnResources.private_assertion region (@array_at cs sh t path lo hi v (Vptr cfg Ptrofs.zero)).
Proof.
  intros Private r Owned. pose proof (@array_at_local_facts cs sh t path lo hi v (Vptr cfg Ptrofs.zero)) as Info.
  rewrite SeparationLogic.derives_eq in Info. destruct (Info r Owned) as (_ & _ & Length & _).
  rewrite array_at_data_at in Owned by (pose proof (Zlength_nonneg v); lia).
  destruct Owned as [_ Data]. unfold at_offset in Data. cbn [offset_val] in Data.
  eapply WorkerSpawnResources.data_at_private; eassumption.
Qed.

Lemma errno_bytes_private eb eo b : eb <> b -> private_to b (errno_bytes eb eo).
Proof.
  intros Other bytes r Owned [block pos] Inside. cbn [SharedImportJuicy.outside_mapping] in Inside.
  destruct (adr_range_dec (b,0) (Zlength bytes) (block,pos)) as [Here|Away]; [|contradiction].
  apply adr_range_eq_block in Here. subst block. specialize (Owned (b,pos)). unfold jam in Owned. simpl in Owned.
  rewrite if_false in Owned; [exact Owned|]. intro Same. now apply adr_range_eq_block in Same.
Qed.

Definition parent_payload rb cfg b sid conf actors tasks producers counts :=
  (ConfigActors.actor_array actors (Vptr cfg Ptrofs.zero) *
    (ConfigTask.task_texts tasks * (ConfigTask.task_table tasks (Vptr cfg Ptrofs.zero) *
      (MainClose.run_args Tsh (Vptr rb Ptrofs.zero) (Vptr b Ptrofs.zero) sid * (spawn_args cfg conf *
        MainChildCounts.producers_at producers counts)))))%logic.

Definition initial_counts conf := [MainClose.vint (Input.pa_count conf); MainClose.vint (Input.pb_count conf)].
Definition spawn_private rb cfg b sid conf actors tasks producers status eb eo :=
  (errno_bytes eb eo * (parent_payload rb cfg b sid conf actors tasks producers (initial_counts conf) *
    MainChildEntry.child_status_uninit status))%logic.

(* The parent retains these cells for the success store and destruction of
   the configuration. The worker contract only consumes its own snapshot. *)
Definition caller_reserve k b ep reaped cfg conf (actors : list ConfigActors.ActorCell) tasks :=
  (main_aux b (main_env k) * MainReapFinish.reaped_flag reaped false * (MainSharedInit.capacity_at (Input.capacity conf) (Vptr cfg Ptrofs.zero) *
    (ConfigInit.vacant_actors (Zlength actors) (Vptr cfg Ptrofs.zero) * (ProductionConfigStorage.initial_config_padding cfg *
      (ProductionTraceStorage.reserved_trace b ep * ConfigOwned.heap_ids (ConfigTask.known_allocations tasks))))))%logic.

Lemma main_aux_outside b le : private_to b (main_aux b le).
Proof.
  intros bytes r (action & info & (_ & _ & _ & Action & Info) & Slots).
  refine (WorkerSpawnResources.sepcon_private _ _ _ _ _ r Slots).
  - apply WorkerSpawnResources.memory_block_private; [lia|]. intros view [= <-]. exact Action.
  - apply WorkerSpawnResources.memory_block_private; [lia|]. intros view [= <-]. exact Info.
Qed.

Lemma caller_reserve_outside k b ep reaped cfg conf actors tasks :
  reaped <> b -> cfg <> b -> private_to b (caller_reserve k b ep reaped cfg conf actors tasks).
Proof.
  intros Flag Cfg bytes. unfold caller_reserve. repeat apply WorkerSpawnResources.sepcon_private.
  - apply main_aux_outside.
  - apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Flag.
  - apply WorkerSpawnResources.actor_field_private. intros view [= <-]. exact Cfg.
  - apply array_private. intros view [= <-]. exact Cfg.
  - apply WorkerSpawnResources.memory_block_private; [lia|]. intros view [= <-]. exact Cfg.
  - apply ProductionStaticReserve.reserved_private.
  - intros r (v & NoneAt & _) loc _. exact (NoneAt loc).
Qed.

Theorem parent_payload_outside rb cfg b sid conf actors tasks producers counts :
  rb <> b -> cfg <> b -> producers <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  private_to b (parent_payload rb cfg b sid conf actors tasks producers counts).
Proof.
  intros Run Cfg Prod Texts bytes. unfold parent_payload, ConfigTask.task_table.
  repeat apply WorkerSpawnResources.sepcon_private.
  - apply array_private. intros view [= <-]. exact Cfg.
  - apply WorkerSpawnResources.task_ids_private. apply Forall_forall. intros e Member. apply Texts. now apply in_map.
  - apply WorkerSpawnResources.actor_field_private. intros view [= <-]. exact Cfg.
  - apply array_private. intros view [= <-]. exact Cfg.
  - apply array_private. intros view [= <-]. exact Cfg.
  - apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Run.
  - apply WorkerSpawnResources.actor_field_private. intros view [= <-]. exact Cfg.
  - apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Prod.
Qed.

Theorem spawn_private_outside rb cfg b sid conf actors tasks producers status eb eo :
  eb <> b -> rb <> b -> cfg <> b -> producers <> b -> status <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  private_to b (spawn_private rb cfg b sid conf actors tasks producers status eb eo).
Proof.
  intros Err Run Cfg Prod Status Texts bytes. unfold spawn_private.
  apply WorkerSpawnResources.sepcon_private; [now apply errno_bytes_private|].
  apply WorkerSpawnResources.sepcon_private.
  - now apply parent_payload_outside.
  - apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Status.
Qed.

Lemma append_pid ids child : Zlength ids < 32 ->
  upd_Znth (Zlength ids) (pid_table ids) (pid_result child) = pid_table (ids ++ [child]).
Proof.
  intro Room. unfold MainSpawnLoop.spawned_pid_table. rewrite map_app, length_app.
  rewrite upd_Znth_app2 by (rewrite Zlength_map; pose proof (Zlength_nonneg (repeat (Vint Int.zero) (32 - length ids))); lia).
  rewrite Zlength_map, Z.sub_diag. rewrite Zlength_correct in Room.
  replace (32 - length ids)%nat with (S (32 - (length ids + length [child]))) by (cbn [length]; lia).
  cbn [repeat map]. rewrite upd_Znth0, <- app_assoc. reflexivity.
Qed.

Definition spawn_registers te rb cfg reaped i :=
  PTree.get _run te = Some (Vptr rb Ptrofs.zero) /\ PTree.get _config te = Some (Vptr cfg Ptrofs.zero) /\
  PTree.get _all_reaped te = Some (Vptr reaped Ptrofs.zero) /\ PTree.get _i te = Some (counter i).

Definition tested_control k ve te count i :=
  if Z.ltb i count then fork_callstate k ve te else State code Sskip k ve te.

(* The child inherits the whole private frame, including errno.  Its
   subsequent stack slots are allocated after the live mapping. *)
Definition worker_snapshot ep b rb cfg actors tasks jm :=
  Mem.valid_block (m_dry jm) b /\ exists eb eo sid conf producers status children cells,
    let R := spawn_private rb cfg b sid conf actors tasks producers status eb eo in
    ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    children <> b /\ cfg <> b /\ private_to b R /\
    (spawn_frame children cells cfg (Zlength actors) R * TT)%logic (m_phi jm).

(* Birth records only the fork and inherited memory. A later abort may
   terminate the child before it has entered the worker body. *)
Definition worker_birth call run ep b k ve rb cfg reaped actors tasks i child j :=
  let pid := root_pid call in let parent := Some pid in
  action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) /\
  child <> pid /\ Z.pos child <= Int.max_signed /\
  exists te jm,
    spawn_registers te rb cfg reaped i /\
    worker_snapshot ep b rb cfg actors tasks jm /\
    (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) /\
    at_control child parent ep b (m_dry jm) (Returnstate (Vint Int.zero) (fork_cont k ve te)) (at_state run (S j)).

(* The parent does not wait for the worker entry proof. Its witness can be
   later than the next fork, or still pending at a putative root return. *)
Definition worker_launch call run ep b k ve rb cfg reaped actors tasks i child j :=
  let pid := root_pid call in let parent := Some pid in
  action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) /\
  child <> pid /\ Z.pos child <= Int.max_signed /\
  exists te jm,
    let body := WorkerSpawnResources.worker_body_at k ve te rb cfg i in
    spawn_registers te rb cfg reaped i /\
    worker_snapshot ep b rb cfg actors tasks jm /\
    (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) /\
    at_control child parent ep b (m_dry jm) (Returnstate (Vint Int.zero) (fork_cont k ve te)) (at_state run (S j)) /\
    (live_at_return call run child parent ep (S j) \/
      exists t, (j < t)%nat /\ at_control child parent ep b (m_dry jm) body (at_state run t) /\
        worker_ready child parent ep b body rb cfg actors tasks i (at_state run t)).

Inductive launch_history (launch : Z -> positive -> nat -> Prop) (start : nat) : list positive -> nat -> Prop :=
| LaunchStart : launch_history launch start [] start
| LaunchNext ids n j child t :
    launch_history launch start ids n -> (n <= j < t)%nat -> ~ In child ids ->
    launch (Zlength ids) child j -> launch_history launch start (ids ++ [child]) t.

Lemma launch_history_index launch start ids n : launch_history launch start ids n ->
  NoDup ids /\ forall i child, nth_error ids i = Some child ->
    exists j, (start <= j < n)%nat /\ launch (Z.of_nat i) child j.
Proof.
  intro H. assert (Order : (start <= n)%nat) by (induction H; lia).
  induction H as [|ids n j child t H IH Times Fresh Launch].
  - split; [constructor|intros [|i] child; discriminate].
  - assert (Earlier : (start <= n)%nat) by (clear - H; induction H; lia).
    destruct (IH Earlier) as [Unique Before]. split.
    + apply (Permutation_NoDup (Permutation_middle ids [] child)). rewrite app_nil_r. now constructor.
    + intros i pid At. destruct (lt_dec i (length ids)) as [Inside|Last].
      * rewrite nth_error_app1 in At by exact Inside. destruct (Before _ _ At) as (u & Range & Found).
        exists u. split; [lia|exact Found].
      * rewrite nth_error_app2 in At by lia. destruct (i - length ids)%nat as [|r] eqn:Index; [|destruct r; discriminate].
        injection At as <-. exists j. split; [lia|]. replace i with (length ids) by lia. now rewrite <- Zlength_correct.
Qed.

(* Unlike launch_history, this projection also accounts for all events
   between the recorded births. The last interval may extend through the
   loop test and the call setup for waitpid. *)
Definition launch_projection run pid start finish stop ids := forall j event,
  (start <= j < stop)%nat -> action_at run j = Some event -> event_process event = Some pid ->
  (event = KernelEvent (ProcessAction pid CStep) /\ c_ticket (at_state run j) pid) \/
  exists child, (j < finish)%nat /\ In child ids /\ event = KernelEvent (ProcessAction pid (Forked child)) /\ can_replay (at_state run j) pid.

Lemma deadline_launch_quiet run pid start finish stop ids :
  launch_projection run pid start finish stop ids -> no_commit run pid start stop.
Proof.
  intros Trace j batch Range Act. destruct (Trace j _ Range Act eq_refl) as [[Bad _]|(child & _ & _ & Bad & _)]; discriminate Bad.
Qed.

Lemma deadline_launch_tail run pid start finish stop ids :
  launch_projection run pid start finish finish ids -> local_actions run pid finish stop ->
  launch_projection run pid start finish stop ids.
Proof.
  intros Trace Local j e Range At Self. destruct (Nat.lt_ge_cases j finish).
  - exact (Trace j e ltac:(lia) At Self).
  - left. exact (Local j e ltac:(lia) At Self).
Qed.

Lemma deadline_launch_next run pid start n j t ids child :
  launch_projection run pid start n n ids -> (n <= j < t)%nat -> not_selected run pid n j ->
  action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) -> can_replay (at_state run j) pid -> local_actions run pid (S j) t ->
  launch_projection run pid start t t (ids ++ [child]).
Proof.
  intros Trace Time Wait Fork Replay Local i e Range At Self. destruct (Nat.lt_ge_cases i n).
  - destruct (Trace i e ltac:(lia) At Self) as [Step|(p & Bound & Member & Eq)]; [now left|].
    right. exists p. split; [lia|]. split; [apply in_or_app; now left|exact Eq].
  - destruct (Nat.lt_trichotomy i j) as [Before|[->|After]].
    + exfalso. exact (Wait i e ltac:(lia) At Self).
    + right. exists child. split; [lia|]. split; [apply in_or_app; right; now left|split; [congruence|exact Replay]].
    + left. exact (Local i e ltac:(lia) At Self).
Qed.

Section Spawn.
Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (program : Clight.program) (call : Invocation) (run : ConcreteRun) (k : cont)
  (rb cfg reaped b children producers status eb : block) (eo : ptrofs) (sid : int)
  (conf : Input.Configuration) (records : list Input.InputRecord)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry).
Let pid := root_pid call.
Let ep := Vptr eb eo.
Let count := Zlength actors.
Let ve := MainChildEntry.child_env children producers status.
Let Small := spawn_private rb cfg b sid conf actors tasks producers status eb eo.
Let R := (Small * caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic.
Let launch := worker_launch call run ep b k ve rb cfg reaped actors tasks.

Definition spawn_checkpoint ids n :=
  ledger pid ids (at_state run n) /\ exists te jm,
    spawn_registers te rb cfg reaped (Zlength ids) /\
    Mem.valid_block (m_dry jm) b /\
    (spawn_frame children (pid_table ids) cfg count R * TT)%logic (m_phi jm) /\
    at_control pid None ep b (m_dry jm) (tested_control k ve te count (Zlength ids)) (at_state run n).

Hypotheses (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Fair : fairly_scheduled program (linux points) call run) (Healthy : ProductionComposition.fault_free run)
  (Prefix : ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call))
    (ConfigReadPrefix.AfterHeader conf records actors tasks))
  (Bound : count <= 32) (Cfg : cfg <> b) (Table : children <> b) (Err : eb <> b)
  (Align : (align_chunk Mint32 | Ptrofs.unsigned eo))
  (Text : forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b)
  (SmallPrivate : private_to b Small) (Outside : private_to b R).

Let birth := worker_birth call run ep b k ve rb cfg reaped actors tasks.
Definition denied_iteration ids n := exists te jm,
  spawn_registers te rb cfg reaped (Zlength ids) /\ Mem.valid_block (m_dry jm) b /\
  (spawn_frame children (pid_table ids) cfg count R * TT)%logic (m_phi jm) /\
  concurrent_denial points program call run n eb eo b (m_dry jm) k ve te ids.

Theorem spawn_iteration_choice ids n : Zlength ids < count -> spawn_checkpoint ids n ->
  denied_iteration ids n \/
  exists child j t, (n <= j < t)%nat /\ not_selected run pid n j /\ local_actions run pid (S j) t /\ ~ In child ids /\ can_replay (at_state run j) pid /\ birth (Zlength ids) child j /\
    spawn_checkpoint (ids ++ [child]) t.
Proof.
  intros More (Ledger & te & jm & Regs & Valid & Owned & Here).
  unfold tested_control in Here. rewrite (proj2 (Z.ltb_lt _ _) More) in Here.
  destruct Regs as (Run & Config & Reaped & Index).
  assert (Range : 0 <= Zlength ids < count) by (split; [apply Zlength_nonneg|exact More]).
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  assert (Access : Mem.valid_access (m_dry jm) Mint32 eb (Ptrofs.unsigned eo) Writable).
  { apply (errno_bytes_access jm eb eo TT Align). rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned].
    unfold spawn_frame, table_frame, R, Small, spawn_private. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Inputs : (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm)).
  { rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned]. unfold spawn_frame, table_frame, R, Small, spawn_private, parent_payload, ConfigActors.actor_table, count.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (concurrent_fork_choice points program call run n eb eo b _ k ve te ids Linked Exec Fair Err Access Ledger Here)
    as [Denied|(j & child & Later & Before & Event & Replay & Other & Fits & Fresh & Added & Parent & Child)].
  { left. exists te,jm. exact (conj (conj Run (conj Config (conj Reaped Index))) (conj Valid (conj Owned Denied))). }
  right.
  destruct (fair_parent_retests points program call run (S j) ep b k ve te child children cfg count (Zlength ids)
    (pid_table ids) jm R (ledger pid (ids ++ [child])) Linked Exec Fair (ledger_local_frame _ _ _ _)
    Added Fits Range Bound Index Config eq_refl eq_refl Table Cfg Outside Owned Parent)
    as (u & t & after & Times & After & Store & Kept & Next & Post & Preserve).
  exists child, j, t. split; [lia|]. split; [exact Before|]. split; [exact After|]. split; [exact Fresh|]. split; [exact Replay|]. split.
  - refine (conj Event (conj Other (conj Fits _))). exists te, jm. cbn zeta.
    refine (conj (conj Run (conj Config (conj Reaped Index))) (conj _ (conj Inputs Child))).
    { split; [exact Valid|]. exists eb, eo, sid, conf, producers, status, children, (pid_table ids).
      refine (conj eq_refl (conj Err (conj Align (conj Table (conj Cfg (conj SmallPrivate _)))))).
      rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned]. unfold spawn_frame, table_frame, R, Small, count.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  - split; [exact Kept|]. exists (next_test te child (Zlength ids) count), after.
    rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite append_pid in Post by lia.
    split; [|exact (conj (Preserve Valid) (conj Post Next))]. unfold spawn_registers.
    destruct (next_test_registers te child (Zlength ids) count) as (A & B & C & D).
    exact (conj (eq_trans A Run) (conj (eq_trans B Config) (conj (eq_trans C Reaped) D))).
Qed.

Theorem fair_spawn_iteration ids n : Zlength ids < count -> spawn_checkpoint ids n ->
  exists child j t, (n <= j < t)%nat /\ not_selected run pid n j /\ local_actions run pid (S j) t /\ ~ In child ids /\ can_replay (at_state run j) pid /\ launch (Zlength ids) child j /\
    spawn_checkpoint (ids ++ [child]) t.
Proof.
  intros More At. destruct (spawn_iteration_choice ids n More At)
    as [(te & jm & _ & _ & _ & j & err & next & _ & _ & Action & _)|
        (child & j & t & Times & Before & After & Fresh & Replay & Born & End)].
  { exfalso. apply Healthy. exists j,(KernelEvent (ProcessAction pid (ForkFailed err))). exact (conj Action I). }
  exists child,j,t. refine (conj Times (conj Before (conj After (conj Fresh (conj Replay (conj _ End)))))).
  destruct Born as (Event & Other & Fits & te & jm & (Run & Config & Reaped & Index) & Snapshot & Inputs & Child).
  refine (conj Event (conj Other (conj Fits _))). exists te,jm. cbn zeta.
  refine (conj (conj Run (conj Config (conj Reaped Index))) (conj Snapshot (conj Inputs (conj Child _)))).
  assert (Range : 0 <= Zlength ids < count) by (split; [apply Zlength_nonneg|exact More]).
  exact (fair_worker_enters_body points program call run (S j) child ep b k ve te rb cfg actors tasks (Zlength ids) jm
    Linked Exec Fair Healthy eq_refl Run Config Index Cfg Text Range Bound (parsed_delays_in_range _ _ _ _ _ _ Prefix Range) Inputs Child).
Qed.

Theorem spawn_loop_choice start fuel ids n : Zlength ids + Z.of_nat fuel = count ->
  launch_history birth start ids n -> launch_projection run pid start n n ids -> spawn_checkpoint ids n ->
  exists pids t, launch_history birth start pids t /\ launch_projection run pid start t t pids /\
    ((Zlength pids = count /\ spawn_checkpoint pids t) \/ (Zlength pids < count /\ denied_iteration pids t)).
Proof.
  revert ids n. induction fuel as [|fuel IH]; intros ids n Size History Trace At.
  - exists ids,n. split; [exact History|]. split; [exact Trace|]. left. split; [lia|exact At].
  - destruct (spawn_iteration_choice ids n ltac:(lia) At) as [Denied|(child & j & t & Times & Wait & Local & Fresh & Replay & Event & Next)].
    + exists ids,n. split; [exact History|]. split; [exact Trace|]. right. split; [lia|exact Denied].
    + exact (IH (ids ++ [child]) t ltac:(rewrite Zlength_app,Zlength_cons,Zlength_nil;lia)
        (LaunchNext _ _ _ _ _ _ _ History Times Fresh Event)
        (deadline_launch_next _ _ _ _ _ _ _ _ Trace Times Wait (proj1 Event) Replay Local) Next).
Qed.

Theorem fair_spawn_loop start fuel ids n : Zlength ids + Z.of_nat fuel = count ->
  launch_history launch start ids n -> launch_projection run pid start n n ids -> spawn_checkpoint ids n ->
  exists pids t, Zlength pids = count /\ launch_history launch start pids t /\ launch_projection run pid start t t pids /\ spawn_checkpoint pids t.
Proof.
  revert ids n. induction fuel as [|fuel IH]; intros ids n Size History Trace At.
  - exists ids, n. split; [lia|]. split; [exact History|]. split; [exact Trace|exact At].
  - destruct (fair_spawn_iteration ids n ltac:(lia) At) as (child & j & t & Times & Wait & Local & Fresh & Replay & Event & Next).
    destruct (IH (ids ++ [child]) t ltac:(rewrite Zlength_app, Zlength_cons, Zlength_nil; lia)
      (LaunchNext _ _ _ _ _ _ _ History Times Fresh Event)
      (deadline_launch_next _ _ _ _ _ _ _ _ Trace Times Wait (proj1 Event) Replay Local) Next) as (pids & u & Len & All & Tail & Done).
    exists pids, u. exact (conj Len (conj All (conj Tail Done))).
Qed.
End Spawn.

Lemma initial_ledger call w ep source s :
  attached_root call w s -> root_alone call ep source w -> ledger (root_pid call) [] s.
Proof.
  intros [Host _ _ _ _] Alone child. split; [|contradiction].
  intros (p & Found & Parent). unfold root_alone in Alone. rewrite Host, Alone in Found.
  destruct (Pos.eq_dec child (root_pid call)) as [->|Other].
  - rewrite PTree.gss in Found. injection Found as <-. discriminate Parent.
  - rewrite PTree.gso, PTree.gempty in Found by exact Other. discriminate.
Qed.

(* Keep the unique archived root, its actual import and the separation
   assertion together until the queue and injection projections are made. *)
Definition pool_origin call conf records s b sid :=
  let w := host_of s in
  ProductionTimedFrame.attached_backing s b SharedInit.shared_size /\
  semaphore_set w = Some (sid, Protocol.permits (Input.input_initial conf records)) /\
  ProcessMutex.mutex_refines w sid None /\
  exists bytes jm ep st, root_alone call ep st w /\ state_mem st = m_dry jm /\
    mapping w = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) (m_dry jm) = Some (m_dry jm) /\
    ScalarImage.scalar_image (m_dry jm) b /\
    (MainSharedInit.initialized_shared (Input.capacity conf) (Vptr b Ptrofs.zero) * TT)%logic (m_phi jm).

Definition launch_origin program call conf records s b sid cfg tasks :=
  pool_origin call conf records s b sid /\
  forall ep st, current_process s (root_pid call) = Some (process None ep (Running st)) ->
    mapped_inputs program b cfg tasks ep (state_mem st).

(* Preserve the parent control before the very first fork, including the
   saved main continuation and the environment inherited by the children. *)
Definition output_ready call fd tasks s :=
  aliased_paths call = false /\ sigchld_configured s = true /\ input_stream (libc s) = None /\
  disk_input s = input_image call /\ disk_output s = Some [] /\
  output_handle s = Some (output_descriptor (root_pid call) fd) /\
  active_output s = Some (ProcessWritev.output_file (root_pid call) fd []) /\
  allocations (libc s) = ConfigTask.known_allocations tasks.

Definition root_entry call run start b k ve (le : env) rb cfg reaped fd tasks :=
  PTree.get _run le = Some (rb, MainClose.t_run) /\ PTree.get _config le = Some (cfg, MainClose.t_config) /\
  PTree.get _all_reaped le = Some (reaped, tbool) /\ output_ready call fd tasks (at_state run start) /\
  startup call run start /\ exists ep base te,
  at_control (root_pid call) None ep b base (fork_callstate (Kseq reap_tail k) ve te) (at_state run start).

Definition fork_report program call run start ep b k children producers status :=
  let s := at_state run start in
  exists te m bytes,
    current_process s (root_pid call) = Some (process None ep (Running
      (fork_callstate (Kseq reap_tail k) (MainChildEntry.child_env children producers status) te m))) /\
    PTree.get (root_pid call) (pending_sleeps (runtime s)) = None /\
    visible_mapping s (Some (root_pid call)) = Some (shared_view b bytes) /\
    ProductionReportImage.report_frame program call run ep b m [children; producers; status].

Theorem first_spawn_checkpoint program call conf records run :
  first_spawn program call conf records run ->
  exists mapped created configured start eb eo le regs fd rb cfg reaped b sid actors tasks children producers status,
    let pid := root_pid call in let ep := Vptr eb eo in let count := Zlength actors in
    let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid in
    let ve := MainChildEntry.child_env children producers status in
    let R := (spawn_private rb cfg b sid conf actors tasks producers status eb eo * caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic in
    (mapped < created < configured)%nat /\ (configured < start)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction pid (Mapped b SharedInit.shared_size))) /\
    action_at run created = Some (KernelEvent (ProcessAction pid (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction pid (SemaphoreConfigured (Protocol.permits (Input.input_initial conf records))))) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program cfg tasks children producers status /\
      root_entry call run start b k ve le rb cfg reaped fd tasks) /\
    cfg <> b /\ rb <> b /\ children <> b /\ producers <> b /\ status <> b /\ eb <> b /\
    (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) /\
    4 <= count <= 32 /\ reaped <> b /\ launch_origin program call conf records (at_state run start) b sid cfg tasks /\
    private_to b (spawn_private rb cfg b sid conf actors tasks producers status eb eo) /\ private_to b R /\
    fork_report program call run start ep b k children producers status /\
    (exists child, action_at run start = Some (KernelEvent (ProcessAction pid (Forked child)))) /\
    spawn_checkpoint call run (Kseq reap_tail k) rb cfg reaped b children producers status eb eo sid conf actors tasks [] start.
Proof.
  intro First. destruct First
    as (mapped & created & configured & start & child & ep & le & regs & fd & rb & cfg & reaped & b & sid & [block bytes] &
        w & ready & actors & tasks & children & producers & status & eb & eo & Startup & Order & Later & Mapped & Created & Configured & Born &
        Attached & Alone & _ & _ & _ & _ & Map & Block & Sem & Lock & Import & Run & Cfg & Table & Status & Text & Unique &
        Bounds & Prefix & Fd & Result & Signal & Disk & Out & Handle & Ids & (Writer & Distinct & RunSlot & ConfigSlot & FlagSlot) & Prod & -> & Err & Align & Full & _ & (Scalar & _) & Inputs & Report & Flag & Owned).
  cbn [shared_block] in Block, Run, Table, Status, Prod. subst block.
  set (count := Zlength actors) in *.
  set (k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (first := first_test rb cfg reaped conf count) in *.
  set (R := spawn_private rb cfg b sid conf actors tasks producers status eb eo).
  assert (Reports : fork_report program call run start (Vptr eb eo) b k children producers status).
  { exists first,(m_dry ready),bytes. destruct Attached as [Host _ Idle Active _].
    split; [unfold current_process,root_alone in *;rewrite Host,Alone;apply PTree.gss|].
    rewrite Idle,PTree.gempty. split; [reflexivity|]. split; [|exact Report].
    unfold visible_mapping,uses_shared_view. rewrite Active,Host. exact Map. }
  assert (Origin : pool_origin call conf records (at_state run start) b sid).
  { split; [exact Full|]. rewrite (attached_host _ _ _ Attached). split; [exact Sem|]. split; [exact Lock|].
    exists bytes, ready. eexists _, _. split; [exact Alone|].
    refine (conj eq_refl (conj Map (conj Import (conj Scalar _)))).
    assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned]. unfold first_fork_frame, children_resources.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Initial : launch_origin program call conf records (at_state run start) b sid cfg tasks).
  { split; [exact Origin|]. intros err st Found. unfold current_process in Found.
    rewrite (attached_host _ _ _ Attached), Alone, PTree.gss in Found. injection Found as <- <-. exact Inputs. }
  assert (Outside : private_to b R) by (apply spawn_private_outside; assumption).
  assert (Both : private_to b (R * caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic).
  { intro current. apply WorkerSpawnResources.sepcon_private; [apply Outside|now apply caller_reserve_outside]. }
  assert (Start : spawn_checkpoint call run (Kseq reap_tail k) rb cfg reaped b children producers status eb eo sid conf actors tasks [] start).
  { split; [eapply initial_ledger; eassumption|]. exists first, ready.
    split; [repeat split; reflexivity|]. split.
    { apply (initialized_shared_valid ready b (Input.capacity conf) TT).
      assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
      rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned]. unfold first_fork_frame, children_resources.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    split.
    - assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
      rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned]. unfold spawn_frame, table_frame, spawn_private, parent_payload, initial_counts, spawn_stack,
        first_fork_frame, children_resources, workload_resources, ConfigActors.actor_table, spawn_args, caller_reserve.
      change (main_env (Kseq reap_tail k)) with le. change (pid_table []) with MainChildEntry.empty_pids. unfold count. cancel;
        apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
    - unfold tested_control. fold count. rewrite Zlength_nil, (proj2 (Z.ltb_lt 0 count) ltac:(lia)).
      destruct Attached as [Host _ Idle Active _]. exists bytes, bytes, (m_dry ready).
      split; [unfold current_process, root_alone in *; rewrite Host, Alone; apply PTree.gss|].
      rewrite Idle, PTree.gempty. split; [reflexivity|]. split; [|now split].
      unfold visible_mapping, uses_shared_view. rewrite Active, Host. exact Map. }
  assert (Entry : root_entry call run start b k ve le rb cfg reaped fd tasks).
  { refine (conj RunSlot (conj ConfigSlot (conj FlagSlot (conj _ _)))).
    { exact (conj Distinct (conj Signal (conj (attached_closed _ _ _ Attached) (conj Disk (conj Out
        (conj Handle (conj Writer Ids))))))). }
    split; [exact Startup|]. destruct Start as (_ & initial & heap & _ & _ & _ & Control).
    unfold tested_control in Control. fold count in Control. rewrite Zlength_nil, (proj2 (Z.ltb_lt 0 count) ltac:(lia)) in Control.
    eexists _,_,_. exact Control. }
  exists mapped, created, configured, start, eb, eo, le, regs, fd, rb, cfg, reaped, b, sid, actors, tasks,
    children, producers, status. cbn zeta.
  refine (conj Order (conj Later (conj Mapped (conj Created (conj Configured (conj Prefix (conj Fd (conj (conj (proj1 Result) (conj (proj1 (proj2 Result)) (conj (proj2 (proj2 Result)) Entry))) _)))))))).
  refine (conj Cfg (conj Run (conj Table (conj Prod (conj Status (conj Err (conj Align (conj Text (conj Unique _))))))))).
  exact (conj Bounds (conj Flag (conj Initial (conj Outside (conj Both (conj Reports (conj (ex_intro _ child Born) Start))))))).
Qed.

Theorem fair_valid_input_spawns_workers points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists mapped created configured start t eb eo le regs fd rb cfg reaped b sid actors tasks children producers status ids te jm,
    let pid := root_pid call in let ep := Vptr eb eo in let count := Zlength actors in
    let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid in
    let ve := MainChildEntry.child_env children producers status in
    let R := (spawn_private rb cfg b sid conf actors tasks producers status eb eo * caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic in
    (mapped < created < configured)%nat /\ (configured < start)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction pid (Mapped b SharedInit.shared_size))) /\
    action_at run created = Some (KernelEvent (ProcessAction pid (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction pid (SemaphoreConfigured (Protocol.permits (Input.input_initial conf records))))) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program cfg tasks children producers status /\
      root_entry call run start b k ve le rb cfg reaped fd tasks) /\
    cfg <> b /\ rb <> b /\ children <> b /\ producers <> b /\ status <> b /\ eb <> b /\
    (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) /\
    4 <= count <= 32 /\ Zlength ids = count /\ NoDup ids /\
    launch_history (worker_launch call run ep b (Kseq reap_tail k) ve rb cfg reaped actors tasks) start ids t /\
    launch_projection run pid start t t ids /\ launch_origin program call conf records (at_state run start) b sid cfg tasks /\
    ledger pid ids (at_state run t) /\ spawn_registers te rb cfg reaped count /\ reaped <> b /\
    (spawn_frame children (pid_table ids) cfg count R * TT)%logic (m_phi jm) /\
    at_control pid None ep b (m_dry jm) (State code Sskip (Kseq reap_tail k) ve te) (at_state run t).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (first_spawn_checkpoint _ _ _ _ _ (fair_valid_input_first_fork _ _ _ _ _ _ Linked Exec Allowed Valid Healthy))
    as (mapped & created & configured & start & eb & eo & le & regs & fd & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & Order & Later & Mapped & Created & Configured & Prefix & Fd & Result & Cfg & Run &
        Table & Prod & Status & Err & Align & Text & Unique & Bounds & Flag & Initial & Outside & Both & _ & _ & Start).
  set (count := Zlength actors) in *.
  set (k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid) in *.
  destruct (fair_spawn_loop points program call run (Kseq reap_tail k) rb cfg reaped b children producers status eb eo sid
    conf records actors tasks Linked Exec (proj1 Allowed) Healthy Prefix (proj2 Bounds) Cfg Table Err Align Text Outside Both
    start (Z.to_nat count) [] start ltac:(rewrite Zlength_nil, Z2Nat.id by lia; lia) (LaunchStart _ _)
    ltac:(intros j e Range; lia) Start)
    as (ids & t & Size & History & Quiet & Ledger & te & jm & Regs & _ & Frame & Ended).
  unfold tested_control in Ended. rewrite Size, Z.ltb_irrefl in Ended. rewrite Size in Regs.
  exists mapped, created, configured, start, t, eb, eo, le, regs, fd, rb, cfg, reaped, b, sid, actors, tasks,
    children, producers, status, ids, te, jm. cbn zeta.
  refine (conj Order (conj Later (conj Mapped (conj Created (conj Configured (conj Prefix (conj Fd (conj Result _)))))))).
  refine (conj Cfg (conj Run (conj Table (conj Prod (conj Status (conj Err (conj Align (conj Text (conj Unique _))))))))).
  exact (conj Bounds (conj Size (conj (proj1 (launch_history_index _ _ _ _ History))
    (conj History (conj Quiet (conj Initial (conj Ledger (conj Regs (conj Flag (conj Frame Ended)))))))))).
Qed.
