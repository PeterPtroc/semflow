From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl MainClight MainChildCounts MainChildEntry MainReapFinish MainReapTable
  ProcessCore ProcessSequential ProcessSleep ProductionCollectLoop ProductionRootPrivateFrame ProductionCollectStart ProductionControl
  ProductionExecution ProductionLedger ProductionMainChildren ProductionParent ProductionReapReport ProductionSpawn
  ProductionStartupFrame ProductionWaitFrame WorkerSpawnResources.
From SemFlow Require ClightLocal ConfigActors ConfigInit ConfigOwned ConfigReadStack ConfigTask Input MainClose
  MainIpcReturn MainReapStart MainSharedInit MainWait ProcessPrivateStore ProcessStackView ProductionComposition
  ProductionConfigStorage ProductionDiagnostics ProductionFirstFork ProgramLink ScalarStore WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainIpcReturn.linked_run_children.
Local Definition tail := match MainReapStart.collect_finish with Ssequence _ t => t | _ => Sskip end.
Local Definition failed := match tail with Ssequence _ t => t | _ => Sskip end.
Local Definition mark := match MainReapStart.collect_finish with Ssequence a _ => a | _ => Sskip end.
Local Definition mark_at c te := State code mark (Kseq tail (caller c)) (collector_env c) te.
Local Definition marked c te := State code Sskip (Kseq tail (caller c)) (collector_env c) te.
Local Definition return_at c te := State code (Sreturn (Some (Econst_int Int.zero tint)))
  (Kseq failed (caller c)) (collector_env c) te.

Definition local_cells c ids counts old := (pid_table (pid_addr c) ids *
  (data_at Tsh tint old (Vptr (status_addr c) Ptrofs.zero) * producers_at (counts_addr c) counts))%logic.

Lemma finish_mark_contract program ext pid c te base F :
  collector_registers c te -> flag_addr c <> shared_addr c -> private_to (shared_addr c) F ->
  (reaped_flag (flag_addr c) false * (F * TT))%logic (m_phi base) ->
  private_step program ext pid (
    at_control pid None (collector_errno c) (shared_addr c) (m_dry base) (mark_at c te))
    (owned_control pid None (collector_errno c) (shared_addr c) (m_dry base) (marked c te)
      (reaped_flag (flag_addr c) true * F)%logic).
Proof.
  intros (_ & _ & Flag) Apart Private Frame.
  eapply framed_effect_contract with (P := (reaped_flag (flag_addr c) false * F)%logic);
    [intro; now split|intro; now split| |now rewrite VST.msl.seplog.sepcon_assoc|].
  - intro bytes. apply sepcon_private; [|apply Private]. apply data_at_private. intros view [= <-]. exact Apart.
  - intros bytes jm view Sync Own. rewrite VST.msl.seplog.sepcon_assoc in Own.
    destruct (ScalarStore.scalar_store jm tbool Mbool (Val.of_bool false) (Vint Int.one) (Vptr (flag_addr c) Ptrofs.zero)
      (F * TT)%logic (Val.of_bool false) (Vint Int.one) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _)
      ltac:(vm_compute; auto) eq_refl Own) as (after & Store & Ghost & Post).
    assert (Current : import_shared view (m_dry after) = Some (m_dry after))
      by (eapply ProcessPrivateStore.private_store_keeps_import; [exact Sync|exact Apart|exact Store]).
    exists after. split; [|split; [exact Current|rewrite VST.msl.seplog.sepcon_assoc; exact Post]].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
    eapply ClightLocal.step_assign with (loc := flag_addr c) (ofs := Ptrofs.zero) (bf := Full)
      (v2 := Vint Int.one) (v := Vint Int.one).
    + apply eval_Ederef, eval_Etempvar. exact Flag.
    + constructor.
    + reflexivity.
    + apply assign_loc_value with (chunk := Mbool); [reflexivity|exact Store].
Qed.

Lemma finish_return_contract program ext pid c te base ids counts old F :
  ProgramLink.linked = Some program -> is_call_cont (caller c) ->
  pid_addr c <> shared_addr c -> counts_addr c <> shared_addr c -> status_addr c <> shared_addr c ->
  private_to (shared_addr c) F -> (local_cells c ids counts old * (F * TT))%logic (m_phi base) ->
  private_step program ext pid
    (at_control pid None (collector_errno c) (shared_addr c) (m_dry base) (return_at c te))
    (owned_control pid None (collector_errno c) (shared_addr c) (m_dry base)
      (Returnstate (Vint Int.zero) (caller c)) F).
Proof.
  intros Linked Caller Table Prod Status Private Frame.
  eapply framed_effect_contract with (P := (local_cells c ids counts old * F)%logic);
    [intro; now split|intro; now split| |now rewrite VST.msl.seplog.sepcon_assoc|].
  - intro bytes. apply sepcon_private; [|apply Private]. unfold local_cells. repeat apply sepcon_private;
      apply data_at_private; intros view [= <-]; assumption.
  - intros bytes jm view Sync Own.
    set (slots := MainReapFinish.child_stack (pid_addr c) (counts_addr c) (status_addr c)).
    assert (Stack : (ConfigOwned.owned slots * (F * TT))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. rewrite VST.msl.seplog.sepcon_assoc.
      apply VST.msl.seplog.sepcon_derives; [apply MainReapFinish.child_cells_own_stack|apply VST.msl.seplog.derives_refl]. }
    destruct (ConfigReadStack.free_owned_stack slots jm _ ltac:(repeat constructor; cbn; lia) Stack)
      as (after & Free & _ & _ & Post).
    assert (Outside : Forall (fun range => fst (fst range) <> shared_block (shared_view (shared_addr c) bytes))
      (map ConfigReadStack.stack_range slots)) by (repeat constructor; assumption).
    pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Outside Free Sync) as Current.
    exists after. split; [|exact (conj Current Post)].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
    assert (K : call_cont (Kseq failed (caller c)) = caller c) by
      (destruct (caller c); try contradiction; reflexivity).
    unfold return_at. cbn [with_mem].
    replace (Returnstate (Vint Int.zero) (caller c) (m_dry after)) with
      (Returnstate (Vint Int.zero) (call_cont (Kseq failed (caller c))) (m_dry after)) by now rewrite K.
    eapply ClightLocal.step_return_1 with (v := Vint Int.zero); [constructor|reflexivity|].
    pose proof MainReapFinish.linked_child_stack as Layout. rewrite Linked in Layout. unfold collector_env. now rewrite Layout.
Qed.

Definition caller_post c sid conf actors tasks :=
  (errno_bytes (errno_addr c) (errno_offset c) *
    (MainClose.run_args Tsh (Vptr (run_addr c) Ptrofs.zero) (Vptr (shared_addr c) Ptrofs.zero) sid *
      (MainSharedInit.capacity_at (Input.capacity conf) (Vptr (config_addr c) Ptrofs.zero) *
        (ProductionTraceStorage.reserved_trace (shared_addr c) (collector_errno c) *
         (main_aux (shared_addr c) (main_env (ProductionCollectLoop.caller c)) * workload_resources (config_addr c) conf actors tasks)))))%logic.

Lemma caller_post_private c sid conf actors tasks :
  collector_private c -> run_addr c <> shared_addr c ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> shared_addr c) ->
  private_to (shared_addr c) (caller_post c sid conf actors tasks).
Proof.
  intros (_ & Cfg & Err & _) Run Text bytes.
  unfold caller_post, workload_resources, ConfigActors.actor_table, ConfigTask.task_table. cbn zeta.
  repeat apply sepcon_private.
  - now apply errno_bytes_private.
  - apply data_at_private. intros view [= <-]. exact Run.
  - apply actor_field_private. intros view [= <-]. exact Cfg.
  - apply ProductionStaticReserve.reserved_private.
  - apply main_aux_outside.
  - apply actor_field_private. intros view [= <-]. exact Cfg.
  - apply actor_field_private. intros view [= <-]. exact Cfg.
  - apply ProductionSpawn.array_private. intros view [= <-]. exact Cfg.
  - apply ProductionSpawn.array_private. intros view [= <-]. exact Cfg.
  - apply actor_field_private. intros view [= <-]. exact Cfg.
  - apply ProductionSpawn.array_private. intros view [= <-]. exact Cfg.
  - apply ProductionSpawn.array_private. intros view [= <-]. exact Cfg.
  - apply task_ids_private. apply Forall_forall. intros e Member. apply Text. now apply in_map.
  - apply WorkerSpawnResources.memory_block_private; [lia|]. intros view [= <-]. exact Cfg.
  - intros r (v & NoneAt & _) loc _. exact (NoneAt loc).
Qed.

Definition children_returned call run c sid conf actors tasks n :=
  ledger (root_pid call) [] (at_state run n) /\ exists jm,
    collector_at call run c jm (Returnstate (Vint Int.zero) (caller c)) n /\
    (reaped_flag (flag_addr c) true * caller_post c sid conf actors tasks * TT)%logic (m_phi jm).

Theorem framed_collect_finish points program call run c sid conf actors tasks counts slots n G D :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  is_call_cont (caller c) -> collector_private c -> run_addr c <> shared_addr c ->
  counts_addr c <> shared_addr c -> flag_addr c <> shared_addr c ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> shared_addr c) ->
  Zlength slots = Zlength actors -> outstanding slots = [] ->
  collect_boundary call run c slots (collector_data c sid conf actors tasks counts) n ->
  private_frame program (linux points) (root_pid call) G -> G (at_state run n) ->
  local_frame program (linux points) (root_pid call) D -> D (at_state run n) ->
  exists u v, (n <= u < v)%nat /\ action_at run u = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
    action_at run v = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
    G (at_state run (S v)) /\ D (at_state run (S v)) /\ children_returned call run c sid conf actors tasks (S v).
Proof.
  intros Linked Exec Fair Healthy Caller Private Run Prod Flag Text Size Empty Boundary Preserve Initial Stable Base.
  assert (Both : local_frame program (linux points) (root_pid call)
    (fun s => ledger (root_pid call) [] s /\ D s)).
  { intros s event after [Book Extra] Step Choice. split.
    - exact (ledger_local_frame _ _ _ _ _ _ _ Book Step Choice).
    - exact (Stable _ _ _ Extra Step Choice). }
  unfold collect_boundary in Boundary. rewrite Empty in Boundary.
  destruct Boundary as (Ledger & te & base & old & Regs & _ & Frame & Start).
  set (F := caller_post c sid conf actors tasks). set (L := local_cells c (pid_cells slots) counts old).
  assert (Post : private_to (shared_addr c) F) by (now apply caller_post_private).
  destruct Private as (Table & Cfg & Err & Status & Align).
  assert (Local : private_to (shared_addr c) (L * F)%logic).
  { intro bytes. apply sepcon_private; [|apply Post]. unfold L, local_cells. repeat apply sepcon_private;
      apply data_at_private; intros view [= <-]; assumption. }
  assert (Split : (reaped_flag (flag_addr c) false * ((L * F) * TT))%logic (m_phi base)).
  { eapply WritevMemory.use_derives; [|exact Frame].
    unfold collector_frame, collect_frame, parent_wait_frame, spawn_frame, table_frame, collector_data,
      parent_payload, caller_reserve, F, caller_post, L, local_cells, workload_resources, ConfigActors.actor_table,
      ProductionFirstFork.spawn_args. rewrite Size. cancel. }
  assert (Begin : control_path (globalenv program)
    (State code MainReapStart.collect_finish (caller c) (collector_env c) te) (mark_at c te)).
  { next_control ltac:(eapply ClightLocal.step_seq). constructor. }
  destruct (private_root_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Both
    (conj Ledger Base) Preserve Initial Begin Start) as (t & Later & Inv & Gt & At).
  destruct (private_root_contract _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Both Inv Preserve Gt At
    (at_control_peer points program _ _ _ _ _ _) (finish_mark_contract _ _ _ _ _ _ _ Regs Flag Local Split))
    as (u & Write & Store & EmptyLedger & Gu & jm & Mark & Own & _).
  assert (End : control_path (globalenv program) (marked c te) (return_at c te)).
  { next_control ltac:(eapply ClightLocal.step_skip_seq). next_control ltac:(eapply ClightLocal.step_seq). constructor. }
  destruct (private_root_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Both
    EmptyLedger Preserve Gu End Mark) as (j & Next & Kept & Gj & Return).
  assert (Keep : private_to (shared_addr c) (reaped_flag (flag_addr c) true * F)%logic).
  { intro bytes. apply sepcon_private; [|apply Post]. apply data_at_private. intros view [= <-]. exact Flag. }
  assert (Stack : (L * ((reaped_flag (flag_addr c) true * F) * TT))%logic (m_phi jm))
    by (eapply WritevMemory.use_derives; [|exact Own]; cancel).
  destruct (private_root_contract _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Both Kept Preserve Gj Return
    (at_control_peer points program _ _ _ _ _ _) (finish_return_contract _ _ _ _ _ _ _ _ _ _ Linked Caller Table Prod Status Keep Stack))
    as (v & Last & Release & [Final Extra] & Gv & after & Done & Resources & _).
  exists u, v. split; [lia|]. refine (conj Store (conj Release (conj Gv (conj Extra (conj Final _))))). exists after. now split.
Qed.

Theorem fair_collect_finish points program call run c sid conf actors tasks counts slots n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  is_call_cont (caller c) -> collector_private c -> run_addr c <> shared_addr c ->
  counts_addr c <> shared_addr c -> flag_addr c <> shared_addr c ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> shared_addr c) ->
  Zlength slots = Zlength actors -> outstanding slots = [] ->
  collect_boundary call run c slots (collector_data c sid conf actors tasks counts) n ->
  exists u v, (n <= u < v)%nat /\ action_at run u = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
    action_at run v = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
    children_returned call run c sid conf actors tasks (S v).
Proof.
  intros Linked Exec Fair Healthy Caller Private Run Prod Flag Text Size Empty Boundary.
  destruct (framed_collect_finish _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) (fun _ => True) Linked Exec Fair Healthy
    Caller Private Run Prod Flag Text Size Empty Boundary ltac:(split; intros; exact I) I (fun _ _ _ _ _ _ => I) I)
    as (u & v & Times & Mark & Release & _ & _ & Done).
  exists u,v. exact (conj Times (conj Mark (conj Release Done))).
Qed.
