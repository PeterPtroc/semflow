From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import MainClight MainChildCounts MainChildEntry MainReapStart ProcessCore ProcessSequential ProcessSleep ProcessWritev.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack IpcMutexComposition MainIpcReturn MainWait ProcessLinuxFile
  ProcessPrivateStore ProcessStackView ProgramLink ScalarStore WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Local Definition child_stack children producers status :=
  [ConfigOwned.id_allocation children 128; ConfigOwned.id_allocation status 4; ConfigOwned.id_allocation producers 8].

Local Lemma linked_child_stack :
  match ProgramLink.linked with Some program => forall children producers status,
    blocks_of_env (globalenv program) (child_env children producers status) =
    map ConfigReadStack.stack_range (child_stack children producers status)
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma child_cells_own_stack children producers status ids counts code :
  (pid_table children ids * (data_at Tsh tint code (Vptr status Ptrofs.zero) * producers_at producers counts))%logic
    |-- ConfigOwned.owned (child_stack children producers status).
Proof.
  unfold pid_table, producers_at.
  change ((data_at Tsh children_type ids (Vptr children Ptrofs.zero) *
    (data_at Tsh tint code (Vptr status Ptrofs.zero) * (data_at Tsh producer_counts_type counts (Vptr producers Ptrofs.zero))))%logic
    |-- VST.msl.seplog.sepcon (memory_block Tsh 128 (Vptr children Ptrofs.zero))
      (VST.msl.seplog.sepcon (memory_block Tsh 4 (Vptr status Ptrofs.zero))
        (VST.msl.seplog.sepcon (memory_block Tsh 8 (Vptr producers Ptrofs.zero)) VST.msl.seplog.emp))).
  apply VST.msl.seplog.sepcon_derives.
  - exact (data_at_memory_block Tsh children_type ids (Vptr children Ptrofs.zero)).
  - apply VST.msl.seplog.sepcon_derives.
    + exact (data_at_memory_block Tsh tint code (Vptr status Ptrofs.zero)).
    + rewrite VST.msl.seplog.sepcon_emp.
      exact (data_at_memory_block Tsh producer_counts_type counts (Vptr producers Ptrofs.zero)).
Qed.

Definition reaped_flag reaped yes := data_at Tsh tbool (Val.of_bool yes) (Vptr reaped Ptrofs.zero).

Definition at_reap_finish k children producers status te m :=
  State MainIpcReturn.linked_run_children MainReapStart.collect_finish k (child_env children producers status) te m.

(* Both exits of run_children update the same caller flag and free the
   same three stack blocks, independently of the return code. *)
Lemma release_children_stack children producers status reaped jm view ids counts code old F :
  children <> shared_block view -> producers <> shared_block view -> status <> shared_block view -> reaped <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (reaped_flag reaped old * (pid_table children ids *
    (producers_at producers counts * (data_at Tsh tint code (Vptr status Ptrofs.zero) * F))))%logic (m_phi jm) ->
  exists stored after,
    Mem.store Mbool (m_dry jm) reaped (Ptrofs.unsigned Ptrofs.zero) (Vint Int.one) = Some (m_dry stored) /\
    import_shared (Some view) (m_dry stored) = Some (m_dry stored) /\
    Mem.free_list (m_dry stored) (map ConfigReadStack.stack_range (child_stack children producers status)) = Some (m_dry after) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\ Mem.nextblock (m_dry after) = Mem.nextblock (m_dry jm) /\
    app_pred (reaped_flag reaped true * F)%logic (m_phi after).
Proof.
  intros PrivateChild PrivateCounts PrivateStatus PrivateFlag Current Own.
  set (slots := child_stack children producers status).
  set (updating := (ConfigOwned.owned slots * F)%logic).
  assert (FlagOwn : app_pred (reaped_flag reaped old * updating)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    assert (Reordered : (reaped_flag reaped old * (pid_table children ids *
      (producers_at producers counts * (data_at Tsh tint code (Vptr status Ptrofs.zero) * F))))%logic
      |-- (reaped_flag reaped old * ((pid_table children ids * (data_at Tsh tint code (Vptr status Ptrofs.zero) *
        producers_at producers counts)) * F))%logic) by cancel.
    eapply VST.msl.seplog.derives_trans; [exact Reordered |].
    apply VST.msl.seplog.sepcon_derives; [apply VST.msl.seplog.derives_refl |].
    apply VST.msl.seplog.sepcon_derives; [apply child_cells_own_stack | apply VST.msl.seplog.derives_refl]. }
  destruct (ScalarStore.scalar_store jm tbool Mbool (Val.of_bool old) (Vint Int.one) (Vptr reaped Ptrofs.zero) updating
    (Val.of_bool old) (Vint Int.one) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) ltac:(vm_compute; auto) eq_refl FlagOwn)
    as (stored & Store & Ghost & Updated).
  assert (StoredView : import_shared (Some view) (m_dry stored) = Some (m_dry stored)) by
    (eapply ProcessPrivateStore.private_store_keeps_import; eassumption).
  set (frame := (reaped_flag reaped true * F)%logic).
  assert (StackOwn : app_pred (ConfigOwned.owned slots * frame)%logic (m_phi stored)).
  { eapply WritevMemory.use_derives; [|exact Updated]. unfold frame, reaped_flag, updating. cbn [Val.of_bool]. cancel. }
  destruct (ConfigReadStack.free_owned_stack slots stored frame ltac:(repeat constructor; cbn; lia) StackOwn)
    as (after & Free & FreeGhost & FreeBlocks & Frame).
  assert (PrivateRanges : Forall (fun range => fst (fst range) <> shared_block view) (map ConfigReadStack.stack_range slots))
    by (repeat constructor; assumption).
  pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ PrivateRanges Free StoredView) as FinalView.
  exists stored,after. refine (conj Store (conj StoredView (conj Free (conj FinalView _)))).
  split; [now rewrite FreeGhost,Ghost|]. split; [rewrite FreeBlocks; eapply Mem.nextblock_store; exact Store|exact Frame].
Qed.

Theorem linked_run_children_returns_success program k children producers status reaped te jm view ids counts code old F :
  ProgramLink.linked = Some program -> is_call_cont k -> te ! _all_reaped = Some (Vptr reaped Ptrofs.zero) ->
  children <> shared_block view -> producers <> shared_block view -> status <> shared_block view -> reaped <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (reaped_flag reaped old * (pid_table children ids *
    (producers_at producers counts * (data_at Tsh tint code (Vptr status Ptrofs.zero) * F))))%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (at_reap_finish k children producers status te (m_dry jm), Some view) E0
      (Returnstate (Vint Int.zero) k (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\ Mem.nextblock (m_dry after) = Mem.nextblock (m_dry jm) /\
    app_pred (reaped_flag reaped true * F)%logic (m_phi after).
Proof.
  intros Linked Caller Loaded PrivateChild PrivateCounts PrivateStatus PrivateFlag Current Own.
  destruct (release_children_stack _ _ _ _ _ _ _ _ _ _ _ PrivateChild PrivateCounts PrivateStatus PrivateFlag Current Own)
    as (stored & after & Store & StoredView & Free & FinalView & Result).
  pose proof linked_child_stack as Layout. rewrite Linked in Layout.
  assert (K : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  exists after. split.
  - unfold at_reap_finish.
    let finish := eval hnf in MainReapStart.collect_finish in
    change (Smallstep.star ordinary_view_step (globalenv program)
      (State MainIpcReturn.linked_run_children finish k (child_env children producers status) te (m_dry jm), Some view) E0
      (Returnstate (Vint Int.zero) k (m_dry after), Some view)).
    Ltac local_step mem synced tac := eapply Smallstep.star_left with (t1 := E0) (t2 := E0);
      [apply OrdinaryViewStep with (synchronized := mem);
        [exact synced | tac | exact (shared_snapshot_round_trip _ _ _ synced)] | | reflexivity].
    local_step (m_dry jm) Current ltac:(eapply ClightLocal.step_seq).
    eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity].
    + apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | |].
      * eapply ClightLocal.step_assign with (loc := reaped) (ofs := Ptrofs.zero) (bf := Full)
          (v2 := Vint Int.one) (v := Vint Int.one).
        -- apply eval_Ederef, eval_Etempvar. exact Loaded.
        -- constructor.
        -- reflexivity.
        -- apply assign_loc_value with (chunk := Mbool); [reflexivity | exact Store].
      * exact (shared_snapshot_round_trip _ _ _ StoredView).
    + local_step (m_dry stored) StoredView ltac:(eapply ClightLocal.step_skip_seq).
      local_step (m_dry stored) StoredView ltac:(eapply ClightLocal.step_seq).
      eapply Smallstep.star_right with (t1 := E0) (t2 := E0); [apply Smallstep.star_refl | | reflexivity].
      apply OrdinaryViewStep with (synchronized := m_dry stored); [exact StoredView | |].
      * cbn [with_mem].
        lazymatch goal with
        | |- ClightLocal.ordinary_step _ (State _ _ ?kont _ _ _) (Returnstate ?v k ?mem) =>
            assert (Call : call_cont kont = k) by exact K;
            replace (Returnstate v k mem) with (Returnstate v (call_cont kont) mem) by now rewrite Call
        end.
        eapply ClightLocal.step_return_1 with (v := Vint Int.zero).
        -- constructor.
        -- reflexivity.
        -- now rewrite Layout.
      * exact (shared_snapshot_round_trip _ _ _ FinalView).
  - exact (conj FinalView Result).
Qed.

Theorem scheduled_run_children_returns_success program w now sleeps out pid p k children producers status reaped te
    jm view ids counts code old F :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_reap_finish k children producers status te (m_dry jm)) ->
  te ! _all_reaped = Some (Vptr reaped Ptrofs.zero) -> mapping w = Some view ->
  children <> shared_block view -> producers <> shared_block view -> status <> shared_block view -> reaped <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (reaped_flag reaped old * (pid_table children ids *
    (producers_at producers counts * (data_at Tsh tint code (Vptr status Ptrofs.zero) * F))))%logic (m_phi jm) ->
  exists after,
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w pid p (Running (Returnstate (Vint Int.zero) k (m_dry after)))) now sleeps) out) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\ Mem.nextblock (m_dry after) = Mem.nextblock (m_dry jm) /\
    app_pred (reaped_flag reaped true * F)%logic (m_phi after).
Proof.
  intros Linked Idle Caller Found At Loaded Mapped PrivateChild PrivateCounts PrivateStatus PrivateFlag Current Own.
  destruct (linked_run_children_returns_success program k children producers status reaped te jm view ids counts code old F
    Linked Caller Loaded PrivateChild PrivateCounts PrivateStatus PrivateFlag Current Own)
    as (after & Path & Sync & Ghost & Blocks & Frame).
  exists after. split; [|exact (conj Sync (conj Ghost (conj Blocks Frame)))].
  eapply IpcMutexComposition.schedule_in_view; eassumption.
Qed.
