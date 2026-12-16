From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainChildCounts MainChildEntry MainReapFinish MainAbortCall ProcessCore ProcessSequential.
From SemFlow Require ClightLocal MainIpcReturn MainWait ProgramLink.
#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Ltac control mem synced tac := eapply Smallstep.star_left with (t1 := E0) (t2 := E0);
  [apply OrdinaryViewStep with (synchronized := mem);
    [exact synced | tac | exact (shared_snapshot_round_trip _ _ _ synced)] | | reflexivity].

Theorem abort_reaped_returns program k children producers status reaped te jm view ids counts code old F :
  ProgramLink.linked = Some program -> call_cont k = k -> te ! _all_reaped = Some (Vptr reaped Ptrofs.zero) ->
  children <> shared_block view -> producers <> shared_block view -> status <> shared_block view -> reaped <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (reaped_flag reaped old * (pid_table children ids *
    (producers_at producers counts * (data_at Tsh tint code (Vptr status Ptrofs.zero) * F)))) (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (Returnstate (Vint Int.one) (abort_cont k (child_env children producers status) te) (m_dry jm), Some view) E0
      (Returnstate (Vint Int.mone) k (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ app_pred (reaped_flag reaped true * F) (m_phi after).
Proof.
  intros Link Caller Loaded C P S R Sync Own.
  destruct (release_children_stack _ _ _ _ _ _ _ _ _ _ _ C P S R Sync Own)
    as (stored & after & Store & StoredView & Free & FinalView & _ & _ & Frame).
  pose proof MainReapFinish.linked_child_stack as Layout. rewrite Link in Layout.
  exists after. split; [|exact (conj FinalView Frame)].
  control (m_dry jm) Sync ltac:(apply ClightLocal.step_returnstate).
  control (m_dry jm) Sync ltac:(apply ClightLocal.step_skip_seq).
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| | ].
    eapply ClightLocal.step_assign with (loc := reaped) (ofs := Ptrofs.zero) (bf := Full)
      (v2 := Vint Int.one) (v := Vint Int.one).
    + apply eval_Ederef,eval_Etempvar. cbn [set_opttemp]. now rewrite PTree.gso by discriminate.
    + apply eval_Etempvar,PTree.gss.
    + reflexivity.
    + apply assign_loc_value with (chunk := Mbool); [reflexivity|exact Store].
    + exact (shared_snapshot_round_trip _ _ _ StoredView).
  - control (m_dry stored) StoredView ltac:(apply ClightLocal.step_skip_seq).
    eapply Smallstep.star_right with (t1 := E0) (t2 := E0); [apply Smallstep.star_refl| |reflexivity].
    apply OrdinaryViewStep with (synchronized := m_dry stored); [exact StoredView| |exact (shared_snapshot_round_trip _ _ _ FinalView)].
    cbn [with_mem]. replace (Returnstate (Vint Int.mone) k (m_dry after)) with
      (Returnstate (Vint Int.mone) (call_cont k) (m_dry after)) by now rewrite Caller.
    eapply ClightLocal.step_return_1 with (v := Vint Int.mone).
    + eapply eval_Eunop with (v1 := Vint Int.one); [constructor|reflexivity].
    + reflexivity.
    + now rewrite Layout.
Qed.
