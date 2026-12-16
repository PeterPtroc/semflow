From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import MainClight MainClose MainCloseEntry MainWait ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ProcessLinuxFile ProgramLink MainReapProducer ScalarArrayStore SharedStoreView
  TraceLockedEntry TraceRecordProof TraceRecordWrite WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Local Definition code := MainReapProducer.close_fun.
Local Definition flag_offset := nested_field_offset t_shared [StructField _closed].
Local Definition flag_lhs := Ederef (Ebinop Oadd
  (Efield (Ederef (Etempvar _t'5 (tptr t_shared)) t_shared) _closed (tarray tbool 2))
  (Etempvar _type tint) (tptr tbool)) tbool.
Local Definition flag_rhs := Econst_int Int.one tint.
Local Definition close_tail := match MainCloseEntry.close_body with
  | Ssequence _ tail => tail | _ => Sskip end.
Local Definition locked_regs run cfg typ sid :=
  PTree.set _t'1 (vint 0) (PTree.set _t'6 (Vint sid) (MainCloseEntry.close_temps run cfg typ)).
Local Definition with_shared run cfg typ sid b := PTree.set _t'5 (Vptr b Ptrofs.zero) (locked_regs run cfg typ sid).
Local Definition before_flag k run cfg typ sid b m :=
  State code (Sassign flag_lhs flag_rhs) (Kseq close_tail k) empty_env (with_shared run cfg typ sid b) m.
Definition after_close_flag k run cfg typ sid b m :=
  State code Sskip (Kseq close_tail k) empty_env (with_shared run cfg typ sid b) m.

Local Lemma linked_flag_offset :
  match ProgramLink.linked with Some program =>
    TraceRecordWrite.member_at (globalenv program) _Shared _closed flag_offset
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma eval_flag_lhs program te b typ m :
  ProgramLink.linked = Some program -> te ! _t'5 = Some (Vptr b Ptrofs.zero) ->
  te ! _type = Some (vint (TraceRecordProof.kind_code typ)) ->
  @Clight.eval_lvalue (globalenv program) empty_env te m flag_lhs b
    (Ptrofs.repr (flag_offset + TraceRecordProof.kind_code typ)) Full.
Proof.
  intros Linked Shared Kind. pose proof linked_flag_offset as Layout. rewrite Linked in Layout.
  unfold flag_lhs. apply eval_Ederef.
  eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.repr flag_offset)) (v2 := vint (TraceRecordProof.kind_code typ)).
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr flag_offset) (bf := Full).
    + change (Ptrofs.repr flag_offset) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr flag_offset)).
      eapply TraceRecordWrite.eval_member; [exact Layout | exact Shared].
    + apply deref_loc_reference. reflexivity.
  - now apply eval_Etempvar.
  - now destruct typ.
Qed.

Local Lemma linked_close_loads_shared program k jm run cfg typ sid b F :
  ProgramLink.linked = Some program ->
  (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_close_locked k (Vptr run Ptrofs.zero) cfg typ sid (m_dry jm))
    (before_flag k (Vptr run Ptrofs.zero) cfg typ sid b (m_dry jm)).
Proof.
  intros Linked Own. unfold at_close_locked, before_flag.
  do 2 (eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_seq | reflexivity] |]).
  eapply Relation_Operators.rt1n_trans; [split |].
  - eapply ClightLocal.step_set with (v := Vptr b Ptrofs.zero).
    eapply TraceLockedEntry.eval_run_shared with (run := run); [exact Linked | |].
    + unfold MainCloseEntry.close_temps. do 4 rewrite PTree.gso by discriminate. apply PTree.gss.
    + exact (TraceLockedEntry.read_shared_cell jm run b F Own).
  - reflexivity.
  - eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] |].
    apply rt1n_refl.
Qed.

Local Definition closed_a (typ a : bool) := if typ then a else true.
Local Definition closed_b (typ b : bool) := if typ then true else b.

Lemma close_flag_assignment program k run cfg typ sid b m after view next :
  ProgramLink.linked = Some program -> import_shared (Some view) m = Some m ->
  Mem.store Mbool m b (784 + TraceRecordProof.kind_code typ) (Vint Int.one) = Some after ->
  export_shared (Some view) after = Some (Some next) ->
  ordinary_view_step (globalenv program)
    (before_flag k (Vptr run Ptrofs.zero) cfg typ sid b m, Some view) E0
    (after_close_flag k (Vptr run Ptrofs.zero) cfg typ sid b after, Some next).
Proof.
  intros Linked Current Store Export. set (i := TraceRecordProof.kind_code typ).
  apply OrdinaryViewStep with (synchronized := m); [exact Current | |exact Export].
    eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.repr (flag_offset+i)) (bf := Full)
      (v2 := Vint Int.one) (v := Vint Int.one).
    - apply eval_flag_lhs; [exact Linked | apply PTree.gss |].
      unfold with_shared, locked_regs, MainCloseEntry.close_temps. do 3 rewrite PTree.gso by discriminate. apply PTree.gss.
    - constructor.
    - reflexivity.
    - eapply assign_loc_value with (chunk := Mbool); [reflexivity | destruct typ; exact Store].
Qed.

Theorem linked_close_sets_owned_flag program k jm view run cfg typ sid b ca cb F :
  let ptr := Vptr b Ptrofs.zero in
  let run_cell := TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b in
  ProgramLink.linked = Some program -> shared_block view = b ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (MainClose.flags_at ptr ca cb * (run_cell * F))%logic (m_phi jm) ->
  exists after next,
    Smallstep.star ordinary_view_step (globalenv program)
      (at_close_locked k (Vptr run Ptrofs.zero) cfg typ sid (m_dry jm), Some view) E0
      (after_close_flag k (Vptr run Ptrofs.zero) cfg typ sid b (m_dry after), Some next) /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = b /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    Mem.valid_block (m_dry after) (shared_block next) /\
    Mem.store Mbool (m_dry jm) b (784 + TraceRecordProof.kind_code typ) (Vint Int.one) = Some (m_dry after) /\
    (MainClose.flags_at ptr (closed_a typ ca) (closed_b typ cb) * (run_cell * F))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Block Current Owned.
  set (run_cell := TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b) in *.
  set (ptr := Vptr b Ptrofs.zero) in *.
  set (frame := (run_cell * F)%logic).
  assert (RunOwn : (run_cell * (MainClose.flags_at ptr ca cb * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  pose proof (linked_close_loads_shared program k jm run cfg typ sid b _ Linked RunOwn) as Read.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Read Current) as Prefix.
  set (arr := tarray tbool 2).
  set (path := [StructField _closed]).
  set (flags := [Val.of_bool ca; Val.of_bool cb]).
  set (base := Vptr b (Ptrofs.repr flag_offset)).
  assert (Field : field_compatible t_shared path ptr).
  { unfold MainClose.flags_at in Owned.
    pose proof (WritevMemory.from_frame jm _ _ frame (field_at_local_facts Tsh t_shared path flags ptr) Owned) as Facts.
    destruct Facts as (part & rest & _ & [Compatible _] & _). exact Compatible. }
  assert (FieldAddress : field_address t_shared path ptr = base).
  { rewrite field_compatible_field_address by exact Field. reflexivity. }
  assert (ArrOwn : (data_at Tsh arr flags base * frame)%logic (m_phi jm)).
  { unfold MainClose.flags_at in Owned. fold path flags in Owned. rewrite field_at_data_at, FieldAddress in Owned. exact Owned. }
  assert (Fit : field_compatible arr [] base) by exact (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ ArrOwn).
  set (i := TraceRecordProof.kind_code typ).
  assert (Range : 0 <= i < 2) by (unfold i, TraceRecordProof.kind_code; destruct typ; lia).
  assert (Cell : field_compatible arr [ArraySubsc i] base) by (apply field_compatible_cons; now split).
  assert (CellAddress : field_address arr [ArraySubsc i] base = Vptr b (Ptrofs.repr (flag_offset+i))).
  { rewrite field_compatible_field_address by exact Cell. destruct typ; reflexivity. }
  destruct (ScalarArrayStore.store_owned_array_cell jm tbool Mbool 2 flags base i (Vint Int.one) (Znth i flags) (Vint Int.one) frame
    Range eq_refl eq_refl ltac:(apply JMeq_refl) (JMeq_refl _) ltac:(vm_compute; auto) eq_refl ArrOwn)
    as (after & Store & Ghost & Updated).
  fold arr in Store. rewrite CellAddress in Store. cbn [Mem.storev] in Store.
  destruct (SharedStoreView.scalar_store_synchronizes_view view (m_dry jm) (m_dry jm) (m_dry after) Mbool b
    (Ptrofs.unsigned (Ptrofs.repr (flag_offset+i))) (Vint Int.one) Current Store) as (next & Export & Synced & Mapped & Size).
  assert (Step : ordinary_view_step (globalenv program)
    (before_flag k (Vptr run Ptrofs.zero) cfg typ sid b (m_dry jm), Some view) E0
    (after_close_flag k (Vptr run Ptrofs.zero) cfg typ sid b (m_dry after), Some next)).
  { eapply close_flag_assignment; [exact Linked|exact Current|destruct typ; exact Store|exact Export]. }
  exists after, next. split.
  { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Prefix | apply Smallstep.star_one, Step | reflexivity]. }
  split; [exact Synced |]. split; [congruence |]. split; [exact Size |]. split; [exact Ghost |].
  split.
  { assert (Valid : Mem.valid_block (m_dry jm) b).
    { eapply Mem.valid_access_valid_block with (chunk := Mbool).
      eapply Mem.valid_access_implies; [exact (Mem.store_valid_access_3 _ _ _ _ _ _ Store) | constructor]. }
    replace (shared_block next) with b by congruence.
    eapply Mem.store_valid_block_1; eassumption. }
  split; [destruct typ; exact Store|].
  unfold MainClose.flags_at. fold path. rewrite field_at_data_at, FieldAddress.
  assert (NewFlags : upd_Znth i flags (Vint Int.one) = [Val.of_bool (closed_a typ ca); Val.of_bool (closed_b typ cb)]).
  { now destruct typ. }
  rewrite <- NewFlags. exact Updated.
Qed.
