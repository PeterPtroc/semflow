From SemFlow Require Import StartupWrites.
From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Errors Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ClightPrivateArray IpcCreateInit MainChildEntry MainClose MainIpcReturn.
From SemFlow Require ProgramLink ScalarArray WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Local Definition conf := MainClose.t_config.
Local Definition groups_type := tarray tuint 4.
Local Definition groups_path := [StructField _group_count].
Local Definition group_words pa pb ca cb := map MainClose.vint [pa; pb; ca; cb].
Definition producers_at p xs := data_at Tsh MainChildEntry.producer_counts_type xs (Vptr p Ptrofs.zero).
Definition after_count_setup := snd (IpcCreateInit.split_sequence 2 MainChildEntry.after_child_array).

Local Definition config_expr := Ederef (Etempvar _config (tptr conf)) conf.
Local Definition group_array := Efield config_expr _group_count groups_type.
Local Definition group_expr i := Ederef (Ebinop Oadd group_array (Econst_int (Int.repr i) tint) (tptr tuint)) tuint.
Local Definition save_group i id := Ssequence (Sset id (group_expr i))
  (Sassign (ClightPrivateArray.element tuint 2 _producers i) (Etempvar id tuint)).

Local Lemma source_count_setup :
  MainChildEntry.after_child_array = Ssequence (save_group 0 _t'29) (Ssequence (save_group 1 _t'28) after_count_setup).
Proof. reflexivity. Qed.

Local Definition group_offset (program : Clight.program) :=
  match PTree.get _Config (prog_comp_env program) with
  | Some co => Ctypes.field_offset (prog_comp_env program) _group_count (co_members co) = OK (4, Full)
  | None => False
  end.
Local Lemma linked_group_offset :
  match ProgramLink.linked with Some program => group_offset program | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma load_group jm cfg pa pb ca cb i v F :
  0 <= i < 2 -> v = Znth i (group_words pa pb ca cb) -> v <> Vundef ->
  app_pred (MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb * F) (m_phi jm) ->
  Mem.load Mint32 (m_dry jm) cfg (4 + 4 * i) = Some v.
Proof.
  intros Index Entry Defined Own. unfold MainClose.counts_at in Own.
  fold groups_path group_words in Own.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh conf groups_path
    (group_words pa pb ca cb) (Vptr cfg Ptrofs.zero)) Own) as Facts.
  destruct Facts as (part & rest & _ & [Field _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Own by exact Field.
  change (nested_field_type conf groups_path) with groups_type in Own.
  change (nested_field_offset conf groups_path) with 4 in Own.
  change (app_pred (data_at Tsh groups_type (group_words pa pb ca cb) (Vptr cfg (Ptrofs.repr 4)) * F) (m_phi jm)) in Own.
  unfold groups_type in Own.
  eapply ScalarArray.load_owned_array_cell with (t := tuint) (ofs := Ptrofs.repr 4) (n := 4)
      (xs := group_words pa pb ca cb) (R := F);
    try reflexivity; try assumption; try lia.
  - split; [reflexivity | exact I].
  - change (JMeq v (Znth i (group_words pa pb ca cb))). rewrite Entry. apply JMeq_refl.
Qed.

Local Lemma eval_group program ve te m cfg i v :
  ProgramLink.linked = Some program -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  0 <= i < 2 -> Mem.load Mint32 m cfg (4 + 4 * i) = Some v ->
  @Clight.eval_expr (globalenv program) ve te m (group_expr i) v.
Proof.
  intros Linked Config Index Load.
  pose proof linked_group_offset as Offset. rewrite Linked in Offset. unfold group_offset in Offset.
  destruct (PTree.get _Config (prog_comp_env program)) as [co|] eqn:Found; [|contradiction].
  unfold group_expr. eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.repr (4 + 4 * i)) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr cfg (Ptrofs.repr 4)) (v2 := Vint (Int.repr i)).
    + eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.repr 4) (bf := Full).
      * unfold group_array. change (Ptrofs.repr 4) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 4)).
        eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 4) (co := co);
          [|reflexivity | exact Found | exact Offset].
        unfold config_expr. eapply eval_Elvalue with (loc := cfg) (ofs := Ptrofs.zero) (bf := Full).
        -- apply eval_Ederef. now apply eval_Etempvar.
        -- apply deref_loc_copy. reflexivity.
      * apply deref_loc_reference. reflexivity.
    + constructor.
    + change (Some (Vptr cfg (Ptrofs.add (Ptrofs.repr 4) (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_ints (Int.repr i))))) =
        Some (Vptr cfg (Ptrofs.repr (4 + 4 * i)))).
      unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia. now rewrite ptrofs_mul_repr, ptrofs_add_repr.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity |].
    cbn [Mem.loadv]. rewrite Ptrofs.unsigned_repr by rep_lia. exact Load.
Qed.

Local Ltac next_view jm imported exported transition :=
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity];
  [eapply OrdinaryViewStep with (synchronized := m_dry jm); [exact imported | transition | exact exported] |].

Local Lemma copy_producer_count program k ve te jm producers cfg view i id tail xs v pa pb ca cb F :
  let groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb in
  ProgramLink.linked = Some program -> 0 <= i < 2 -> Vint v = Znth i (group_words pa pb ca cb) ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> ve ! _producers = Some (producers, MainChildEntry.producer_counts_type) ->
  producers <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (producers_at producers xs * (groups * F)) (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (State MainIpcReturn.linked_run_children (Ssequence (save_group i id) tail) k ve te (m_dry jm), Some view) E0
      (State MainIpcReturn.linked_run_children tail k ve (PTree.set id (Vint v) te) (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry after) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry after) /\
    writes_only [producers] (m_dry jm) (m_dry after) /\
    app_pred (producers_at producers (upd_Znth i xs (Vint v)) * (groups * F)) (m_phi after).
Proof.
  cbn zeta. intros Linked Index Entry Config Binding Private Imported Owned.
  set (groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb) in *.
  set (ge := globalenv program) in *.
  set (updated_temps := PTree.set id (Vint v) te).
  assert (app_pred (groups * (producers_at producers xs * F)) (m_phi jm)) as WithCounts.
  { rewrite <- sepcon_assoc, (sepcon_comm groups), sepcon_assoc. exact Owned. }
  pose proof (load_group jm cfg pa pb ca cb i (Vint v) _ Index Entry ltac:(discriminate) WithCounts) as Load.
  pose proof (eval_group program ve te (m_dry jm) cfg i (Vint v) Linked Config Index Load) as Eval.
  assert (ClightPrivateArray.assignment_value I32 Unsigned Mint32 ge ve updated_temps (Etempvar id tuint) (Vint v)) as RHS.
  { split; [exact I | split; [exact (decode_encode_val_general (Vint v) Mint32 Mint32) |]].
    intro m. exists (Vint v). split; [apply eval_Etempvar, PTree.gss | reflexivity]. }
  destruct (@ClightPrivateArray.private_store_cell MainWait.CompSpecs I32 Unsigned 2 _producers producers view Mint32
    ge MainIpcReturn.linked_run_children ve updated_temps ltac:(vm_compute; congruence) Binding Private eq_refl
    i jm xs _ _ (Kseq tail k) _ Index RHS Imported Owned) as (after & Store & Sync & Current).
  pose proof (shared_snapshot_round_trip _ _ _ Imported) as Export.
  pose proof (shared_snapshot_round_trip _ _ _ Sync) as ExportAfter.
  exists after. split; [|split; [exact Sync | exact Current]].
  unfold save_group. do 2 (next_view jm Imported Export ltac:(apply ClightLocal.step_seq)).
  next_view jm Imported Export ltac:(eapply ClightLocal.step_set; exact Eval).
  next_view jm Imported Export ltac:(apply ClightLocal.step_skip_seq).
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [exact Store | | reflexivity].
  apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry after);
    [exact Sync | apply ClightLocal.step_skip_seq | exact ExportAfter].
Qed.

Theorem run_children_initializes_producer_counts program k jm children producers status run cfg reaped view pa pb ca cb F :
  let ve := MainChildEntry.child_env children producers status in
  let te := MainChildEntry.child_temps run cfg reaped in
  let groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb in
  let code := MainIpcReturn.linked_run_children in
  ProgramLink.linked = Some program -> producers <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (MainChildEntry.producer_counts_uninit producers * (groups * F)) (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program) (State code MainChildEntry.after_child_array k ve te (m_dry jm), Some view) E0
      (State code after_count_setup k ve
        (PTree.set _t'28 (MainClose.vint pb) (PTree.set _t'29 (MainClose.vint pa) te)) (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry after) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry after) /\
    writes_only [producers] (m_dry jm) (m_dry after) /\
    app_pred (producers_at producers [MainClose.vint pa; MainClose.vint pb] * (groups * F)) (m_phi after).
Proof.
  cbn zeta. intros Linked Private Imported Owned.
  set (ve := MainChildEntry.child_env children producers status).
  set (te := MainChildEntry.child_temps run cfg reaped).
  assert (Config : te ! _config = Some (Vptr cfg Ptrofs.zero)) by reflexivity.
  assert (Bind : ve ! _producers = Some (producers, MainChildEntry.producer_counts_type)) by reflexivity.
  destruct (copy_producer_count program k ve te jm producers cfg view 0 _t'29
    (Ssequence (save_group 1 _t'28) after_count_setup) _ (Int.repr pa) pa pb ca cb F
    Linked ltac:(lia) eq_refl Config Bind Private Imported Owned) as (middle & First & Sync & Keep & FirstImage & FirstWrites & Frame).
  assert (NextConfig : (PTree.set _t'29 (Vint (Int.repr pa)) te) ! _config = Some (Vptr cfg Ptrofs.zero)).
  { now rewrite PTree.gso by discriminate. }
  destruct (copy_producer_count program k ve _ middle producers cfg view 1 _t'28 after_count_setup _ (Int.repr pb) pa pb ca cb F
    Linked ltac:(lia) eq_refl NextConfig Bind Private Sync Frame) as (after & Second & Ready & Later & LastImage & LastWrites & Current).
  exists after. split; [|exact (conj Ready (conj (fun x H => Later x (Keep x H)) (conj (ProductionConfigImage.image_join _ _ _ FirstImage LastImage)
      (conj (writes_join _ _ _ _ FirstWrites LastWrites) Current))))]. rewrite source_count_setup.
  eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact First | exact Second | reflexivity].
Qed.
