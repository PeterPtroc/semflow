From Coq Require Import Lia List Relation_Operators Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Errors Globalenvs Maps Memdata.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigInit ConfigActors ConfigDelaySearch ConfigHeapCalls ConfigOwned ConfigReadEndStep ConfigReadStart ConfigRecordDispatchStep
  ProcessCore ProductionExecution ProductionReaderDelay ProductionReaderSetup.
From SemFlow Require BufferGet ClightLocal ClightStackInit ConfigReadStack ConfigTask ConfigWords ProgramLink
  ProductionDiagnostics ScalarFieldStore ScalarStore WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition setup_actor_bump := Ssequence (Sset _t'3 delay_actor_count)
  (Sassign delay_actor_count (Ebinop Cop.Oadd (Etempvar _t'3 tulong) (Econst_int Int.one tint) tulong)).
Definition setup_actor_select := Ssequence setup_actor_bump
  (Sset _actor (Ebinop Cop.Oadd delay_actor_array (Etempvar _t'3 tulong) (tptr t_actor))).
Definition setup_actor_fields := match setup_actor_writes with Ssequence _ tail => tail | _ => Sskip end.
Definition setup_actor_temps b ofs i te :=
  PTree.set _actor (Vptr b (delay_actor_offset ofs i)) (PTree.set _t'3 (size_word i) te).

Theorem setup_actor_writes_generated : setup_actor_writes = Ssequence setup_actor_select setup_actor_fields.
Proof. reflexivity. Qed.

Local Lemma setup_actor_select_steps program ve te k m after b ofs i :
  let ge := Clight.globalenv program in
  let count_ofs := Ptrofs.add ofs (Ptrofs.repr 24) in
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) -> 0 <= i < 32 ->
  Mem.load Mint64 m b (Ptrofs.unsigned count_ofs) = Some (size_word i) ->
  Mem.store Mint64 m b (Ptrofs.unsigned count_ofs) (size_word (i + 1)) = Some after ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_actor_writes k ve te m)
    (Clight.State linked_setup setup_actor_fields k ve (setup_actor_temps b ofs i te) after).
Proof.
  cbn zeta. intros Linked Config Index Load Store.
  set (ge := Clight.globalenv program) in *.
  pose proof linked_delay_config_layout as Layout.
  rewrite Linked in Layout. unfold delay_config_layout in Layout. fold ge in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  destruct Layout as (Count & Array & Size).
  assert (CountAddress : forall temps,
    PTree.get _config temps = Some (Vptr b ofs) ->
    Clight.eval_lvalue ge ve temps m delay_actor_count b (Ptrofs.add ofs (Ptrofs.repr 24)) Full).
  { intros temps ConfigAt. unfold delay_actor_count.
    eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 24);
      [now apply ConfigDelaySearch.eval_struct_temp | reflexivity | exact Composite | exact Count]. }
  rewrite setup_actor_writes_generated. unfold setup_actor_select, setup_actor_bump, setup_actor_temps.
  do 3 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := size_word i) |].
  { eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 24)) (bf := Full).
    - now apply CountAddress.
    - eapply deref_loc_value with (chunk := Mint64); [reflexivity | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next.
  - eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 24)) (bf := Full)
      (v2 := size_word (i + 1)) (v := size_word (i + 1)).
    + apply CountAddress. now rewrite (@PTree.gso val _config _t'3) by discriminate.
    + eapply eval_Ebinop with (v1 := size_word i) (v2 := Vint Int.one).
      * apply eval_Etempvar, PTree.gss.
      * apply eval_Econst_int.
      * change (Some (Vlong (Int64.add (Int64.repr i) (Int64.repr 1))) = Some (Vlong (Int64.repr (i + 1)))).
        now rewrite add64_repr.
    + reflexivity.
    + eapply assign_loc_value with (chunk := Mint64); [reflexivity | exact Store].
  - eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [apply ClightLocal.step_set with (v := Vptr b (delay_actor_offset ofs i)) |].
    + eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.add ofs (Ptrofs.repr 40))) (v2 := size_word i).
      * unfold delay_actor_array. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 40)) (bf := Full).
        -- eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 40);
             [|reflexivity | exact Composite | exact Array].
           apply ConfigDelaySearch.eval_struct_temp. now rewrite (@PTree.gso val _config _t'3) by discriminate.
        -- apply deref_loc_reference. reflexivity.
      * apply eval_Etempvar, PTree.gss.
      * unfold delay_actor_offset. change (Some (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 40))
          (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge t_actor)) (Ptrofs.of_int64 (Int64.repr i))))) =
          Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr (40 + 20 * i))))).
        rewrite Size. unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
        now rewrite ptrofs_mul_repr, Ptrofs.add_assoc, ptrofs_add_repr.
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition setup_reserved_actor cfg capacity counts actors R :=
  let i := Zlength actors in
  (data_at Tsh t_actor vacant_actor (actor_address cfg i) *
   (capacity_field cfg capacity * counts_field counts cfg * actor_count (i + 1) cfg * actor_array actors cfg * vacant_actors (i + 1) cfg * R))%logic.

Theorem fair_reader_setup_reserves_actor points program call run ep opened log ids jm k ve te b ofs capacity counts actors R n :
  let cfg := Vptr b ofs in
  let i := Zlength actors in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  heap_matches ids jm -> 0 <= i < 32 -> PTree.get _config te = Some cfg ->
  (building cfg capacity counts actors * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_setup setup_actor_writes k ve te (m_dry jm)) ->
  exists j after,
    reader_number_current call run ep opened log ids j
      (Clight.State linked_setup setup_actor_fields k ve (setup_actor_temps b ofs i te) (m_dry after)) /\
    reader_number_segment run n [] j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ setup_reserved_actor cfg capacity counts actors R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Heap Index Config Owned Root.
  set (cfg := Vptr b ofs) in *.
  set (i := Zlength actors) in *.
  set (p := Vptr b (Ptrofs.add ofs (Ptrofs.repr 24))).
  set (F := (capacity_field cfg capacity * counts_field counts cfg * actor_array actors cfg * vacant_actors i cfg * R)%logic).
  assert (Cell : (actor_count i cfg * F)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold building, actor_table, F, i. cancel. }
  unfold actor_count in Cell.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_config [StructField _actor_count] _ _) Cell)
    as (part & rest & _ & [Fit _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Cell by exact Fit.
  change ((data_at Tsh tulong (size_word i) p * F)%logic (m_phi jm)) in Cell.
  pose proof (ScalarStore.load_owned_scalar jm tulong Mint64 p (size_word i) F (size_word i)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Cell) as Load.
  destruct (ScalarStore.scalar_store jm tulong Mint64 (size_word i) (size_word (i + 1)) p F
    (size_word i) (size_word (i + 1)) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I
    (decode_encode_val_general (size_word (i + 1)) Mint64 Mint64) Cell) as (after & Store & Ghost & Stored).
  pose proof (setup_actor_select_steps program ve te k (m_dry jm) (m_dry after) b ofs i Linked Config Index Load Store) as Steps.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n
    Linked Exec Fairly Steps Root) as (j & Final & Segment).
  exists j, after. refine (conj Final (conj Segment (conj _ (conj _ _)))).
  - unfold p in Store. cbn [Mem.storev] in Store. eapply image_scalar_store; [exact Store|constructor].
  - eapply ConfigReadStack.heap_matches_after_stack_free; [exact Heap | exact Ghost |].
    unfold p in Store. cbn [Mem.storev] in Store. erewrite Mem.nextblock_store by exact Store. reflexivity.
  - assert (Changed : (actor_count (i + 1) cfg * F)%logic (m_phi after)).
    { unfold actor_count. rewrite field_at_data_at, field_compatible_field_address by exact Fit. exact Stored. }
    eapply WritevMemory.use_derives; [|exact Changed]. unfold setup_reserved_actor, F.
    rewrite (vacant_head i cfg Index). unfold i. cancel.
Qed.

Definition setup_name_path i := ArraySubsc i :: name_path.
Definition setup_type_path := [StructField _type].
Definition setup_role_path := [StructField _produces].

Local Lemma setup_byte_store jm b ofs i (contents : reptype t_actor) x R :
  0 <= i < 4 -> (data_at Tsh t_actor contents (Vptr b ofs) * R)%logic (m_phi jm) ->
  exists after,
    Mem.store Mint8unsigned (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr i))) (Vubyte x) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (data_at Tsh t_actor (upd_reptype t_actor (setup_name_path i) contents (Vubyte x)) (Vptr b ofs) * R)%logic (m_phi after).
Proof.
  intros Index Owned.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Fit.
  assert (Field : field_compatible t_actor (setup_name_path i) (Vptr b ofs)).
  { unfold setup_name_path. apply (proj2 (field_compatible_cons _ _ _ _)). split; [exact Index |].
    unfold name_path. apply (proj2 (field_compatible_cons _ _ [] _)). split; [vm_compute; intuition congruence | exact Fit]. }
  pose proof (Byte.unsigned_range_2 x) as Range.
  change (0 <= Byte.unsigned x <= 255) in Range.
  assert (Typed : tc_val tuchar (Vubyte x)).
  { change (Int.unsigned (Int.repr (Byte.unsigned x)) <= 255).
    rewrite Int.unsigned_repr by rep_lia. lia. }
  assert (Enc : decode_val Mint8unsigned (encode_val Mint8unsigned (Vubyte x)) = Vubyte x).
  { transitivity (Val.load_result Mint8unsigned (Vubyte x)).
    - eapply decode_encode_val_similar; [reflexivity | reflexivity | apply decode_encode_val_general].
    - change (Vint (Int.zero_ext 8 (Int.repr (Byte.unsigned x))) = Vubyte x).
      rewrite zero_ext_inrange by (rewrite Int.unsigned_repr by rep_lia; change (two_p 8 - 1) with 255; lia).
      reflexivity. }
  destruct (ScalarFieldStore.store_owned_scalar_field jm t_actor (setup_name_path i) Mint8unsigned contents
    (Vubyte x) (Vubyte x) (Vptr b ofs) R Field eq_refl eq_refl (JMeq_refl _) Typed Enc Owned)
    as (after & Store & Ghost & Post).
  exists after. refine (conj _ (conj Ghost Post)).
  rewrite field_compatible_field_address in Store by exact Field.
  change (nested_field_offset t_actor (setup_name_path i)) with (0 + 1 * i) in Store.
  replace (0 + 1 * i) with i in Store by lia. exact Store.
Qed.

Definition setup_initialized_cells r s ordinal lane produces : reptype t_actor :=
  ([Vubyte r; Vubyte s; Vubyte (Byte.repr (48 + ordinal)); Vubyte Byte.zero],
   (ConfigTask.vord lane, (Val.of_bool produces, (ConfigTask.vord 0, ConfigTask.vord 0)))).

(* The initializer owns one vacant slot, so the scalar bridge keeps the
   caller frame and the zero delay fields through each ordinary store. *)
Local Lemma setup_actor_owned_stores jm b ofs r s ordinal lane produces R :
  (data_at Tsh t_actor vacant_actor (Vptr b ofs) * R)%logic (m_phi jm) ->
  exists m1 m2 m3 m4 m5 after,
    Mem.store Mint8unsigned (m_dry jm) b (Ptrofs.unsigned ofs) (Vubyte r) = Some (m_dry m1) /\
    Mem.store Mint8unsigned (m_dry m1) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 1))) (Vubyte s) = Some (m_dry m2) /\
    Mem.store Mint8unsigned (m_dry m2) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 2)))
      (Vubyte (Byte.repr (48 + ordinal))) = Some (m_dry m3) /\
    Mem.store Mint8unsigned (m_dry m3) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 3))) (Vubyte Byte.zero) = Some (m_dry m4) /\
    Mem.store Mint32 (m_dry m4) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) (ConfigTask.vord lane) = Some (m_dry m5) /\
    Mem.store Mbool (m_dry m5) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) (Val.of_bool produces) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (data_at Tsh t_actor (upd_reptype t_actor (setup_name_path 0) vacant_actor (Vubyte r)) (Vptr b ofs) * R)%logic (m_phi m1) /\
    (data_at Tsh t_actor (setup_initialized_cells r s ordinal lane produces) (Vptr b ofs) * R)%logic (m_phi after).
Proof.
  intro Owned.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Fit.
  assert (TypeFit : field_compatible t_actor setup_type_path (Vptr b ofs)).
  { unfold setup_type_path. apply (proj2 (field_compatible_cons _ _ [] _)).
    split; [vm_compute; intuition congruence | exact Fit]. }
  assert (RoleFit : field_compatible t_actor setup_role_path (Vptr b ofs)).
  { unfold setup_role_path. apply (proj2 (field_compatible_cons _ _ [] _)).
    split; [vm_compute; intuition congruence | exact Fit]. }
  destruct (setup_byte_store jm b ofs 0 vacant_actor r R ltac:(lia) Owned) as (m1 & S0 & G0 & O1).
  destruct (setup_byte_store m1 b ofs 1 _ s R ltac:(lia) O1) as (m2 & S1 & G1 & O2).
  destruct (setup_byte_store m2 b ofs 2 _ (Byte.repr (48 + ordinal)) R ltac:(lia) O2) as (m3 & S2 & G2 & O3).
  destruct (setup_byte_store m3 b ofs 3 _ Byte.zero R ltac:(lia) O3) as (m4 & S3 & G3 & O4).
  destruct (@ScalarFieldStore.store_owned_scalar_field ConfigWords.CompSpecs m4 t_actor setup_type_path Mint32 _
    (ConfigTask.vord lane) (ConfigTask.vord lane) (Vptr b ofs) R TypeFit eq_refl eq_refl (JMeq_refl _) I
    (decode_encode_val_general (ConfigTask.vord lane) Mint32 Mint32) O4) as (m5 & S4 & G4 & O5).
  destruct (@ScalarFieldStore.store_owned_scalar_field ConfigWords.CompSpecs m5 t_actor setup_role_path Mbool _
    (Val.of_bool produces) (Val.of_bool produces) (Vptr b ofs) R RoleFit eq_refl eq_refl (JMeq_refl _)
    ltac:(destruct produces; vm_compute; auto) ltac:(destruct produces; reflexivity) O5) as (after & S5 & G5 & Post).
  change (Ptrofs.repr 0) with Ptrofs.zero in S0. rewrite (Ptrofs.add_zero ofs) in S0.
  rewrite field_compatible_field_address in S4, S5 by assumption.
  change (nested_field_offset t_actor setup_type_path) with 4 in S4.
  change (nested_field_offset t_actor setup_role_path) with 8 in S5.
  exists m1, m2, m3, m4, m5, after. refine (conj S0 (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 _)))))).
  split; [congruence | exact (conj O1 Post)].
Qed.

Local Lemma setup_literal_load jm b xs g value R :
  0 <= g < 5 -> Zlength xs = 5 -> Znth g xs = Vubyte value ->
  (data_at Ers (tarray tuchar 5) xs (Vptr b Ptrofs.zero) * R)%logic (m_phi jm) ->
  Mem.load Mint8unsigned (m_dry jm) b g = Some (Vubyte value).
Proof.
  intros Index Len Entry Own.
  set (arr := tarray tuchar 5).
  set (ptr := Vptr b Ptrofs.zero).
  set (p := field_address arr [ArraySubsc g] ptr).
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  assert (Field : field_compatible arr [ArraySubsc g] ptr).
  { apply (proj2 (field_compatible_cons _ _ [] _)). exact (conj Index Fit). }
  assert (Address : p = Vptr b (Ptrofs.repr g)).
  { unfold p. rewrite field_compatible_field_address by exact Field.
    change (nested_field_offset arr [ArraySubsc g]) with (1 * g).
    unfold ptr. rewrite Z.mul_1_l. cbn [offset_val]. apply f_equal. apply Ptrofs.add_zero_l. }
  assert (Focused : (data_at Ers tuchar (Vubyte value) p * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. fold arr ptr.
    sep_apply (SingletonHole.array_with_hole_intro Ers tuchar g 5 xs ptr Index).
    fold arr p.
    match goal with
    | |- context [@Znth ?T ?default g xs] =>
      assert (@Znth T default g xs = Vubyte value) as Value
        by (transitivity (Znth g xs); [apply BufferGet.Znth_defaults_agree; change (0 <= g < Zlength xs); lia | exact Entry]); rewrite Value
    end.
    cancel. }
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Focused) as ValueFit.
  assert (Readable : (mapsto Ers tuchar p (Vubyte value) * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Focused].
    rewrite (mapsto_data_at' Ers tuchar (Vubyte value) (Vubyte value) p eq_refl eq_refl ValueFit (JMeq_refl _)).
    apply VST.msl.seplog.derives_refl. }
  rewrite Address in Readable.
  pose proof (WritevMemory.readable_mapsto_load jm Ers tuchar Mint8unsigned b (Ptrofs.repr g) (Vubyte value)
    readable_Ers eq_refl eq_refl ltac:(discriminate) Readable) as Read.
  now rewrite Ptrofs.unsigned_repr in Read by rep_lia.
Qed.

Definition setup_actor_member field ty :=
  Efield (Ederef (Etempvar _actor (tptr t_actor)) t_actor) field ty.
Definition setup_name_cell i := Ederef (Ebinop Cop.Oadd (setup_actor_member _name (tarray tuchar 4))
  (Econst_int (Int.repr i) tint) (tptr tuchar)) tuchar.
Definition setup_global_name label := Ederef (Ebinop Cop.Oadd (Evar (config_global label) (tarray tuchar 5))
  (Etempvar _group tulong) (tptr tuchar)) tuchar.
Definition setup_copy_name label temp i := Ssequence (Sset temp (setup_global_name label))
  (Sassign (setup_name_cell i) (Etempvar temp tuchar)).
Definition setup_ordinal_char := Ecast (Ebinop Cop.Oadd (Econst_int (Int.repr 48) tint) (Etempvar _i tint) tint) tuchar.
Definition setup_even_group := Ebinop Cop.Oeq
  (Ebinop Cop.Omod (Etempvar _group tulong) (Econst_int (Int.repr 2) tint) tulong) (Econst_int Int.zero tint) tint.
Definition setup_choose_type := Sifthenelse setup_even_group
  (Sset _t'4 (Ecast (Econst_int Int.zero tint) tint)) (Sset _t'4 (Ecast (Econst_int Int.one tint) tint)).
Definition setup_set_type := Ssequence setup_choose_type (Sassign (setup_actor_member _type tint) (Etempvar _t'4 tint)).
Definition setup_produces := Ebinop Cop.Olt (Etempvar _group tulong) (Econst_int (Int.repr 2) tint) tint.
Definition setup_set_role := Sassign (setup_actor_member _produces tbool) setup_produces.

Theorem setup_actor_fields_generated : setup_actor_fields =
  Ssequence (setup_copy_name _roles _t'6 0)
    (Ssequence (setup_copy_name _types _t'5 1)
      (Ssequence (Sassign (setup_name_cell 2) setup_ordinal_char)
        (Ssequence (Sassign (setup_name_cell 3) (Econst_int Int.zero tint))
          (Ssequence setup_set_type setup_set_role)))).
Proof. reflexivity. Qed.

Definition setup_actor_layout (ge : Clight.genv) :=
  match PTree.get _Actor (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _name (co_members co) = OK (0, Full) /\
               Ctypes.field_offset ge _type (co_members co) = OK (4, Full) /\
               Ctypes.field_offset ge _produces (co_members co) = OK (8, Full)
  | None => False
  end.

Theorem linked_setup_actor_layout :
  match ProgramLink.linked with Some program => setup_actor_layout (Clight.globalenv program) | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Lemma eval_setup_member ge ve te m b ofs field ty delta :
  (exists co, PTree.get _Actor (genv_cenv ge) = Some co /\
    Ctypes.field_offset ge field (co_members co) = OK (delta, Full)) ->
  PTree.get _actor te = Some (Vptr b ofs) ->
  Clight.eval_lvalue ge ve te m (setup_actor_member field ty) b (Ptrofs.add ofs (Ptrofs.repr delta)) Full.
Proof.
  intros (co & Composite & Offset) Actor. unfold setup_actor_member.
  eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := delta);
    [now apply ConfigDelaySearch.eval_struct_temp | reflexivity | exact Composite | exact Offset].
Qed.

Local Lemma eval_setup_name_cell ge ve te m b ofs i :
  setup_actor_layout ge -> PTree.get _actor te = Some (Vptr b ofs) -> 0 <= i < 4 ->
  Clight.eval_lvalue ge ve te m (setup_name_cell i) b (Ptrofs.add ofs (Ptrofs.repr i)) Full.
Proof.
  intros Layout Actor Index. unfold setup_actor_layout in Layout.
  destruct (PTree.get _Actor (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  unfold setup_name_cell. apply eval_Ederef.
  eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.add ofs (Ptrofs.repr 0))) (v2 := Vint (Int.repr i)).
  - eapply eval_Elvalue with (bf := Full); [|apply deref_loc_reference; reflexivity].
    eapply eval_setup_member; [exists co; exact (conj Composite (proj1 Layout)) | exact Actor].
  - apply eval_Econst_int.
  - change (Some (Vptr b (Ptrofs.add (Ptrofs.add ofs Ptrofs.zero)
        (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_ints (Int.repr i))))) = Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr i)))).
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia.
    now rewrite (Ptrofs.add_zero ofs), ptrofs_mul_repr, Z.mul_1_l.
Qed.

Local Lemma eval_setup_global_name (ge : Clight.genv) ve te m label b g x :
  Genv.find_symbol ge (config_global label) = Some b -> PTree.get (config_global label) ve = None ->
  PTree.get _group te = Some (size_word g) -> 0 <= g < 4 -> Mem.load Mint8unsigned m b g = Some (Vubyte x) ->
  Clight.eval_expr ge ve te m (setup_global_name label) (Vubyte x).
Proof.
  intros Symbol Global Group Index Load. unfold setup_global_name.
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr g) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b Ptrofs.zero) (v2 := size_word g).
    + eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
      * now apply eval_Evar_global.
      * apply deref_loc_reference. reflexivity.
    + now apply eval_Etempvar.
    + change (Some (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_int64 (Int64.repr g))))) =
        Some (Vptr b (Ptrofs.repr g))).
      unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
      now rewrite ptrofs_mul_repr, Z.mul_1_l, Ptrofs.add_zero_l.
  - eapply deref_loc_value with (chunk := Mint8unsigned); [reflexivity |].
    change (Mem.load Mint8unsigned m b (Ptrofs.unsigned (Ptrofs.repr g)) = Some (Vubyte x)).
    now rewrite Ptrofs.unsigned_repr by rep_lia.
Qed.

Local Lemma setup_uchar_cast m x : Cop.sem_cast (Vubyte x) tuchar tuchar m = Some (Vubyte x).
Proof.
  pose proof (Byte.unsigned_range_2 x) as Range. change (0 <= Byte.unsigned x <= 255) in Range.
  change (Some (Vint (Int.zero_ext 8 (Int.repr (Byte.unsigned x)))) = Some (Vubyte x)).
  rewrite zero_ext_inrange by (rewrite Int.unsigned_repr by rep_lia; change (two_p 8 - 1) with 255; lia).
  reflexivity.
Qed.

Local Lemma setup_copy_name_steps ge ve te k m after label tag b ofs g x temp i :
  setup_actor_layout ge -> Genv.find_symbol ge (config_global label) = Some tag -> PTree.get (config_global label) ve = None ->
  PTree.get _group te = Some (size_word g) -> 0 <= g < 4 -> Mem.load Mint8unsigned m tag g = Some (Vubyte x) ->
  PTree.get _actor te = Some (Vptr b ofs) -> temp <> _actor -> 0 <= i < 4 ->
  Mem.store Mint8unsigned m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr i))) (Vubyte x) = Some after ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup (setup_copy_name label temp i) k ve te m)
    (Clight.State linked_setup Sskip k ve (PTree.set temp (Vubyte x) te) after).
Proof.
  intros Layout Symbol Global Group Index Load Actor Temp ByteIndex Store.
  unfold setup_copy_name. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := Vubyte x); eapply eval_setup_global_name; eassumption |].
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [|apply done].
  eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr i)) (bf := Full)
    (v2 := Vubyte x) (v := Vubyte x).
  - eapply eval_setup_name_cell; [exact Layout | rewrite PTree.gso by congruence; exact Actor | exact ByteIndex].
  - apply eval_Etempvar, PTree.gss.
  - apply setup_uchar_cast.
  - eapply assign_loc_value with (chunk := Mint8unsigned); [reflexivity | exact Store].
Qed.

Local Lemma eval_setup_ordinal ge ve te m ordinal :
  1 <= ordinal <= 8 -> PTree.get _i te = Some (ConfigTask.vord ordinal) ->
  Clight.eval_expr ge ve te m setup_ordinal_char (Vubyte (Byte.repr (48 + ordinal))).
Proof.
  intros Index Ordinal. unfold setup_ordinal_char.
  eapply eval_Ecast with (v1 := ConfigTask.vord (48 + ordinal)).
  - eapply eval_Ebinop with (v1 := Vint (Int.repr 48)) (v2 := ConfigTask.vord ordinal).
    + apply eval_Econst_int.
    + now apply eval_Etempvar.
    + change (Some (Vint (Int.add (Int.repr 48) (Int.repr ordinal))) = Some (Vint (Int.repr (48 + ordinal)))).
      now rewrite add_repr.
  - change (Some (Vint (Int.zero_ext 8 (Int.repr (48 + ordinal)))) = Some (Vubyte (Byte.repr (48 + ordinal)))).
    rewrite zero_ext_inrange by (rewrite Int.unsigned_repr by rep_lia; change (two_p 8 - 1) with 255; lia).
    change (Some (Vint (Int.repr (48 + ordinal))) = Some (Vint (Int.repr (Byte.unsigned (Byte.repr (48 + ordinal)))))).
    now rewrite Byte.unsigned_repr by (change Byte.max_unsigned with 255; lia).
Qed.

Local Lemma eval_setup_even ge ve te m g :
  0 <= g < 4 -> PTree.get _group te = Some (size_word g) ->
  Clight.eval_expr ge ve te m setup_even_group (Val.of_bool (Z.even g)).
Proof.
  intros Index Group. unfold setup_even_group.
  eapply eval_Ebinop with (v1 := size_word (g mod 2)) (v2 := Vint Int.zero).
  - eapply eval_Ebinop with (v1 := size_word g) (v2 := Vint (Int.repr 2)).
    + now apply eval_Etempvar.
    + apply eval_Econst_int.
    + destruct (group_indices g Index) as [-> | [-> | [-> | ->]]]; reflexivity.
  - apply eval_Econst_int.
  - destruct (group_indices g Index) as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.

Local Lemma eval_setup_produces ge ve te m g :
  0 <= g < 4 -> PTree.get _group te = Some (size_word g) ->
  Clight.eval_expr ge ve te m setup_produces (Val.of_bool (g <? 2)).
Proof.
  intros Index Group. unfold setup_produces.
  eapply eval_Ebinop with (v1 := size_word g) (v2 := Vint (Int.repr 2)).
  - now apply eval_Etempvar.
  - apply eval_Econst_int.
  - destruct (group_indices g Index) as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.

Definition setup_written_temps g r s te := PTree.set _t'4 (ConfigTask.vord (ConfigTask.lane_index (group_kind g)))
  (PTree.set _t'5 (Vubyte s) (PTree.set _t'6 (Vubyte r) te)).

Local Lemma setup_selects_type ge ve te k m g :
  0 <= g < 4 -> PTree.get _group te = Some (size_word g) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_choose_type k ve te m)
    (Clight.State linked_setup Sskip k ve (PTree.set _t'4 (ConfigTask.vord (ConfigTask.lane_index (group_kind g))) te) m).
Proof.
  intros Index Group. unfold setup_choose_type.
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Z.even g) (v1 := Val.of_bool (Z.even g)).
    + now apply eval_setup_even.
    + destruct (Z.even g); reflexivity.
  - unfold group_kind. destruct (Z.even g).
    + eapply next; [apply ClightLocal.step_set, eval_Ecast with (v1 := Vint Int.zero); [apply eval_Econst_int | reflexivity] | apply done].
    + eapply next; [apply ClightLocal.step_set, eval_Ecast with (v1 := Vint Int.one); [apply eval_Econst_int | reflexivity] | apply done].
Qed.

Local Lemma setup_actor_fields_steps (ge : Clight.genv) ve te k m m1 m2 m3 m4 m5 after
    b ofs role_block kind_block g ordinal r s :
  let lane := ConfigTask.lane_index (group_kind g) in
  let produces := g <? 2 in
  setup_actor_layout ge ->
  Genv.find_symbol ge (config_global _roles) = Some role_block -> Genv.find_symbol ge (config_global _types) = Some kind_block ->
  PTree.get (config_global _roles) ve = None -> PTree.get (config_global _types) ve = None ->
  PTree.get _group te = Some (size_word g) -> PTree.get _i te = Some (ConfigTask.vord ordinal) ->
  PTree.get _actor te = Some (Vptr b ofs) -> 0 <= g < 4 -> 1 <= ordinal <= 8 ->
  Mem.load Mint8unsigned m role_block g = Some (Vubyte r) -> Mem.load Mint8unsigned m1 kind_block g = Some (Vubyte s) ->
  Mem.store Mint8unsigned m b (Ptrofs.unsigned ofs) (Vubyte r) = Some m1 ->
  Mem.store Mint8unsigned m1 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 1))) (Vubyte s) = Some m2 ->
  Mem.store Mint8unsigned m2 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 2))) (Vubyte (Byte.repr (48 + ordinal))) = Some m3 ->
  Mem.store Mint8unsigned m3 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 3))) (Vubyte Byte.zero) = Some m4 ->
  Mem.store Mint32 m4 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 4))) (ConfigTask.vord lane) = Some m5 ->
  Mem.store Mbool m5 b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) (Val.of_bool produces) = Some after ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_actor_fields k ve te m)
    (Clight.State linked_setup Sskip k ve (setup_written_temps g r s te) after).
Proof.
  cbn zeta. intros Layout Role Kind RoleLocal KindLocal Group Ordinal Actor Index OrdinalRange
    ReadRole ReadKind StoreRole StoreKind StoreOrdinal StoreNul StoreType StoreProduces.
  set (tr := PTree.set _t'6 (Vubyte r) te).
  set (ts := PTree.set _t'5 (Vubyte s) tr).
  set (tf := setup_written_temps g r s te).
  assert (RoleStore : Mem.store Mint8unsigned m b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 0))) (Vubyte r) = Some m1).
  { change (Ptrofs.repr 0) with Ptrofs.zero. now rewrite (Ptrofs.add_zero ofs). }
  assert (GroupR : PTree.get _group tr = Some (size_word g))
    by (unfold tr; now rewrite (@PTree.gso val _group _t'6) by discriminate).
  assert (ActorR : PTree.get _actor tr = Some (Vptr b ofs))
    by (unfold tr; now rewrite (@PTree.gso val _actor _t'6) by discriminate).
  assert (GroupS : PTree.get _group ts = Some (size_word g))
    by (unfold ts; now rewrite (@PTree.gso val _group _t'5) by discriminate).
  assert (ActorS : PTree.get _actor ts = Some (Vptr b ofs))
    by (unfold ts; now rewrite (@PTree.gso val _actor _t'5) by discriminate).
  assert (ActorF : PTree.get _actor tf = Some (Vptr b ofs)).
  { change (PTree.get _actor (PTree.set _t'4 (ConfigTask.vord (ConfigTask.lane_index (group_kind g))) ts) = Some (Vptr b ofs)).
    now rewrite (@PTree.gso val _actor _t'4) by discriminate. }
  assert (GroupF : PTree.get _group tf = Some (size_word g)).
  { change (PTree.get _group (PTree.set _t'4 (ConfigTask.vord (ConfigTask.lane_index (group_kind g))) ts) = Some (size_word g)).
    now rewrite (@PTree.gso val _group _t'4) by discriminate. }
  rewrite setup_actor_fields_generated. eapply next; [apply ClightLocal.step_seq |].
  eapply ConfigDelaySearch.delay_steps_append.
  { eapply setup_copy_name_steps with (tag := role_block) (g := g) (b := b) (ofs := ofs) (x := r) (after := m1);
      try eassumption; [discriminate | lia]. }
  fold tr. eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply ConfigDelaySearch.delay_steps_append.
  { eapply setup_copy_name_steps with (tag := kind_block) (g := g) (b := b) (ofs := ofs) (x := s) (after := m2);
      try eassumption; [discriminate | lia]. }
  fold ts. eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply next.
  - eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 2)) (bf := Full)
        (v2 := Vubyte (Byte.repr (48 + ordinal))) (v := Vubyte (Byte.repr (48 + ordinal))).
    + apply eval_setup_name_cell; [exact Layout | exact ActorS | lia].
    + apply eval_setup_ordinal; [exact OrdinalRange |].
      unfold ts, tr. now rewrite (@PTree.gso val _i _t'5), (@PTree.gso val _i _t'6) by discriminate.
    + apply setup_uchar_cast.
    + eapply assign_loc_value with (chunk := Mint8unsigned); [reflexivity | exact StoreOrdinal].
  - eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
    eapply next.
    + eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 3)) (bf := Full)
          (v2 := Vint Int.zero) (v := Vubyte Byte.zero).
      * apply eval_setup_name_cell; [exact Layout | exact ActorS | lia].
      * apply eval_Econst_int.
      * reflexivity.
      * eapply assign_loc_value with (chunk := Mint8unsigned); [reflexivity | exact StoreNul].
    + eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
      unfold setup_set_type. eapply next; [apply ClightLocal.step_seq |].
      eapply ConfigDelaySearch.delay_steps_append; [exact (setup_selects_type ge ve ts _ m4 g Index GroupS) |].
      fold tf. eapply next; [apply ClightLocal.step_skip_seq |].
      unfold setup_actor_layout in Layout.
      destruct (PTree.get _Actor (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
      destruct Layout as (_ & TypeOffset & RoleOffset). eapply next.
      * eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 4)) (bf := Full)
          (v2 := ConfigTask.vord (ConfigTask.lane_index (group_kind g))) (v := ConfigTask.vord (ConfigTask.lane_index (group_kind g))).
        -- eapply eval_setup_member; [exists co; exact (conj Composite TypeOffset) | exact ActorF].
        -- apply eval_Etempvar, PTree.gss.
        -- reflexivity.
        -- eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact StoreType].
      * eapply next; [apply ClightLocal.step_skip_seq |]. unfold setup_set_role.
        eapply next; [|apply done].
        eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 8)) (bf := Full)
            (v2 := Val.of_bool (g <? 2)) (v := Val.of_bool (g <? 2)).
        -- eapply eval_setup_member; [exists co; exact (conj Composite RoleOffset) | exact ActorF].
        -- now apply eval_setup_produces.
        -- destruct (g <? 2); reflexivity.
        -- eapply assign_loc_value with (chunk := Mbool); [reflexivity | exact StoreProduces].
Qed.

Definition setup_role_byte g := Znth g (ConfigWords.bytes "PPCC"%string ++ [Byte.zero]).
Definition setup_kind_byte g := Znth g (ConfigWords.bytes "ABAB"%string ++ [Byte.zero]).

Local Lemma setup_literal_entries g : 0 <= g < 4 ->
  Znth g role_chars = Vubyte (setup_role_byte g) /\ Znth g kind_chars = Vubyte (setup_kind_byte g).
Proof.
  intro Group. unfold role_chars, kind_chars, setup_role_byte, setup_kind_byte.
  split; rewrite Znth_map by (change (0 <= g < 5); lia); reflexivity.
Qed.

Theorem fair_reader_setup_initializes_actor points program call run ep opened log ids jm k te cap cnt b ofs capacity counts
    actors gv g ordinal R n :
  let cfg := Vptr b ofs in
  let ve := setup_env cap cnt in
  let actor := new_actor g ordinal in
  let index := Zlength actors in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  heap_matches ids jm -> 0 <= index < 32 -> 0 <= g < 4 -> 1 <= ordinal <= 8 ->
  return_address_matches (Clight.globalenv program) gv _roles -> return_address_matches (Clight.globalenv program) gv _types ->
  PTree.get _group te = Some (size_word g) -> PTree.get _i te = Some (ConfigTask.vord ordinal) ->
  PTree.get _actor te = Some (Vptr b (delay_actor_offset ofs index)) ->
  setup_reserved_actor cfg capacity counts actors (setup_literals gv * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_setup setup_actor_fields k ve te (m_dry jm)) ->
  exists j after,
    reader_number_current call run ep opened log ids j
      (Clight.State linked_setup Sskip k ve (setup_written_temps g (setup_role_byte g) (setup_kind_byte g) te) (m_dry after)) /\
    reader_number_segment run n [] j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\
    (building cfg capacity counts (actors ++ [actor]) * setup_literals gv * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Heap Index Group Ordinal (rb & Role & RoleAddr) (sb & Kind & KindAddr)
    GroupTemp OrdinalTemp Actor Reserved Root.
  set (cfg := Vptr b ofs) in *.
  set (ve := setup_env cap cnt) in *.
  set (index := Zlength actors) in *.
  set (aofs := delay_actor_offset ofs index) in *.
  set (ptr := actor_address cfg index).
  set (F := (capacity_field cfg capacity * counts_field counts cfg * actor_count (index + 1) cfg * actor_array actors cfg *
    vacant_actors (index + 1) cfg * (setup_literals gv * R))%logic).
  change ((data_at Tsh t_actor vacant_actor ptr * F)%logic (m_phi jm)) in Reserved.
  assert (Field : (field_at Tsh t_config (one_actor index) vacant_actor cfg * F)%logic (m_phi jm)).
  { rewrite field_at_data_at. exact Reserved. }
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_config (one_actor index) _ _) Field)
    as (part & other & _ & [Fit _] & _).
  assert (Address : ptr = Vptr b aofs).
  { unfold ptr, actor_address. rewrite field_compatible_field_address by exact Fit.
    unfold cfg, aofs, delay_actor_offset. change (nested_field_offset t_config (one_actor index)) with (40 + 20 * index). reflexivity. }
  rewrite Address in Reserved.
  destruct (setup_actor_owned_stores jm b aofs (setup_role_byte g) (setup_kind_byte g) ordinal
    (ConfigTask.lane_index (group_kind g)) (g <? 2) F Reserved)
    as (m1 & m2 & m3 & m4 & m5 & after & S0 & S1 & S2 & S3 & S4 & S5 & Ghost & First & Post).
  destruct (setup_literal_entries g Group) as (RoleEntry & KindEntry).
  assert (ReadRole : Mem.load Mint8unsigned (m_dry jm) rb g = Some (Vubyte (setup_role_byte g))).
  { eapply setup_literal_load with (xs := role_chars) (R := VST.msl.seplog.TT);
      [lia | reflexivity | exact RoleEntry |].
    eapply WritevMemory.use_derives; [|exact Reserved]. unfold F, setup_literals. rewrite RoleAddr. cancel. }
  assert (ReadKind : Mem.load Mint8unsigned (m_dry m1) sb g = Some (Vubyte (setup_kind_byte g))).
  { eapply setup_literal_load with (xs := kind_chars) (R := VST.msl.seplog.TT);
      [lia | reflexivity | exact KindEntry |].
    eapply WritevMemory.use_derives; [|exact First]. unfold F, setup_literals. rewrite KindAddr. cancel. }
  pose proof linked_setup_actor_layout as Layout. rewrite Linked in Layout.
  pose proof (setup_actor_fields_steps (Clight.globalenv program) ve te k (m_dry jm) (m_dry m1) (m_dry m2)
    (m_dry m3) (m_dry m4) (m_dry m5) (m_dry after) b aofs rb sb g ordinal (setup_role_byte g) (setup_kind_byte g)
    Layout Role Kind eq_refl eq_refl GroupTemp OrdinalTemp Actor Group Ordinal ReadRole ReadKind S0 S1 S2 S3 S4 S5) as Steps.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n
    Linked Exec Fairly Steps Root) as (j & Final & Segment).
  exists j, after. refine (conj Final (conj Segment (conj _ (conj _ _)))).
  - eapply image_join; [eapply image_scalar_store; [exact S0|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact S1|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact S2|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact S3|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact S4|constructor]|].
    eapply image_scalar_store; [exact S5|destruct (g <? 2); constructor].
  - eapply ConfigReadStack.heap_matches_after_stack_free; [exact Heap | exact Ghost |].
    erewrite (Mem.nextblock_store _ _ _ _ _ _ S5), (Mem.nextblock_store _ _ _ _ _ _ S4),
      (Mem.nextblock_store _ _ _ _ _ _ S3), (Mem.nextblock_store _ _ _ _ _ _ S2),
      (Mem.nextblock_store _ _ _ _ _ _ S1), (Mem.nextblock_store _ _ _ _ _ _ S0). reflexivity.
  - assert (Repr : actor_rep (new_actor g ordinal) = setup_initialized_cells (setup_role_byte g) (setup_kind_byte g)
        ordinal (ConfigTask.lane_index (group_kind g)) (g <? 2)).
    { rewrite actor_rep_new by assumption. unfold setup_initialized_cells. now rewrite RoleEntry, KindEntry. }
    rewrite <- Repr, <- Address in Post.
    eapply WritevMemory.use_derives; [|exact Post]. unfold F, building, actor_table.
    rewrite Zlength_app, Zlength_cons, Zlength_nil, (actor_array_add actors cfg (new_actor g ordinal)).
    change (Z.succ 0) with 1. unfold index, ptr. cancel.
Qed.

Local Lemma setup_actor_temps_keep b ofs i te id : id <> _actor -> id <> _t'3 ->
  PTree.get id (setup_actor_temps b ofs i te) = PTree.get id te.
Proof. intros. unfold setup_actor_temps. now rewrite !PTree.gso by assumption. Qed.

Local Lemma setup_written_temps_keep g r s te id : id <> _t'4 -> id <> _t'5 -> id <> _t'6 ->
  PTree.get id (setup_written_temps g r s te) = PTree.get id te.
Proof. intros. unfold setup_written_temps. now rewrite !PTree.gso by assumption. Qed.

Theorem fair_reader_setup_completes_group_actors points program call run ep opened log ids jm k te cap cnt b ofs fb
    capacity counts actors gv g c R n :
  let cfg := Vptr b ofs in
  let ve := setup_env cap cnt in
  let frame xs := (building cfg capacity counts xs * setup_literals gv * (setup_cells cap cnt capacity (ConfigTask.vord c) * R))%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  heap_matches ids jm -> 0 <= g < 4 -> 1 <= c <= 8 -> Zlength actors + c <= 32 ->
  return_address_matches (Clight.globalenv program) gv _roles -> return_address_matches (Clight.globalenv program) gv _types ->
  PTree.get _group te = Some (size_word g) -> PTree.get _config te = Some cfg -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  frame actors (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_setup setup_actor_initializer (setup_group_k k) ve te (m_dry jm)) ->
  exists j temps after,
    reader_number_current call run ep opened log ids j (Clight.State linked_setup setup_groups (setup_groups_k k) ve temps (m_dry after)) /\
    reader_number_segment run n [] j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ frame (actors ++ group_actors g c) (m_phi after) /\
    PTree.get _group temps = Some (size_word (g + 1)) /\ PTree.get _config temps = Some cfg /\
    PTree.get _fields temps = Some (Vptr fb Ptrofs.zero).
Proof.
  cbn zeta. intros Linked Exec Fairly Heap Group Count Room Role Kind GroupTemp ConfigTemp FieldTemp Owned Root.
  set (cfg := Vptr b ofs) in *.
  set (ve := setup_env cap cnt) in *.
  set (F := (setup_cells cap cnt capacity (ConfigTask.vord c) * R)%logic).
  set (frame := fun xs => (building cfg capacity counts xs * setup_literals gv * F)%logic) in *.
  set (move := fun s t pos => ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids s t pos Linked Exec Fairly).
  assert (Drain : forall fuel ordinal pos memory temps,
    (Z.to_nat (c + 1 - ordinal) <= fuel)%nat -> 1 <= ordinal <= c + 1 -> heap_matches ids memory ->
    PTree.get _i temps = Some (ConfigTask.vord ordinal) -> PTree.get _group temps = Some (size_word g) ->
    PTree.get _config temps = Some cfg -> PTree.get _fields temps = Some (Vptr fb Ptrofs.zero) ->
    frame (actors ++ group_actors g (ordinal - 1)) (m_phi memory) ->
    reader_number_current call run ep opened log ids pos (Clight.State linked_setup setup_actor_loop (setup_group_k k) ve temps (m_dry memory)) ->
    exists j te' after,
      reader_number_current call run ep opened log ids j (Clight.State linked_setup setup_groups (setup_groups_k k) ve te' (m_dry after)) /\
      reader_number_segment run pos [] j /\ image_frame (m_dry memory) (m_dry after) /\ heap_matches ids after /\ frame (actors ++ group_actors g c) (m_phi after) /\
      PTree.get _group te' = Some (size_word (g + 1)) /\ PTree.get _config te' = Some cfg /\
      PTree.get _fields te' = Some (Vptr fb Ptrofs.zero)).
  { intro fuel. induction fuel as [fuel IH] using (well_founded_induction lt_wf).
    intros ordinal pos memory temps Rank Bounds HeapAt Ord GroupAt ConfigAt FieldsAt Frame At.
    assert (Load : Mem.load Mint32 (m_dry memory) cnt 0 = Some (ConfigTask.vord c)).
    { change (Mem.loadv Mint32 (m_dry memory) (Vptr cnt Ptrofs.zero) = Some (ConfigTask.vord c)).
      refine (ScalarStore.load_owned_scalar memory tint Mint32 (Vptr cnt Ptrofs.zero) (ConfigTask.vord c)
        VST.msl.seplog.TT (ConfigTask.vord c) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) _).
      eapply WritevMemory.use_derives; [|exact Frame]. unfold frame, F, setup_cells, setup_cell. cancel. }
    pose proof (setup_actor_tests_index (Clight.globalenv program) cap cnt temps k (m_dry memory) ordinal c Count Bounds Ord Load) as Test.
    set (checked := PTree.set _t'7 (ConfigTask.vord c) temps) in *.
    assert (KeepChecked : forall id, id <> _t'7 -> PTree.get id checked = PTree.get id temps).
    { intros id Diff. unfold checked. now rewrite PTree.gso by exact Diff. }
    destruct (ordinal <=? c) eqn:Continue.
    - apply Z.leb_le in Continue.
      destruct (move _ _ pos Test At) as (tested & Tested & ToSelected).
      set (xs := actors ++ group_actors g (ordinal - 1)) in *.
      assert (Slot : 0 <= Zlength xs < 32).
      { pose proof (Zlength_nonneg actors). unfold xs.
        rewrite Zlength_app, group_actors_length by lia. lia. }
      assert (SelectFrame : (building cfg capacity counts xs * (setup_literals gv * F))%logic (m_phi memory)).
      { eapply WritevMemory.use_derives; [|exact Frame]. unfold frame. cancel. }
      destruct (fair_reader_setup_reserves_actor points program call run ep opened log ids memory (setup_actor_k k) ve checked
        b ofs capacity counts xs (setup_literals gv * F)%logic tested Linked Exec Fairly HeapAt Slot
        ltac:(now rewrite KeepChecked by discriminate) SelectFrame Tested)
        as (selected & reserved & Selected & ToWrites & ReserveImage & ReservedHeap & Reserved).
      set (selected_te := setup_actor_temps b ofs (Zlength xs) checked) in *.
      assert (KeepSelected : forall id, id <> _actor -> id <> _t'3 -> id <> _t'7 -> PTree.get id selected_te = PTree.get id temps).
      { intros id A B C. unfold selected_te. now rewrite setup_actor_temps_keep, KeepChecked by assumption. }
      assert (Actor : PTree.get _actor selected_te = Some (Vptr b (delay_actor_offset ofs (Zlength xs)))) by apply PTree.gss.
      destruct (fair_reader_setup_initializes_actor points program call run ep opened log ids reserved (setup_actor_k k) selected_te
        cap cnt b ofs capacity counts xs gv g ordinal F selected Linked Exec Fairly ReservedHeap Slot Group ltac:(lia) Role Kind
        ltac:(now rewrite KeepSelected by discriminate) ltac:(now rewrite KeepSelected by discriminate) Actor Reserved Selected)
        as (written & written_mem & Written & Writes & WriteImage & WrittenHeap & WrittenFrame).
      set (written_te := setup_written_temps g (setup_role_byte g) (setup_kind_byte g) selected_te) in *.
      assert (KeepWritten : forall id, id <> _actor -> id <> _t'3 -> id <> _t'7 -> id <> _t'4 -> id <> _t'5 -> id <> _t'6 ->
        PTree.get id written_te = PTree.get id temps).
      { intros. unfold written_te. now rewrite setup_written_temps_keep, KeepSelected by assumption. }
      pose proof (setup_actor_advances_index (Clight.globalenv program) ve written_te k (m_dry written_mem) ordinal
        ltac:(now rewrite KeepWritten by discriminate)) as Advance.
      destruct (move _ _ written Advance Written) as (advanced & Advanced & Increment).
      set (new_te := PTree.set _i (ConfigTask.vord (ordinal + 1)) written_te) in *.
      assert (AtNext : frame (actors ++ group_actors g (ordinal + 1 - 1)) (m_phi written_mem)).
      { replace (ordinal + 1 - 1) with (ordinal - 1 + 1) by lia. rewrite group_actors_next by lia.
        replace (ordinal - 1 + 1) with ordinal by lia. rewrite app_assoc. exact WrittenFrame. }
      assert (Fuel : (Z.to_nat (c + 1 - (ordinal + 1)) < fuel)%nat) by lia.
      destruct (IH _ Fuel (ordinal + 1) advanced written_mem new_te (Nat.le_refl _) ltac:(lia) WrittenHeap (PTree.gss _ _ _)
        ltac:(unfold new_te; now rewrite (@PTree.gso val _group _i), KeepWritten by discriminate)
        ltac:(unfold new_te; now rewrite (@PTree.gso val _config _i), KeepWritten by discriminate)
        ltac:(unfold new_te; now rewrite (@PTree.gso val _fields _i), KeepWritten by discriminate) AtNext Advanced)
        as (j & final_te & after & Final & After & NextImage & Rest).
      exists j, final_te, after. refine (conj Final (conj _ (conj (image_join _ _ _ ReserveImage (image_join _ _ _ WriteImage NextImage)) Rest))).
      eapply (ProductionReaderDelay.reader_number_append run pos advanced j [] []); [|exact After].
      eapply (ProductionReaderDelay.reader_number_append run pos written advanced [] []); [|exact Increment].
      eapply (ProductionReaderDelay.reader_number_append run pos selected written [] []); [|exact Writes].
      exact (ProductionReaderDelay.reader_number_append run pos tested selected [] [] ToSelected ToWrites).
    - apply Z.leb_gt in Continue. replace (ordinal - 1) with c in Frame by lia.
      destruct (move _ _ pos Test At) as (tested & Tested & ToIncrement).
      pose proof (setup_group_advances_index (Clight.globalenv program) ve checked k (m_dry memory) g
        ltac:(now rewrite KeepChecked by discriminate)) as Increment.
      destruct (move _ _ tested Increment Tested) as (j & Final & Exit).
      exists j, (PTree.set _group (size_word (g + 1)) checked), memory.
      refine (conj Final (conj _ (conj (fun _ _ H => H) (conj HeapAt (conj Frame _))))).
      + exact (ProductionReaderDelay.reader_number_append run pos tested j [] [] ToIncrement Exit).
      + split; [apply PTree.gss |]. split;
          rewrite (@PTree.gso val _ _group), KeepChecked by discriminate; assumption. }
  pose proof (setup_initializes_actor_index (Clight.globalenv program) cap cnt te k (m_dry jm)) as Enter.
  destruct (move _ _ n Enter Root) as (entered & At & First).
  assert (Frame : frame (actors ++ group_actors g (1 - 1)) (m_phi jm)).
  { change (group_actors g (1 - 1)) with (@nil ActorCell). now rewrite app_nil_r. }
  destruct (Drain (Z.to_nat c) 1 entered jm (PTree.set _i (ConfigTask.vord 1) te) ltac:(lia) ltac:(lia) Heap (PTree.gss _ _ _)
    ltac:(now rewrite (@PTree.gso val _group _i) by discriminate) ltac:(now rewrite (@PTree.gso val _config _i) by discriminate)
    ltac:(now rewrite (@PTree.gso val _fields _i) by discriminate) Frame At) as (j & temps & after & Final & Last & Post).
  exists j, temps, after. refine (conj Final (conj _ Post)).
  exact (ProductionReaderDelay.reader_number_append run n entered j [] [] First Last).
Qed.
