From SemFlow Require Import StartupWrites.
From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ProductionConfigImage.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Errors Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import IpcClight.
From SemFlow Require ClightLocal Ipc IpcCreateEntry IpcCreateInit ProcessCore ProcessPrivateStore ProcessSequential.
From SemFlow Require ProgramLink ScalarArrayStore ScalarFieldStore WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.
Local Open Scope Z_scope.

Definition values_lhs i := Ederef
  (Ebinop Oadd (Evar _values IpcCreateEntry.values_type) (Econst_int (Int.repr i) tint) (tptr tushort)) tushort.
Definition minus_capacity_one :=
  Ecast (Ebinop Osub (Etempvar _capacity tuint) (Econst_int (Int.repr 1) tint) tuint) tushort.
Definition values_operands := [Econst_int (Int.repr 1) tint;
  Ecast (Etempvar _capacity tuint) tushort; minus_capacity_one; minus_capacity_one;
  Econst_int Int.zero tint; Econst_int Int.zero tint].
Definition values_words cap := [1; cap; cap - 1; cap - 1; 0; 0].
Definition values_bound := 6.
Definition union_setup := Sassign (Efield (Evar _arg IpcCreateEntry.arg_type) _array (tptr tushort))
  (Evar _values IpcCreateEntry.values_type).
Definition after_values_setup := Ssequence union_setup (snd (IpcCreateInit.setall_parts IpcCreateInit.linked_create)).

Fixpoint values_setup i rhs tail :=
  match rhs with
  | [] => tail
  | v :: rest => Ssequence (Sassign (values_lhs i) v) (values_setup (i + 1) rest tail)
  end.

Theorem ipc_create_values_generated :
  IpcCreateEntry.setup_after_semget = values_setup 0 values_operands after_values_setup.
Proof. reflexivity. Qed.

Local Definition array_owns xs values :=
  data_at Tsh (tarray tushort values_bound) xs (Vptr values Ptrofs.zero).

Local Lemma eval_values_lhs ge ve te m values i :
  0 <= i < values_bound -> ve ! _values = Some (values, IpcCreateEntry.values_type) ->
  @Clight.eval_lvalue ge ve te m (values_lhs i) values (Ptrofs.repr (2 * i)) Full.
Proof.
  intros Index Binding. unfold values_lhs.
  apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr values Ptrofs.zero) (v2 := Vint (Int.repr i)).
  - eapply eval_Elvalue with (loc := values) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_local.
    + apply deref_loc_reference. reflexivity.
  - constructor.
  - change (Some (Vptr values (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 2) (Ptrofs.of_ints (Int.repr i))))) =
      Some (Vptr values (Ptrofs.repr (2 * i)))).
    unfold values_bound in Index. unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia.
    now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
Qed.

Local Lemma owns_array_cell_addr jm xs values i F :
  0 <= i < values_bound -> app_pred (array_owns xs values * F)%logic (m_phi jm) ->
  field_address (tarray tushort values_bound) [ArraySubsc i] (Vptr values Ptrofs.zero) =
    Vptr values (Ptrofs.repr (2 * i)).
Proof.
  intros Index Own. unfold array_owns in Own.
  pose proof (WritevMemory.from_frame jm _ _ F (data_at_local_facts Tsh _ _ _) Own) as Facts.
  destruct Facts as (part & rest & _ & [Compatible _] & _).
  rewrite field_compatible_field_address by (apply field_compatible_cons; now split).
  change (Vptr values (Ptrofs.add Ptrofs.zero (Ptrofs.repr (2 * i))) = Vptr values (Ptrofs.repr (2 * i))).
  now rewrite Ptrofs.add_zero_l.
Qed.

Local Lemma ushort_word z : 0 <= z <= 65535 -> Int.zero_ext 16 (Int.repr z) = Int.repr z.
Proof.
  intro Range. apply zero_ext_inrange. rewrite Int.unsigned_repr by rep_lia.
  change (z <= 65535). exact (proj2 Range).
Qed.

Local Definition ushort_operand (ge : Clight.genv) ve te e z :=
  0 <= z <= 65535 /\ forall m, exists v, @Clight.eval_expr ge ve te m e v /\
    Cop.sem_cast v (Clight.typeof e) tushort m = Some (ProcessCore.int_arg z).

Local Lemma one_values_store ge k ve te jm i values xs e z tail view F :
  0 <= i < values_bound -> ve ! _values = Some (values, IpcCreateEntry.values_type) ->
  values <> ProcessCore.shared_block view ->
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  ushort_operand ge ve te e z -> app_pred (array_owns xs values * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ProcessSequential.ordinary_view_step ge
      (State IpcCreateInit.linked_create (Ssequence (Sassign (values_lhs i) e) tail) k ve te (m_dry jm), Some view) E0
      (State IpcCreateInit.linked_create tail k ve te (m_dry after), Some view) /\
    ProcessCore.import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry after) /\ image_frame (m_dry jm) (m_dry after) /\
    writes_only [values] (m_dry jm) (m_dry after) /\
    app_pred (array_owns (upd_Znth i xs (ProcessCore.int_arg z)) values * F)%logic (m_phi after).
Proof.
  intros Index Binding Private Import (Range & Right) Own.
  pose proof (owns_array_cell_addr jm xs values i F Index Own) as Address.
  assert (Typed : tc_val tushort (ProcessCore.int_arg z)).
  { change (Int.unsigned (Int.repr z) <= 65535). rewrite Int.unsigned_repr by rep_lia. lia. }
  assert (RoundTrip : decode_val Mint16unsigned (encode_val Mint16unsigned (ProcessCore.int_arg z)) = ProcessCore.int_arg z).
  { pose proof (decode_encode_val_general (ProcessCore.int_arg z) Mint16unsigned Mint16unsigned) as Round.
    cbn [decode_encode_val ProcessCore.int_arg] in Round. now rewrite Round, ushort_word. }
  destruct (ScalarArrayStore.store_owned_array_cell jm tushort Mint16unsigned values_bound xs (Vptr values Ptrofs.zero)
    i (ProcessCore.int_arg z) (Znth i xs) (ProcessCore.int_arg z) F Index eq_refl eq_refl
    (JMeq_refl _) (JMeq_refl _) Typed RoundTrip Own) as (after & Store & _ & Updated).
  rewrite Address in Store. cbn [Mem.storev] in Store.
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Import Private Store) as Sync.
  pose proof (ProcessCore.shared_snapshot_round_trip _ _ _ Import) as Export.
  pose proof (ProcessCore.shared_snapshot_round_trip _ _ _ Sync) as ExportAfter.
  destruct (Right (m_dry jm)) as (value & Eval & Cast).
  exists after. split; [|split; [exact Sync|split; [eapply ScalarImage.store_scalar_frame; [exact Store|constructor]|split; [eapply image_scalar_store; [exact Store|constructor]|split; [eapply writes_store; [exact Store|now left]|exact Updated]]]]].
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
    (s2 := (State IpcCreateInit.linked_create (Sassign (values_lhs i) e) (Kseq tail k) ve te (m_dry jm), Some view));
    [| | reflexivity].
  - apply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm);
      [exact Import | apply ClightLocal.step_seq | exact Export].
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
      (s2 := (State IpcCreateInit.linked_create Sskip (Kseq tail k) ve te (m_dry after), Some view));
      [| | reflexivity].
    + apply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm); [exact Import | | exact ExportAfter].
      eapply ClightLocal.step_assign with (loc := values) (ofs := Ptrofs.repr (2 * i)) (bf := Full)
        (v2 := value) (v := ProcessCore.int_arg z).
      * now apply eval_values_lhs.
      * exact Eval.
      * exact Cast.
      * eapply assign_loc_value with (chunk := Mint16unsigned); [reflexivity | exact Store].
    + eapply Smallstep.star_one. apply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry after);
        [exact Sync | apply ClightLocal.step_skip_seq | exact ExportAfter].
Qed.

Local Fixpoint updated_values i xs words :=
  match words with
  | [] => xs
  | z :: rest => updated_values (i + 1) (upd_Znth i xs (ProcessCore.int_arg z)) rest
  end.

Local Lemma values_stores ge k ve te i values es words tail view F :
  Forall2 (ushort_operand ge ve te) es words ->
  0 <= i -> i + Zlength words <= values_bound -> ve ! _values = Some (values, IpcCreateEntry.values_type) ->
  values <> ProcessCore.shared_block view -> forall jm xs,
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (array_owns xs values * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ProcessSequential.ordinary_view_step ge
      (State IpcCreateInit.linked_create (values_setup i es tail) k ve te (m_dry jm), Some view) E0
      (State IpcCreateInit.linked_create tail k ve te (m_dry after), Some view) /\
    ProcessCore.import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry after) /\ image_frame (m_dry jm) (m_dry after) /\
    writes_only [values] (m_dry jm) (m_dry after) /\
    app_pred (array_owns (updated_values i xs words) values * F)%logic (m_phi after).
Proof.
  intros Operands. revert i.
  induction Operands as [|e z es words Word Operands IH]; intros i Start Length Binding Private jm xs Import Own.
  - exists jm. split; [apply Smallstep.star_refl |]. split; [exact Import|]. split; [intros b H; exact H|]. split; [intros d b H; exact H|split; [apply writes_refl|exact Own]].
  - rewrite Zlength_cons in Length. pose proof (Zlength_nonneg words) as Nonneg.
    assert (0 <= i < values_bound) as Index by lia.
    destruct (one_values_store ge k ve te jm i values xs e z (values_setup (i+1) es tail) view F
      Index Binding Private Import Word Own) as (middle & First & Sync & Keep & TableImage & TableWrites & Current).
    destruct (IH (i+1) ltac:(lia) ltac:(lia) Binding Private middle _ Sync Current) as (after & Rest & Synced & Later & TailImage & TailWrites & Updated).
    exists after. split; [|exact (conj Synced (conj (fun b H => Later b (Keep b H)) (conj (image_join _ _ _ TableImage TailImage) (conj (writes_join _ _ _ _ TableWrites TailWrites) Updated))))]. cbn [values_setup].
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact First | exact Rest | reflexivity].
Qed.

Local Lemma constant_operand ge ve te z :
  0 <= z <= 65535 -> ushort_operand ge ve te (Econst_int (Int.repr z) tint) z.
Proof.
  intro Range. split; [exact Range |]. intro m. exists (ProcessCore.int_arg z).
  split; [constructor |].
  change (Some (Vint (Int.zero_ext 16 (Int.repr z))) = Some (ProcessCore.int_arg z)).
  now rewrite ushort_word.
Qed.

Local Lemma capacity_operand ge ve te cap :
  2 <= cap <= 32 -> te ! _capacity = Some (ProcessCore.int_arg cap) ->
  ushort_operand ge ve te (Ecast (Etempvar _capacity tuint) tushort) cap.
Proof.
  intros Bounds Capacity. assert (0 <= cap <= 65535) as Range by lia.
  split; [exact Range |]. intro m. exists (ProcessCore.int_arg cap). split.
  - eapply eval_Ecast with (v1 := ProcessCore.int_arg cap); [now apply eval_Etempvar |].
    change (Some (Vint (Int.zero_ext 16 (Int.repr cap))) = Some (ProcessCore.int_arg cap)).
    now rewrite ushort_word.
  - change (Some (Vint (Int.zero_ext 16 (Int.repr cap))) = Some (ProcessCore.int_arg cap)).
    now rewrite ushort_word.
Qed.

Local Lemma quota_operand ge ve te cap :
  2 <= cap <= 32 -> te ! _capacity = Some (ProcessCore.int_arg cap) ->
  ushort_operand ge ve te minus_capacity_one (cap-1).
Proof.
  intros Bounds Capacity. assert (0 <= cap-1 <= 65535) as Range by lia.
  split; [exact Range |]. intro m. exists (ProcessCore.int_arg (cap-1)). split.
  - unfold minus_capacity_one. eapply eval_Ecast with (v1 := ProcessCore.int_arg (cap-1)).
    + eapply eval_Ebinop with (v1 := ProcessCore.int_arg cap) (v2 := ProcessCore.int_arg 1);
        [now apply eval_Etempvar | constructor |].
      change (Some (Vint (Int.sub (Int.repr cap) (Int.repr 1))) = Some (ProcessCore.int_arg (cap-1))).
      now rewrite sub_repr.
    + change (Some (Vint (Int.zero_ext 16 (Int.repr (cap-1)))) = Some (ProcessCore.int_arg (cap-1))).
      now rewrite ushort_word.
  - change (Some (Vint (Int.zero_ext 16 (Int.repr (cap-1)))) = Some (ProcessCore.int_arg (cap-1))).
    now rewrite ushort_word.
Qed.

Local Lemma initializer_operands ge ve te cap :
  2 <= cap <= 32 -> te ! _capacity = Some (ProcessCore.int_arg cap) ->
  Forall2 (ushort_operand ge ve te) values_operands (values_words cap).
Proof.
  intros Bounds Cap. unfold values_operands, values_words.
  repeat (apply Forall2_cons; [first [apply constant_operand; lia | now apply capacity_operand | now apply quota_operand] |]).
  apply Forall2_nil.
Qed.

(* One induction covers all six generated stores. The array's initial
   full share is split and restored at each selected unsigned short. *)
Theorem ipc_create_writes_values ge k jm values arg cap sid view F :
  2 <= cap <= 32 -> values <> ProcessCore.shared_block view ->
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (IpcCreateEntry.stack_cells values arg * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ProcessSequential.ordinary_view_step ge
      (IpcCreateEntry.at_setall_setup k values arg cap sid (m_dry jm), Some view) E0
      (State IpcCreateInit.linked_create after_values_setup k
        (IpcCreateEntry.stack_bindings values arg) (IpcCreateEntry.semget_temps cap sid) (m_dry after), Some view) /\
    ProcessCore.import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry after) /\ image_frame (m_dry jm) (m_dry after) /\
    writes_only [values] (m_dry jm) (m_dry after) /\
    app_pred (array_owns (IpcCreateInit.setall_vector cap) values *
      (data_at_ Tsh IpcCreateEntry.arg_type (Vptr arg Ptrofs.zero) * F))%logic (m_phi after).
Proof.
  intros Bounds Private Sync Own. unfold IpcCreateEntry.stack_cells in Own. rewrite sepcon_assoc in Own.
  unfold IpcCreateEntry.at_setall_setup. rewrite ipc_create_values_generated.
  pose proof (initializer_operands ge (IpcCreateEntry.stack_bindings values arg)
    (IpcCreateEntry.semget_temps cap sid) cap Bounds ltac:(reflexivity)) as Operands.
  exact (values_stores ge k (IpcCreateEntry.stack_bindings values arg) (IpcCreateEntry.semget_temps cap sid)
    0 values _ _ after_values_setup view _ Operands ltac:(lia) ltac:(reflexivity) ltac:(reflexivity)
    Private jm (default_val IpcCreateEntry.values_type) Sync Own).
Qed.

Local Definition union_field := [UnionField _array].
Local Definition union_updates := snd (IpcCreateInit.setall_parts IpcCreateInit.linked_create).
Local Definition union_pointer values := Vptr values Ptrofs.zero.
Local Definition union_base arg := Vptr arg Ptrofs.zero.

Local Definition union_array_offset (program : Clight.program) :=
  match (prog_comp_env program) ! _semun with
  | Some co => Ctypes.union_field_offset (prog_comp_env program) _array (co_members co) = OK (0, Full)
  | None => False
  end.

Local Lemma linked_union_array_offset :
  match ProgramLink.linked with Some program => union_array_offset program | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma alloc_union_compatible jm arg R :
  app_pred (data_at_ Tsh IpcCreateEntry.arg_type (union_base arg) * R)%logic (m_phi jm) ->
  field_compatible IpcCreateEntry.arg_type union_field (union_base arg).
Proof.
  intro Own.
  pose proof (WritevMemory.from_frame jm _ _ R (data_at_local_facts Tsh IpcCreateEntry.arg_type
    (default_val IpcCreateEntry.arg_type) (union_base arg)) Own) as Facts.
  destruct Facts as (part & rest & _ & [Field _] & _). apply field_compatible_cons.
  split; [vm_compute; auto | exact Field].
Qed.

Local Lemma write_union_arg jm values arg R :
  app_pred (data_at_ Tsh IpcCreateEntry.arg_type (union_base arg) * R)%logic (m_phi jm) ->
  exists after,
    Mem.store Mptr (m_dry jm) arg 0 (union_pointer values) = Some (m_dry after) /\
    app_pred (data_at Tsh IpcCreateEntry.arg_type (IpcCreateInit.setall_arg_repr (union_pointer values))
      (union_base arg) * R)%logic (m_phi after).
Proof.
  intro Own. pose proof (alloc_union_compatible jm arg R Own) as Compatible.
  destruct (@ScalarFieldStore.store_owned_scalar_field Ipc.CompSpecs jm IpcCreateEntry.arg_type union_field Mptr
    (default_val IpcCreateEntry.arg_type) (union_pointer values) (union_pointer values) (union_base arg) R
    Compatible eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general (union_pointer values) Mptr Mptr) Own)
    as (after & Store & _ & Updated).
  exists after. rewrite field_compatible_field_address in Store by exact Compatible.
  split; assumption.
Qed.

Local Lemma eval_union_destination program values arg te m :
  ProgramLink.linked = Some program ->
  @Clight.eval_lvalue (globalenv program) (IpcCreateEntry.stack_bindings values arg) te m
    (Efield (Evar _arg IpcCreateEntry.arg_type) _array (tptr tushort)) arg Ptrofs.zero Full.
Proof.
  intro Linked. pose proof linked_union_array_offset as Field. rewrite Linked in Field.
  unfold union_array_offset in Field.
  destruct ((prog_comp_env program) ! _semun) as [co|] eqn:Found; [|contradiction].
  change Ptrofs.zero with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 0)).
  eapply eval_Efield_union with (co := co) (ofs := Ptrofs.zero).
  - eapply eval_Elvalue with (loc := arg) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_local. apply PTree.gss.
    + apply deref_loc_copy. reflexivity.
  - reflexivity.
  - exact Found.
  - exact Field.
Qed.

Local Lemma eval_union_source ge values arg te m :
  @Clight.eval_expr ge (IpcCreateEntry.stack_bindings values arg) te m
    (Evar _values IpcCreateEntry.values_type) (union_pointer values).
Proof.
  eapply eval_Elvalue with (loc := values) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_local. reflexivity.
  - apply deref_loc_reference. reflexivity.
Qed.

Definition outside_arg arg m after := forall d a, a <> arg ->
  ProductionClosedImages.closed_block d m a -> ProductionClosedImages.closed_block d after a.

Local Lemma ipc_create_writes_union program k jm values arg cap sid view F :
  ProgramLink.linked = Some program -> arg <> ProcessCore.shared_block view ->
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (array_owns (IpcCreateInit.setall_vector cap) values *
    (data_at_ Tsh IpcCreateEntry.arg_type (union_base arg) * F))%logic (m_phi jm) ->
  let ve := IpcCreateEntry.stack_bindings values arg in
  let te := IpcCreateEntry.semget_temps cap sid in
  let ge := globalenv program in
  exists after,
    Smallstep.star ProcessSequential.ordinary_view_step ge
      (State IpcCreateInit.linked_create after_values_setup k ve te (m_dry jm), Some view) E0
      (State IpcCreateInit.linked_create union_updates k ve te (m_dry after), Some view) /\
    ProcessCore.import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    (ScalarImage.scalar_image (m_dry jm) (ProcessCore.shared_block view) ->
      ScalarImage.scalar_image (m_dry after) (ProcessCore.shared_block view)) /\
    outside_arg arg (m_dry jm) (m_dry after) /\
    writes_only [arg] (m_dry jm) (m_dry after) /\
    app_pred (IpcCreateInit.setall_memory cap (union_pointer values) (union_base arg) * F)%logic (m_phi after).
Proof.
  intros Linked Private Import Own ve te ge.
  rewrite <- !sepcon_assoc, (sepcon_comm (array_owns _ _)), sepcon_assoc in Own.
  destruct (write_union_arg jm values arg _ Own) as (after & Store & Updated).
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Import Private Store) as Sync.
  pose proof (ProcessCore.shared_snapshot_round_trip _ _ _ Import) as Export.
  pose proof (ProcessCore.shared_snapshot_round_trip _ _ _ Sync) as ExportAfter.
  exists after. split; [|split; [exact Sync |split; [eapply ScalarImage.store_scalar_image; [exact Store|congruence]|]]].
  2: split; [intros d a Apart; eapply image_store; [exact Store|congruence]|].
  2: split; [eapply writes_store; [exact Store|now left]|].
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
      (s2 := (State IpcCreateInit.linked_create union_setup (Kseq union_updates k) ve te (m_dry jm), Some view));
      [| | reflexivity].
    + apply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm);
        [exact Import | apply ClightLocal.step_seq | exact Export].
    + eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
        (s2 := (State IpcCreateInit.linked_create Sskip (Kseq union_updates k) ve te (m_dry after), Some view));
        [| | reflexivity].
      * apply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm); [exact Import | | exact ExportAfter].
        unfold union_setup. eapply ClightLocal.step_assign with (loc := arg) (ofs := Ptrofs.zero)
          (bf := Full) (v2 := union_pointer values) (v := union_pointer values).
        -- now apply eval_union_destination.
        -- apply eval_union_source.
        -- reflexivity.
        -- eapply assign_loc_value with (chunk := Mptr); [reflexivity | exact Store].
      * eapply Smallstep.star_one. apply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry after);
          [exact Sync | apply ClightLocal.step_skip_seq | exact ExportAfter].
  - unfold IpcCreateInit.setall_memory, array_owns, union_pointer, union_base in *.
    rewrite <- sepcon_assoc in Updated. rewrite sepcon_comm with
      (P := data_at Tsh IpcCreateEntry.arg_type _ _) in Updated. exact Updated.
Qed.

Theorem ipc_create_prepares_setall_view program k jm values arg cap sid view F :
  ProgramLink.linked = Some program -> 2 <= cap <= 32 ->
  values <> ProcessCore.shared_block view -> arg <> ProcessCore.shared_block view ->
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (IpcCreateEntry.stack_cells values arg * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
      (IpcCreateEntry.at_setall_setup k values arg cap sid (m_dry jm), Some view) E0
      (State IpcCreateInit.linked_create (snd (IpcCreateInit.setall_parts IpcCreateInit.linked_create)) k
        (IpcCreateEntry.stack_bindings values arg) (IpcCreateEntry.semget_temps cap sid) (m_dry after), Some view) /\
    ProcessCore.import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    (ScalarImage.scalar_image (m_dry jm) (ProcessCore.shared_block view) ->
      ScalarImage.scalar_image (m_dry after) (ProcessCore.shared_block view)) /\
    outside_arg arg (m_dry jm) (m_dry after) /\
    writes_only [values;arg] (m_dry jm) (m_dry after) /\
    app_pred (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Linked Bounds ValuesPrivate ArgPrivate Import Own.
  destruct (ipc_create_writes_values (globalenv program) k jm values arg cap sid view F Bounds ValuesPrivate Import Own)
    as (middle & Table & Sync & Keep & TableImage & TableWrites & Current).
  destruct (ipc_create_writes_union program k middle values arg cap sid view F Linked ArgPrivate Sync Current)
    as (after & Union & Ready & Later & UnionImage & UnionWrites & Prepared).
  exists after. split; [|exact (conj Ready (conj (fun H => Later (Keep _ H))
    (conj (fun d a Apart H => UnionImage d a Apart (TableImage d a H)) (conj (writes_join _ _ _ _
      (writes_one _ [values;arg] _ _ TableWrites (or_introl eq_refl))
      (writes_one _ [values;arg] _ _ UnionWrites (or_intror (or_introl eq_refl)))) Prepared))))].
  eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Table | exact Union | reflexivity].
Qed.
