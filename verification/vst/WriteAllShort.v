From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ProcessCore ProcessSequential TraceClight TraceWriteAll WriteAllAdvance.
From SemFlow Require ClightLocal ClightPrivateField ProcessLinuxFile ProcessWritev ProgramLink TraceRecordWrite
  TraceWriteHeaderCall WritevMemory.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.

Local Definition advance_pair := match WriteAllAdvance.after_scan with
  | Sifthenelse _ body _ => body | _ => Sskip end.
Definition at_write_all_partial_update caller regs m := State TraceWriteHeaderCall.write_all_func advance_pair
  (WriteAllAdvance.outer_cont caller) empty_env regs m.
Definition partial_test_regs regs h := WriteAllAdvance.tested_regs regs (vector_size h) false.

Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem linked_write_all_scan_reaches_partial_update program caller regs jm b ofs c used h F :
  ProgramLink.linked = Some program -> 1 <= c <= 1024 -> vector_ok h ->
  0 <= used < vector_size h ->
  regs ! _count = Some (Vint (Int.repr c)) -> regs ! _parts = Some (Vptr b ofs) ->
  regs ! _used = Some (word64 used) ->
  app_pred (data_at Tsh t_iovec (vector_repr h) (Vptr b ofs) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_write_all_scan caller regs (m_dry jm))
    (at_write_all_partial_update caller (partial_test_regs regs h) (m_dry jm)).
Proof.
  intros Linked CountBounds Vector UsedBounds Count Parts Used Owned.
  pose proof (vector_size_positive _ Vector) as LengthBounds.
  pose proof (WriteAllAdvance.eval_vector_length _ _ _ _ _ _ _ Linked Parts Vector Owned) as Load.
  assert (Nonzero : Int.eq (Int.repr c) Int.zero = false).
  { apply Int.eq_false. intro Zero. apply (f_equal Int.signed) in Zero.
    rewrite Int.signed_repr, Int.signed_zero in Zero by rep_lia. lia. }
  assert (Cmp : Int64.ltu (Int64.repr used) (Int64.repr (vector_size h)) = true).
  { unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia. destruct zlt; lia || reflexivity. }
  unfold at_write_all_scan.
  control ltac:(apply ClightLocal.step_loop). do 2 seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := Vint (Int.repr c)) (v2 := Vint Int.zero);
      [now apply eval_Etempvar | constructor
      | change (Some (Val.of_bool (negb (Int.eq (Int.repr c) Int.zero))) = Some Vtrue); now rewrite Nonzero]
    | reflexivity]).
  seq. control ltac:(eapply ClightLocal.step_set with (v := word64 (vector_size h)); exact Load). skip.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Ecast with (v1 := Vint Int.zero); [|reflexivity];
    eapply eval_Ebinop with (v1 := word64 used) (v2 := word64 (vector_size h));
    [apply eval_Etempvar; now rewrite PTree.gso by discriminate | apply eval_Etempvar, PTree.gss
    | change (Some (Val.of_bool (negb (Int64.ltu (Int64.repr used) (Int64.repr (vector_size h))))) = Some (Vint Int.zero));
      now rewrite Cmp]). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]).
  control ltac:(apply ClightLocal.step_break_seq).
  control ltac:(apply ClightLocal.step_break_loop1). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := Vint (Int.repr c)) (v2 := Vint Int.zero);
      [apply eval_Etempvar; do 2 (rewrite PTree.gso by discriminate); exact Count | constructor
      | change (Some (Val.of_bool (negb (Int.eq (Int.repr c) Int.zero))) = Some Vtrue); now rewrite Nonzero]
    | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Local Definition base_path := [StructField _iov_base].
Local Definition len_path := [StructField _iov_len].
Local Definition iovec_member (base : bool) :=
  Efield (Ederef (Ebinop Oadd (Etempvar _parts (tptr t_iovec)) (Econst_int Int.zero tint) (tptr t_iovec)) t_iovec)
    (if base then _iov_base else _iov_len) (if base then tptr tvoid else tulong).

Local Lemma eval_iovec_member program ve regs m b ofs base :
  ProgramLink.linked = Some program -> regs ! _parts = Some (Vptr b ofs) ->
  @Clight.eval_lvalue (globalenv program) ve regs m (iovec_member base) b
    (Ptrofs.add ofs (Ptrofs.repr (if base then 0 else 8))) Full.
Proof.
  intros Linked Parts.
  pose proof (ProcessWritev.linked_iovec_layout _ Linked) as Layout.
  unfold ProcessWritev.iovec_layout, ProcessWritev.linux_iovec_layout in Layout.
  destruct ((prog_comp_env program) ! _iovec) as [co |] eqn:Composite; [|discriminate].
  cbn in Layout. injection Layout as Size Base Len.
  assert (Stride : @Ctypes.sizeof (globalenv program) t_iovec = 16).
  { change (match (prog_comp_env program) ! _iovec with Some cp => co_sizeof cp | None => 0 end = 16).
    now rewrite Composite. }
  unfold iovec_member. eapply eval_Efield_struct with (id := _iovec) (co := co) (ofs := ofs).
  - eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full); [|apply deref_loc_copy; reflexivity].
    eapply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b ofs) (v2 := Vint Int.zero).
    + now apply eval_Etempvar.
    + constructor.
    + change (Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof (globalenv program) t_iovec))
        (Ptrofs.of_ints Int.zero)))) = Some (Vptr b ofs)).
      rewrite Stride. change (Ptrofs.mul (Ptrofs.repr 16) (Ptrofs.of_ints Int.zero)) with Ptrofs.zero.
      now rewrite Ptrofs.add_zero.
  - reflexivity.
  - exact Composite.
  - now destruct base.
Qed.

Local Definition shifted_vector h used := advance_vector (Z.to_nat used) h.
Local Definition after_base_contents h used :=
  upd_reptype t_iovec base_path (vector_repr h) (vector_address (shifted_vector h used)).
Local Definition after_base := match advance_pair with Ssequence _ tail => tail | _ => Sskip end.
Definition after_base_regs regs h := PTree.set _t'6 (vector_address h) regs.
Definition at_write_all_partial_length caller regs m := State TraceWriteHeaderCall.write_all_func after_base
  (WriteAllAdvance.outer_cont caller) empty_env regs m.
Local Definition base_rhs := Ebinop Oadd (Ecast (Etempvar _t'6 (tptr tvoid)) (tptr tuchar))
  (Etempvar _used tulong) (tptr tuchar).

Local Lemma eval_shifted_base program regs m h used :
  vector_ok h -> 0 <= used < vector_size h -> regs ! _t'6 = Some (vector_address h) ->
  regs ! _used = Some (word64 used) ->
  @Clight.eval_expr (globalenv program) empty_env regs m base_rhs (vector_address (shifted_vector h used)).
Proof.
  intros Vector Partial Base Used.
  pose proof (vector_size_positive _ Vector) as Extent.
  pose proof (vector_address_isptr _ Vector) as Pointer.
  unfold shifted_vector. rewrite advance_vector_address, Z2Nat.id by lia.
  destruct (vector_address h) as [| | | | |b ofs]; try contradiction.
  unfold base_rhs. eapply eval_Ebinop with (v1 := Vptr b ofs) (v2 := word64 used).
  - eapply eval_Ecast with (v1 := Vptr b ofs); [now apply eval_Etempvar | reflexivity].
  - now apply eval_Etempvar.
  - change (Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul Ptrofs.one (Ptrofs.repr (Int64.unsigned (Int64.repr used)))))) =
      Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr used)))).
    rewrite Int64.unsigned_repr by rep_lia. now rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
Qed.

Local Lemma scalar_frame ge f k ve te m m' view lhs rhs b ofs ch :
  import_shared (Some view) m = Some m ->
  @Clight.eval_lvalue ge ve te m lhs b ofs Full -> access_mode (typeof lhs) = By_value ch ->
  ordinary_view_step ge (State f (Sassign lhs rhs) k ve te m, Some view) E0
    (State f Sskip k ve te m', Some view) -> Mem.unchanged_on (fun a _ => a <> b) m m'.
Proof.
  intros Sync Loc Mode Step. inversion Step as [s t reg reg' synced Import Move Export]; subst.
  cbn [state_mem] in Import. rewrite Sync in Import. injection Import as <-.
  cbn [with_mem] in Move. inversion Move; subst.
  match goal with At : @Clight.eval_lvalue _ _ _ _ _ _ _ _, Write : assign_loc _ _ _ _ _ _ _ _ |- _ =>
    first [constr_eq At Loc; fail 1 | pose proof (Clight_lemmas.eval_lvalue_fun Loc At) as Same;
      inversion Same; subst; inversion Write; subst] end; try congruence.
  eapply Mem.store_unchanged_on; [eassumption|]. intros; congruence.
  all: apply Mem.unchanged_on_refl.
Qed.

Theorem linked_write_all_partial_moves_base program caller regs jm view b ofs used h F :
  ProgramLink.linked = Some program -> vector_ok h -> 0 <= used < vector_size h ->
  regs ! _parts = Some (Vptr b ofs) -> regs ! _used = Some (word64 used) ->
  b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh t_iovec (vector_repr h) (Vptr b ofs) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (at_write_all_partial_update caller regs (m_dry jm), Some view) E0
      (at_write_all_partial_length caller (after_base_regs regs h) (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    Mem.unchanged_on (fun a _ => a <> b) (m_dry jm) (m_dry after) /\
    app_pred (data_at Tsh t_iovec (after_base_contents h used) (Vptr b ofs) * F)%logic (m_phi after).
Proof.
  intros Linked Vector Partial Parts Used Private Sync Owned.
  destruct (WritevMemory.iovec_load _ _ _ _ _ Vector Owned) as (_ & Load & _).
  assert (ReadBase : @Clight.eval_expr (globalenv program) empty_env regs (m_dry jm) (iovec_member true) (vector_address h)).
  { eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full).
    - pose proof (eval_iovec_member program empty_env regs (m_dry jm) b ofs true Linked Parts) as Loc.
      change (Ptrofs.add ofs Ptrofs.zero) with (Ptrofs.add ofs (Ptrofs.repr 0)) in Loc.
      now rewrite Ptrofs.add_zero in Loc.
    - eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact Load]. }
  set (next := after_base_regs regs h).
  set (cont := Kseq after_base (WriteAllAdvance.outer_cont caller)).
  set (write := State TraceWriteHeaderCall.write_all_func (Sassign (iovec_member true) base_rhs) cont empty_env next (m_dry jm)).
  assert (Prefix : ProcessLinuxFile.unchanged_c_steps (globalenv program) (at_write_all_partial_update caller regs (m_dry jm)) write).
  { unfold at_write_all_partial_update, write. do 2 seq.
    control ltac:(eapply ClightLocal.step_set with (v := vector_address h); exact ReadBase). skip.
    apply Relation_Operators.rt1n_refl. }
  assert (Member : field_compatible t_iovec base_path (Vptr b ofs)).
  { apply WritevMemory.iovec_fits.
    - exact (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Owned).
    - vm_compute. tauto. }
  assert (FieldAddress : field_address t_iovec base_path (Vptr b ofs) = Vptr b ofs).
  { rewrite field_compatible_field_address by exact Member. change (Vptr b (Ptrofs.add ofs Ptrofs.zero) = Vptr b ofs).
    now rewrite Ptrofs.add_zero. }
  assert (Lhs : @Clight.eval_lvalue (globalenv program) empty_env next (m_dry jm) (iovec_member true) b ofs Full).
  { assert (PartsNext : next ! _parts = Some (Vptr b ofs)).
    { unfold next, after_base_regs. now rewrite PTree.gso by discriminate. }
    pose proof (eval_iovec_member program empty_env next (m_dry jm) b ofs true Linked PartsNext) as Loc.
    change (Ptrofs.add ofs (Ptrofs.repr 0)) with (Ptrofs.add ofs Ptrofs.zero) in Loc. now rewrite Ptrofs.add_zero in Loc. }
  assert (Rhs : @Clight.eval_expr (globalenv program) empty_env next (m_dry jm) base_rhs (vector_address (shifted_vector h used))).
  { eapply eval_shifted_base; [exact Vector | exact Partial | apply PTree.gss |].
    unfold next, after_base_regs. now rewrite PTree.gso by discriminate. }
  assert (Pointer : isptr (vector_address (shifted_vector h used))).
  { unfold shifted_vector. apply vector_address_isptr, advance_vector_ok; [exact Vector |].
    unfold vector_size in Partial. rewrite Zlength_correct in Partial. lia. }
  set (value := vector_address (shifted_vector h used)) in *.
  destruct (ClightPrivateField.private_field_assignment (globalenv program) TraceWriteHeaderCall.write_all_func cont
    empty_env next jm view b ofs ofs t_iovec base_path Mptr (vector_repr h) value (iovec_member true) base_rhs value value F
    Private Sync Member FieldAddress eq_refl eq_refl eq_refl Lhs Rhs
    ltac:(destruct value; try contradiction; reflexivity) (JMeq_refl _)
    ltac:(destruct value; try contradiction; exact I)
    ltac:(apply TraceRecordWrite.scalar_round_trip; destruct value; try contradiction; reflexivity) Owned)
    as (after & Store & Synced & Ghost & Updated).
  exists after. split; [|refine (conj Synced (conj Ghost (conj _ Updated))); exact (scalar_frame _ _ _ _ _ _ _ _ _ _ _ _ Mptr Sync Lhs eq_refl Store)].
  eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Prefix Sync) | |reflexivity].
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [exact Store | |reflexivity].
  apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry after);
    [exact Synced | apply ClightLocal.step_skip_seq | exact (shared_snapshot_round_trip _ _ _ Synced)].
Qed.

Local Definition length_rhs := Ebinop Osub (Etempvar _t'5 tulong) (Etempvar _used tulong) tulong.
Definition after_partial_regs regs h := PTree.set _t'5 (word64 (vector_size h)) regs.

Local Lemma load_length_after_base jm h used b ofs F :
  app_pred (data_at Tsh t_iovec (after_base_contents h used) (Vptr b ofs) * F)%logic (m_phi jm) ->
  Mem.load Mint64 (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) = Some (word64 (vector_size h)).
Proof.
  intro Owned.
  assert (Member : field_compatible t_iovec len_path (Vptr b ofs)).
  { apply WritevMemory.iovec_fits.
    - exact (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Owned).
    - vm_compute. tauto. }
  assert (Fields : data_at Tsh t_iovec (after_base_contents h used) (Vptr b ofs) =
    (field_at Tsh t_iovec base_path (vector_address (shifted_vector h used)) (Vptr b ofs) *
     field_at Tsh t_iovec len_path (word64 (vector_size h)) (Vptr b ofs))%logic).
  { unfold_data_at (data_at Tsh t_iovec (after_base_contents h used) (Vptr b ofs)). reflexivity. }
  eapply (WritevMemory.readable_mapsto_load jm Tsh tulong Mint64);
    try reflexivity; try apply readable_share_top; try discriminate.
  rewrite Fields, (VST.msl.seplog.sepcon_comm (field_at Tsh t_iovec base_path _ _)), VST.msl.seplog.sepcon_assoc in Owned.
  eapply WritevMemory.from_frame; [|exact Owned].
  rewrite <- (@mapsto_field_at TraceWriteAll.CompSpecs Tsh t_iovec len_path
    (word64 (vector_size h)) (word64 (vector_size h)) (Vptr b ofs) eq_refl eq_refl Member (JMeq_refl _)).
  rewrite field_compatible_field_address by exact Member. apply VST.msl.seplog.derives_refl.
Qed.

Theorem linked_write_all_partial_reduces_length program caller regs jm view b ofs used h F :
  ProgramLink.linked = Some program -> vector_ok h -> 0 <= used < vector_size h ->
  regs ! _parts = Some (Vptr b ofs) -> regs ! _used = Some (word64 used) ->
  b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh t_iovec (after_base_contents h used) (Vptr b ofs) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (at_write_all_partial_length caller regs (m_dry jm), Some view) E0
      (WriteAllEntry.at_write_all_test caller (after_partial_regs regs h) (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    Mem.unchanged_on (fun a _ => a <> b) (m_dry jm) (m_dry after) /\
    app_pred (data_at Tsh t_iovec (vector_repr (shifted_vector h used)) (Vptr b ofs) * F)%logic (m_phi after).
Proof.
  intros Linked Vector Partial Parts Used Private Sync Owned.
  pose proof (vector_size_positive _ Vector) as Extent.
  assert (ReadLength : @Clight.eval_expr (globalenv program) empty_env regs (m_dry jm) (iovec_member false) (word64 (vector_size h))).
  { eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 8)) (bf := Full).
    - exact (eval_iovec_member program empty_env regs (m_dry jm) b ofs false Linked Parts).
    - eapply deref_loc_value with (chunk := Mint64); [reflexivity | exact (load_length_after_base _ _ _ _ _ _ Owned)]. }
  set (next := after_partial_regs regs h).
  set (write := State TraceWriteHeaderCall.write_all_func (Sassign (iovec_member false) length_rhs)
    (WriteAllAdvance.outer_cont caller) empty_env next (m_dry jm)).
  assert (Prefix : ProcessLinuxFile.unchanged_c_steps (globalenv program) (at_write_all_partial_length caller regs (m_dry jm)) write).
  { unfold at_write_all_partial_length, write. seq.
    control ltac:(eapply ClightLocal.step_set with (v := word64 (vector_size h)); exact ReadLength). skip.
    apply Relation_Operators.rt1n_refl. }
  assert (Member : field_compatible t_iovec len_path (Vptr b ofs)).
  { apply WritevMemory.iovec_fits.
    - exact (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Owned).
    - vm_compute. tauto. }
  assert (FieldAddress : field_address t_iovec len_path (Vptr b ofs) = Vptr b (Ptrofs.add ofs (Ptrofs.repr 8))).
  { rewrite field_compatible_field_address by exact Member. reflexivity. }
  assert (Lhs : @Clight.eval_lvalue (globalenv program) empty_env next (m_dry jm)
    (iovec_member false) b (Ptrofs.add ofs (Ptrofs.repr 8)) Full).
  { apply (eval_iovec_member program empty_env next (m_dry jm) b ofs false Linked).
    unfold next, after_partial_regs. now rewrite PTree.gso by discriminate. }
  set (value := word64 (vector_size h - used)).
  assert (Rhs : @Clight.eval_expr (globalenv program) empty_env next (m_dry jm) length_rhs value).
  { eapply eval_Ebinop with (v1 := word64 (vector_size h)) (v2 := word64 used).
    - apply eval_Etempvar, PTree.gss.
    - apply eval_Etempvar. unfold next, after_partial_regs. now rewrite PTree.gso by discriminate.
    - change (Some (Vlong (Int64.sub (Int64.repr (vector_size h)) (Int64.repr used))) = Some value).
      unfold Int64.sub. rewrite !Int64.unsigned_repr by rep_lia. reflexivity. }
  destruct (ClightPrivateField.private_field_assignment (globalenv program) TraceWriteHeaderCall.write_all_func
    (WriteAllAdvance.outer_cont caller) empty_env next jm view b ofs (Ptrofs.add ofs (Ptrofs.repr 8)) t_iovec len_path Mint64
    (after_base_contents h used) value (iovec_member false) length_rhs value value F
    Private Sync Member FieldAddress eq_refl eq_refl eq_refl Lhs Rhs eq_refl (JMeq_refl _) I
    (TraceRecordWrite.scalar_round_trip _ _ eq_refl) Owned) as (after & Store & Synced & Ghost & Updated).
  exists after. split.
  - eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Prefix Sync) | |reflexivity].
    eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [exact Store | |reflexivity].
    apply ProcessLinuxFile.unchanged_c_steps_view; [|exact Synced].
    control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
    control ltac:(apply ClightLocal.step_skip_loop2).
    apply Relation_Operators.rt1n_refl.
  - split; [exact Synced |]. split; [exact Ghost |].
    split; [exact (scalar_frame _ _ _ _ _ _ _ _ _ _ _ _ Mint64 Sync Lhs eq_refl Store)|].
    unfold value, shifted_vector in *. unfold vector_repr at 1.
    change ((data_at Tsh t_iovec (vector_address (advance_vector (Z.to_nat used) h),
      word64 (vector_size (advance_vector (Z.to_nat used) h))) (Vptr b ofs) * F)%logic (m_phi after)).
    rewrite vector_size_after by exact Partial. exact Updated.
Qed.

(* Normalize the actual post-write cursor. Completed descriptors stay
   owned in the prefix and exactly one pending descriptor is rewritten. *)
Theorem linked_write_all_short_scan_retests program caller jm rem view b table_ofs original F :
  let table := Vptr b table_ofs in
  ProgramLink.linked = Some program -> b <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  Forall vector_ok rem -> Zlength rem <= 1024 ->
  forall pre regs used,
    map vector_payload (pre ++ rem) = original ->
    0 <= used < Zlength (flatten rem) -> used <= Int64.max_unsigned ->
    regs ! _parts = Some (cursor table pre) -> regs ! _count = Some (count_val rem) ->
    regs ! _used = Some (word64 used) ->
    app_pred (descriptors table pre * (descriptors (cursor table pre) rem * F))%logic (m_phi jm) ->
    exists final pre' rem' regs',
      Smallstep.star ordinary_view_step (globalenv program)
        (at_write_all_scan caller regs (m_dry jm), Some view) E0
        (WriteAllEntry.at_write_all_test caller regs' (m_dry final), Some view) /\
      import_shared (Some view) (m_dry final) = Some (m_dry final) /\
      ghost_of (m_phi final) = ghost_of (m_phi jm) /\
      Mem.unchanged_on (fun a _ => a <> b) (m_dry jm) (m_dry final) /\
      1 <= Zlength rem' <= Zlength rem /\ cursor_ok original pre' rem' /\
      flatten rem' = skipn (Z.to_nat used) (flatten rem) /\
      regs' ! _fd = regs ! _fd /\
      regs' ! _parts = Some (cursor table pre') /\ regs' ! _count = Some (count_val rem') /\
      app_pred (descriptors table pre' * (descriptors (cursor table pre') rem' * F))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Private Current Vectors.
  set (table := Vptr b table_ofs).
  induction Vectors as [|h rem Vector Vectors IH]; intros CountBound pre regs used Order Range UsedBound Parts Count Used Own.
  - change (0 <= used < 0) in Range. lia.
  - set (pos := cursor table pre) in *.
    set (c := Zlength (h :: rem)) in *.
    set (ofs := Ptrofs.add table_ofs (Ptrofs.repr (16 * Zlength pre))).
    assert (At : pos = Vptr b ofs) by reflexivity.
    assert (CountShape : c = 1 + Zlength rem) by (unfold c; rewrite Zlength_cons; lia).
    pose proof (Zlength_nonneg rem) as CountNonneg.
    assert (CountRange : 1 <= c <= 1024) by lia.
    pose proof (vector_size_positive _ Vector) as LengthRange.
    assert (BytesShape : Zlength (flatten (h :: rem)) = vector_size h + Zlength (flatten rem))
      by (rewrite flatten_cons, Zlength_app; reflexivity).
    set (keep := (descriptors table pre * (descriptors (offset_val 16 pos) rem * F))%logic).
    assert (Head : app_pred (data_at Tsh t_iovec (vector_repr h) (Vptr b ofs) * keep)%logic (m_phi jm)).
    { unfold keep. rewrite <- At. eapply WritevMemory.use_derives; [|exact Own]. cbn [descriptors]. cancel. }
    rewrite At in Parts.
    destruct (Z_lt_ge_dec used (vector_size h)) as [Partial | Whole].
    + assert (Short : 0 <= used < vector_size h) by lia.
      pose proof (linked_write_all_scan_reaches_partial_update program caller regs jm b ofs c used h keep
        Linked CountRange Vector Short Count Parts Used Head) as Exit.
      set (tested := partial_test_regs regs h) in *.
      assert (Parts1 : tested ! _parts = Some (Vptr b ofs)).
      { unfold tested, partial_test_regs, WriteAllAdvance.tested_regs. do 2 (rewrite PTree.gso by discriminate). exact Parts. }
      assert (Used1 : tested ! _used = Some (word64 used)).
      { unfold tested, partial_test_regs, WriteAllAdvance.tested_regs. do 2 (rewrite PTree.gso by discriminate). exact Used. }
      destruct (linked_write_all_partial_moves_base program caller tested jm view b ofs used h keep
        Linked Vector Short Parts1 Used1 Private Current Head) as (middle & Move & Sync1 & Ghost1 & Keep1 & Moved).
      set (middle_regs := after_base_regs tested h) in *.
      assert (Parts2 : middle_regs ! _parts = Some (Vptr b ofs)) by (unfold middle_regs, after_base_regs; now rewrite PTree.gso by discriminate).
      assert (Used2 : middle_regs ! _used = Some (word64 used)) by (unfold middle_regs, after_base_regs; now rewrite PTree.gso by discriminate).
      destruct (linked_write_all_partial_reduces_length program caller middle_regs middle view b ofs used h keep
        Linked Vector Short Parts2 Used2 Private Sync1 Moved) as (final & Reduce & Sync2 & Ghost2 & Keep2 & Updated).
      set (rem' := shifted_vector h used :: rem).
      set (regs' := after_partial_regs middle_regs h) in *.
      assert (Retained : cursor_ok original pre rem').
      { split.
        - unfold rem', shifted_vector, advance_vector. rewrite map_app in *. exact Order.
        - unfold rem', shifted_vector. constructor; [|exact Vectors]. apply advance_vector_ok; [exact Vector |].
          unfold vector_size in Short. rewrite Zlength_correct in Short. lia. }
      assert (Remains : Zlength rem' = c).
      { unfold rem', c. now rewrite !Zlength_cons. }
      assert (Suffix : flatten rem' = skipn (Z.to_nat used) (flatten (h :: rem))) by (symmetry; now apply consumed_part).
      assert (FdReg : regs' ! _fd = regs ! _fd).
      { unfold regs', middle_regs, tested, after_partial_regs, after_base_regs, partial_test_regs, WriteAllAdvance.tested_regs.
        do 4 (rewrite PTree.gso by discriminate). reflexivity. }
      assert (PartReg : regs' ! _parts = Some pos).
      { unfold regs', after_partial_regs. rewrite PTree.gso by discriminate. now rewrite At. }
      assert (CountReg : regs' ! _count = Some (count_val rem')).
      { unfold regs', middle_regs, tested, after_partial_regs, after_base_regs, partial_test_regs, WriteAllAdvance.tested_regs.
        do 4 (rewrite PTree.gso by discriminate). unfold count_val in *. now rewrite Remains. }
      exists final, pre, rem', regs'. split.
      { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Exit Current) | |reflexivity].
        eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Move | exact Reduce | reflexivity]. }
      split; [exact Sync2 |]. split; [now rewrite Ghost2, Ghost1 |].
      split; [exact (Mem.unchanged_on_trans _ _ _ _ Keep1 Keep2)|].
      split; [rewrite Remains; lia |].
      refine (conj Retained (conj Suffix (conj FdReg (conj PartReg (conj CountReg _))))).
      unfold keep in Updated. rewrite <- At in Updated. eapply WritevMemory.use_derives; [|exact Updated].
      unfold rem'. fold pos. cbn [descriptors]. cancel.
    + pose proof (linked_write_all_scan_consumes_front program caller regs jm b ofs c used h keep
        Linked CountRange Vector ltac:(lia) Count Parts Used Head) as Consume.
      set (pre1 := pre ++ [h]).
      set (regs1 := after_scan_consume_regs regs b ofs c used (vector_size h)) in *.
      assert (Cursor : cursor table pre1 = offset_val 16 pos) by (unfold pre1; apply cursor_snoc).
      assert (PartReg : regs1 ! _parts = Some (cursor table pre1)).
      { rewrite Cursor, At. unfold regs1, after_scan_consume_regs. rewrite PTree.gso by discriminate. apply PTree.gss. }
      assert (CountReg : regs1 ! _count = Some (count_val rem)).
      { unfold regs1, after_scan_consume_regs, count_val. rewrite PTree.gss. replace (c - 1) with (Zlength rem) by lia. reflexivity. }
      assert (UsedReg : regs1 ! _used = Some (word64 (used - vector_size h))).
      { unfold regs1, after_scan_consume_regs. do 2 (rewrite PTree.gso by discriminate). apply PTree.gss. }
      assert (FdReg : regs1 ! _fd = regs ! _fd).
      { unfold regs1, after_scan_consume_regs, WriteAllAdvance.tested_regs. do 6 (rewrite PTree.gso by discriminate). reflexivity. }
      assert (Order1 : map vector_payload (pre1 ++ rem) = original) by (unfold pre1; now rewrite <- app_assoc).
      assert (Own1 : app_pred (descriptors table pre1 * (descriptors (cursor table pre1) rem * F))%logic (m_phi jm)).
      { rewrite Cursor. unfold pre1. rewrite descriptors_append by exact I.
        unfold keep in Head. rewrite <- At in Head. eapply WritevMemory.use_derives; [|exact Head].
        fold pos. cbn [descriptors]. cancel. }
      destruct (IH ltac:(lia) pre1 regs1 (used - vector_size h) Order1 ltac:(lia) ltac:(lia)
        PartReg CountReg UsedReg Own1)
        as (final & pre' & rem' & regs' & Later & Synced & Ghost & Keep & RemainRange & Retained & Suffix & FdReg' & Parts' & Count' & Owned).
      exists final, pre', rem', regs'. split.
      { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0);
          [exact (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Consume Current) | exact Later | reflexivity]. }
      split; [exact Synced |]. split; [exact Ghost |]. split; [exact Keep |]. split; [lia |]. split; [exact Retained |].
      split; [rewrite consumed_front by lia; exact Suffix |].
      rewrite FdReg' in *. rewrite FdReg in *. exact (conj eq_refl (conj Parts' (conj Count' Owned))).
Qed.
