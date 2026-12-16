From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore TraceClight TraceWriteAll WriteAllEntry.
From SemFlow Require ClightLocal ProcessLinuxFile ProcessWritev ProgramLink TraceWriteHeaderCall WritevMemory.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.

Local Definition advance_tail :=
  match WriteAllEntry.after_write_pair with Ssequence _ (Ssequence _ (Ssequence _ tail)) => tail | _ => Sskip end.
Local Definition scan_loop := match advance_tail with Ssequence loop _ => loop | _ => Sskip end.
Local Definition scan_body := match scan_loop with Sloop body _ => body | _ => Sskip end.
Local Definition after_scan := match advance_tail with Ssequence _ tail => tail | _ => Sskip end.
Local Definition outer_cont caller := Kloop1 WriteAllEntry.loop_body Sskip (WriteAllEntry.loop_cont caller).
Local Definition after_write_count regs n := PTree.set _n (word64 n) (PTree.set _t'1 (word64 n) regs).
Definition after_positive_write_regs regs n := PTree.set _used (word64 n) (after_write_count regs n).
Definition at_write_all_scan caller regs m := State TraceWriteHeaderCall.write_all_func scan_loop
  (Kseq after_scan (outer_cont caller)) empty_env regs m.

Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem linked_write_all_positive_reaches_scan ge caller regs n m :
  0 < n <= Int64.max_signed ->
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (word64 n) (writev_cont caller regs) m)
    (at_write_all_scan caller (after_positive_write_regs regs n) m).
Proof.
  intro Range.
  assert (Signed : Int64.signed (Int64.repr n) = n) by (apply Int64.signed_repr; rep_lia).
  assert (Negative : Int64.lt (Int64.repr n) Int64.zero = false).
  { unfold Int64.lt. rewrite Signed, Int64.signed_zero. destruct zlt; lia || reflexivity. }
  assert (Nonzero : Int64.eq (Int64.repr n) Int64.zero = false).
  { apply Int64.eq_false. intro Zero. rewrite Zero, Int64.signed_zero in Signed. lia. }
  unfold writev_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_set with (v := word64 n); apply eval_Etempvar, PTree.gss). skip.
  seq. control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := word64 n) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss | constructor
      | change (Some (Val.of_bool (Int64.lt (Int64.repr n) Int64.zero)) = Some (Vint Int.zero)); now rewrite Negative]
    | reflexivity]). skip.
  seq. control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := word64 n) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss | constructor
      | change (Some (Val.of_bool (Int64.eq (Int64.repr n) Int64.zero)) = Some (Vint Int.zero)); now rewrite Nonzero]
    | reflexivity]). skip.
  seq. control ltac:(eapply ClightLocal.step_set with (v := word64 n);
    eapply eval_Ecast with (v1 := word64 n); [apply eval_Etempvar, PTree.gss | reflexivity]). skip.
  seq. apply Relation_Operators.rt1n_refl.
Qed.

Definition scan_finished_regs regs := PTree.set _t'4 (Vint Int.zero) regs.

Theorem linked_write_all_empty_scan_retests ge caller regs m :
  regs ! _count = Some (Vint Int.zero) ->
  ProcessLinuxFile.unchanged_c_steps ge (at_write_all_scan caller regs m)
    (at_write_all_test caller (scan_finished_regs regs) m).
Proof.
  intro Count. unfold at_write_all_scan.
  control ltac:(apply ClightLocal.step_loop). do 2 seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.zero);
      [now apply eval_Etempvar | constructor | reflexivity] | reflexivity]).
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); constructor). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]).
  control ltac:(apply ClightLocal.step_break_seq).
  control ltac:(apply ClightLocal.step_break_loop1). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.zero);
      [apply eval_Etempvar; now rewrite PTree.gso by discriminate | constructor | reflexivity] | reflexivity]).
  control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
  control ltac:(apply ClightLocal.step_skip_loop2).
  apply Relation_Operators.rt1n_refl.
Qed.

Local Definition length_expr :=
  Efield (Ederef (Ebinop Oadd (Etempvar _parts (tptr t_iovec))
    (Econst_int Int.zero tint) (tptr t_iovec)) t_iovec) _iov_len tulong.

Local Lemma linked_iovec_fields program : ProgramLink.linked = Some program -> exists co,
  (genv_cenv (globalenv program)) ! _iovec = Some co /\
  Ctypes.field_offset (globalenv program) _iov_len (co_members co) = Errors.OK (8, Full) /\
  @Ctypes.sizeof (globalenv program) t_iovec = 16.
Proof.
  intro Linked. pose proof (ProcessWritev.linked_iovec_layout _ Linked) as Layout.
  unfold ProcessWritev.iovec_layout, ProcessWritev.linux_iovec_layout in Layout.
  destruct ((prog_comp_env program) ! _iovec) as [co |] eqn:Composite; [|discriminate].
  cbn in Layout. injection Layout as Size _ Offset.
  exists co. split; [exact Composite |]. split; [exact Offset |].
  change (match (prog_comp_env program) ! _iovec with Some cp => co_sizeof cp | None => 0 end = 16).
  now rewrite Composite.
Qed.

Local Lemma eval_vector_length program regs jm b ofs h F :
  ProgramLink.linked = Some program -> regs ! _parts = Some (Vptr b ofs) -> vector_ok h ->
  app_pred (data_at Tsh t_iovec (vector_repr h) (Vptr b ofs) * F)%logic (m_phi jm) ->
  @Clight.eval_expr (globalenv program) empty_env regs (m_dry jm) length_expr (word64 (vector_size h)).
Proof.
  intros Linked Parts Vector Owned.
  destruct (linked_iovec_fields _ Linked) as (co & Composite & Offset & Size).
  destruct (WritevMemory.iovec_load _ _ _ _ _ Vector Owned) as (Bounds & _ & Load).
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 8)) (bf := Full).
  - eapply eval_Efield_struct with (id := _iovec) (co := co) (ofs := ofs) (delta := 8).
    + eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full); [|apply deref_loc_copy; reflexivity].
      eapply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b ofs) (v2 := Vint Int.zero).
      * now apply eval_Etempvar.
      * constructor.
      * change (Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof (globalenv program) t_iovec))
          (Ptrofs.of_ints Int.zero)))) = Some (Vptr b ofs)).
        rewrite Size. change (Ptrofs.mul (Ptrofs.repr 16) (Ptrofs.of_ints Int.zero)) with Ptrofs.zero.
        now rewrite Ptrofs.add_zero.
    + reflexivity.
    + exact Composite.
    + exact Offset.
  - eapply deref_loc_value with (chunk := Mint64); [reflexivity |].
    change (Mem.load Mint64 (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 8))) =
      Some (word64 (vector_size h))).
    unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr 8) by rep_lia.
    rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range ofs); lia).
    exact Load.
Qed.

Local Definition tested_regs regs len (consume : bool) :=
  PTree.set _t'4 (Val.of_bool consume) (PTree.set _t'8 (word64 len) regs).
Definition after_scan_consume_regs regs b ofs c used len :=
  PTree.set _count (Vint (Int.repr (c - 1)))
    (PTree.set _parts (Vptr b (Ptrofs.add ofs (Ptrofs.repr 16)))
      (PTree.set _used (word64 (used - len)) (PTree.set _t'7 (word64 len) (tested_regs regs len true)))).

Theorem linked_write_all_scan_consumes_front program caller regs jm b ofs c used h F :
  ProgramLink.linked = Some program -> 1 <= c <= 1024 -> vector_ok h ->
  vector_size h <= used <= Int64.max_unsigned ->
  regs ! _count = Some (Vint (Int.repr c)) -> regs ! _parts = Some (Vptr b ofs) ->
  regs ! _used = Some (word64 used) ->
  app_pred (data_at Tsh t_iovec (vector_repr h) (Vptr b ofs) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_write_all_scan caller regs (m_dry jm))
    (at_write_all_scan caller (after_scan_consume_regs regs b ofs c used (vector_size h)) (m_dry jm)).
Proof.
  intros Linked CountBounds Vector UsedBounds Count Parts Used Owned.
  pose proof (vector_size_positive _ Vector) as LengthBounds.
  destruct (linked_iovec_fields _ Linked) as (co & Composite & Offset & Size).
  pose proof (eval_vector_length _ _ _ _ _ _ _ Linked Parts Vector Owned) as Load.
  assert (Nonzero : Int.eq (Int.repr c) Int.zero = false).
  { apply Int.eq_false. intro Zero. apply (f_equal Int.signed) in Zero.
    rewrite Int.signed_repr, Int.signed_zero in Zero by rep_lia. lia. }
  unfold at_write_all_scan.
  control ltac:(apply ClightLocal.step_loop). do 2 seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_Ebinop with (v1 := Vint (Int.repr c)) (v2 := Vint Int.zero);
      [now apply eval_Etempvar | constructor
      | change (Some (Val.of_bool (negb (Int.eq (Int.repr c) Int.zero))) = Some Vtrue); now rewrite Nonzero]
    | reflexivity]).
  seq. control ltac:(eapply ClightLocal.step_set with (v := word64 (vector_size h)); exact Load). skip.
  control ltac:(eapply ClightLocal.step_set with (v := Vtrue);
    eapply eval_Ecast with (v1 := Vtrue); [|reflexivity];
    eapply eval_Ebinop with (v1 := word64 used) (v2 := word64 (vector_size h));
    [apply eval_Etempvar; now rewrite PTree.gso by discriminate | apply eval_Etempvar, PTree.gss
    | change (Some (Val.of_bool (negb (Int64.ltu (Int64.repr used) (Int64.repr (vector_size h))))) = Some Vtrue);
      unfold Int64.ltu; rewrite !Int64.unsigned_repr by lia; destruct zlt; [lia | reflexivity]]).
  skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [apply eval_Etempvar, PTree.gss | reflexivity]). skip.
  do 2 seq.
  control ltac:(eapply ClightLocal.step_set with (v := word64 (vector_size h));
    eapply eval_vector_length; [exact Linked | rewrite !PTree.gso by discriminate; exact Parts | exact Vector | exact Owned]). skip.
  control ltac:(eapply ClightLocal.step_set with (v := word64 (used - vector_size h));
    eapply eval_Ebinop with (v1 := word64 used) (v2 := word64 (vector_size h));
    [apply eval_Etempvar; rewrite !PTree.gso by discriminate; exact Used | apply eval_Etempvar, PTree.gss
    | change (Some (Vlong (Int64.sub (Int64.repr used) (Int64.repr (vector_size h)))) = Some (word64 (used - vector_size h)));
      unfold Int64.sub; rewrite !Int64.unsigned_repr by lia; reflexivity]). skip.
  seq.
  control ltac:(eapply ClightLocal.step_set with (v := Vptr b (Ptrofs.add ofs (Ptrofs.repr 16)));
    eapply eval_Ebinop with (v1 := Vptr b ofs) (v2 := Vint Int.one);
    [apply eval_Etempvar; rewrite !PTree.gso by discriminate; exact Parts | constructor
    | change (Some (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof (globalenv program) t_iovec))
          (Ptrofs.of_ints Int.one)))) = Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr 16)))); rewrite Size; reflexivity]). skip.
  control ltac:(eapply ClightLocal.step_set with (v := Vint (Int.repr (c - 1)));
    eapply eval_Ebinop with (v1 := Vint (Int.repr c)) (v2 := Vint Int.one);
    [apply eval_Etempvar; rewrite !PTree.gso by discriminate; exact Count | constructor
    | change (Some (Vint (Int.sub (Int.repr c) Int.one)) = Some (Vint (Int.repr (c - 1))));
      unfold Int.sub; rewrite Int.unsigned_repr by rep_lia; reflexivity]).
  control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
  control ltac:(apply ClightLocal.step_skip_loop2).
  apply Relation_Operators.rt1n_refl.
Qed.

(* The descriptors and payloads stay owned by the caller when a whole
   transfer advances the cursor without rewriting any vector entries. *)
Theorem linked_write_all_scan_exhausts_vectors program caller jm rem :
  ProgramLink.linked = Some program ->
  Forall vector_ok rem -> Zlength rem <= 1024 -> Zlength (flatten rem) <= Int64.max_unsigned ->
  forall regs pos F, isptr pos ->
    regs ! _parts = Some pos -> regs ! _count = Some (count_val rem) ->
    regs ! _used = Some (word64 (Zlength (flatten rem))) ->
    app_pred (descriptors pos rem * F)%logic (m_phi jm) ->
  exists regs',
    ProcessLinuxFile.unchanged_c_steps (globalenv program)
      (at_write_all_scan caller regs (m_dry jm))
      (at_write_all_test caller regs' (m_dry jm)) /\
    regs' ! _count = Some (Vint Int.zero).
Proof.
  intros Linked Vectors. induction Vectors as [|h rem Vector Vectors IH];
    intros CountBound ByteBound regs pos F Pointer Parts Count Used Own.
  - change (regs ! _count = Some (Vint Int.zero)) in Count.
    exists (scan_finished_regs regs). split; [now apply linked_write_all_empty_scan_retests |].
    unfold scan_finished_regs. now rewrite PTree.gso by discriminate.
  - destruct pos as [| | | | |b ofs]; try contradiction.
    set (c := Zlength (h :: rem)) in *.
    set (n := Zlength (flatten (h :: rem))) in *.
    pose proof (Zlength_nonneg rem) as CountNonneg.
    pose proof (Zlength_nonneg (flatten rem)) as BytesNonneg.
    pose proof (vector_size_positive _ Vector) as LengthBounds.
    assert (CountShape : c = 1 + Zlength rem) by (unfold c; rewrite Zlength_cons; lia).
    assert (ByteShape : n = vector_size h + Zlength (flatten rem)).
    { unfold n. rewrite flatten_cons, Zlength_app. reflexivity. }
    cbn [descriptors] in Own. rewrite VST.msl.seplog.sepcon_assoc in Own.
    pose proof (linked_write_all_scan_consumes_front program caller regs jm b ofs c n h _
      Linked ltac:(lia) Vector ltac:(lia) Count Parts Used Own) as Step.
    set (regs1 := after_scan_consume_regs regs b ofs c n (vector_size h)) in *.
    assert (NewParts : regs1 ! _parts = Some (offset_val 16 (Vptr b ofs))).
    { unfold regs1, after_scan_consume_regs. rewrite PTree.gso by discriminate. apply PTree.gss. }
    assert (NewCount : regs1 ! _count = Some (count_val rem)).
    { unfold regs1, after_scan_consume_regs, count_val. rewrite PTree.gss. replace (c - 1) with (Zlength rem) by lia. reflexivity. }
    assert (NewUsed : regs1 ! _used = Some (word64 (Zlength (flatten rem)))).
    { unfold regs1, after_scan_consume_regs. do 2 (rewrite PTree.gso by discriminate). rewrite PTree.gss.
      replace (n - vector_size h) with (Zlength (flatten rem)) by lia. reflexivity. }
    assert (Remaining : app_pred (descriptors (offset_val 16 (Vptr b ofs)) rem *
      (data_at Tsh t_iovec (vector_repr h) (Vptr b ofs) * F))%logic (m_phi jm)).
    { rewrite <- !VST.msl.seplog.sepcon_assoc, (VST.msl.seplog.sepcon_comm (descriptors _ _) (data_at _ _ _ _)), VST.msl.seplog.sepcon_assoc. exact Own. }
    destruct (IH ltac:(lia) ltac:(lia) regs1 (offset_val 16 (Vptr b ofs)) _ I NewParts NewCount NewUsed Remaining) as (regs' & Later & Zero).
    exists regs'. split; [|exact Zero].
    apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Step | exact Later].
Qed.

Theorem linked_write_all_full_reply_returns_success program caller regs jm pos rem F :
  ProgramLink.linked = Some program -> is_call_cont caller -> isptr pos ->
  Forall vector_ok rem -> Zlength rem <= 1024 -> 0 < Zlength (flatten rem) <= Int64.max_signed ->
  regs ! _parts = Some pos -> regs ! _count = Some (count_val rem) ->
  app_pred (descriptors pos rem * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate (word64 (Zlength (flatten rem))) (writev_cont caller regs) (m_dry jm))
    (Returnstate (Vint Int.zero) caller (m_dry jm)).
Proof.
  intros Linked Caller Pointer Vectors CountBound ByteBound Parts Count Own.
  set (n := Zlength (flatten rem)) in *.
  pose proof (linked_write_all_positive_reaches_scan (globalenv program) caller regs n (m_dry jm) ByteBound) as First.
  set (next := after_positive_write_regs regs n) in *.
  assert (NextParts : next ! _parts = Some pos).
  { unfold next, after_positive_write_regs, after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Parts. }
  assert (NextCount : next ! _count = Some (count_val rem)).
  { unfold next, after_positive_write_regs, after_write_count. do 3 (rewrite PTree.gso by discriminate). exact Count. }
  assert (NextUsed : next ! _used = Some (word64 n)) by (unfold next, after_positive_write_regs; apply PTree.gss).
  assert (Unsigned : n <= Int64.max_unsigned) by rep_lia.
  destruct (linked_write_all_scan_exhausts_vectors program caller jm rem Linked Vectors CountBound Unsigned
    next pos F Pointer NextParts NextCount NextUsed Own) as (done_regs & Scan & Zero).
  apply clos_rt_rt1n.
  eapply rt_trans with (y := at_write_all_scan caller next (m_dry jm)); [now apply clos_rt1n_rt |].
  eapply rt_trans with (y := at_write_all_test caller done_regs (m_dry jm)); [now apply clos_rt1n_rt |].
  apply clos_rt1n_rt. now apply linked_write_all_exhausted_returns_success.
Qed.
