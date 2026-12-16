From Coq Require Import Lia Relation_Operators Operators_Properties Strings.Ascii.
From VST.floyd Require Import proofauto.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigNumber ConfigNumberEntry ConfigNumberMemory ConfigNumberOperands
  ConfigReadStart ConfigReadTokenControl ConfigReadReportIO MainReadParser ProcessCore ProcessInput.
From SemFlow Require ClightLocal ProgramLink.

Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition set_flag dst := Sset dst (Econst_int Int.one tint).
Definition set_bool_test dst check := Sset dst (Ecast check tbool).
Definition load_end dst := Sset dst (Evar _end uchar_ptr).
Definition read_errno := Sset _t'10 (Ederef (Etempvar _t'3 (tptr tint)) tint).
Definition errno_is_set := Ebinop Cop.One (Etempvar _t'10 tint) (Econst_int Int.zero tint) tint.
Definition text_matches_end := Ebinop Cop.Oeq (Etempvar _text uchar_ptr) (Etempvar _t'11 uchar_ptr) tint.
Definition check_number_start := Sifthenelse errno_is_set (set_flag _t'4)
  (Ssequence (load_end _t'11) (set_bool_test _t'4 text_matches_end)).
Definition byte_of_end := Sset _t'9 (Ederef (Etempvar _t'8 uchar_ptr) tuchar).
Definition nonzero_end_byte := Ebinop Cop.One (Etempvar _t'9 tuchar) (Econst_int Int.zero tint) tint.
Definition check_number_tail := Sifthenelse (Etempvar _t'4 tint) (set_flag _t'5)
  (Ssequence (load_end _t'8) (Ssequence byte_of_end (set_bool_test _t'5 nonzero_end_byte))).
Definition compare_bound op bound := Ebinop op (Etempvar _value tlong) (Etempvar bound tint) tint.
Definition check_bound prior dst op bound := Sifthenelse (Etempvar prior tint) (set_flag dst)
  (set_bool_test dst (compare_bound op bound)).
Definition check_number_lower := check_bound _t'5 _t'6 Cop.Olt _min.
Definition check_number_upper := check_bound _t'6 _t'7 Cop.Ogt _max.
Definition return_number (ok : bool) := Sreturn (Some (Econst_int (if ok then Int.one else Int.zero) tint)).
Definition check_number_reject := Sifthenelse (Etempvar _t'7 tint) (return_number false) Sskip.
Definition store_number := Sassign (Ederef (Etempvar _out (tptr tint)) tint) (Ecast (Etempvar _value tlong) tint).
Definition accept_number := Ssequence store_number (return_number true).

Theorem number_checks_generated : check_decimal_stmt = Ssequence
  (Ssequence (Ssequence (Ssequence (Ssequence
    (Ssequence (number_errno_stmt _t'3) (Ssequence read_errno check_number_start)) check_number_tail)
    check_number_lower) check_number_upper) check_number_reject) accept_number.
Proof. reflexivity. Qed.

Definition before_first_check src lo hi out ep value err :=
  PTree.set _t'10 (Vint err) (PTree.set _t'3 ep (PTree.set _value (Vlong (Int64.repr value))
    (PTree.set _t'2 (Vlong (Int64.repr value)) (PTree.set _t'1 ep (number_temps src lo hi out))))).
Definition number_check_cont k := Clight.Kseq check_number_tail (Clight.Kseq check_number_lower
  (Clight.Kseq check_number_upper (Clight.Kseq check_number_reject (Clight.Kseq accept_number k)))).

Local Ltac errno_step rule := eapply next; [apply ErrnoOrdinary; rule |].
Local Ltac ordinary rule := eapply next; [rule |].
Local Ltac load_temp := apply eval_Etempvar; repeat rewrite PTree.gso by discriminate; apply PTree.gss.

Theorem number_errno_suffix program ep src b lo hi out k m value err :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> isptr ep -> Mem.loadv Mint32 m ep = Some (Vint err) ->
  errno_c_steps ge ep (Clight.Returnstate (Vlong (Int64.repr value)) (number_strtol_cont b src lo hi out ep k) m)
    (Clight.State linked_number check_number_start (number_check_cont k) (number_env b)
      (before_first_check src lo hi out ep value err) m).
Proof.
  cbn zeta. intros Linked Ptr ReadErrno.
  pose proof linked_number_definitions as Sites. rewrite Linked in Sites. destruct Sites as (_ & Err & _).
  destruct (defmap_callable _ _ _ Err) as (loc & Symbol & Found).
  unfold number_strtol_cont, after_strtol. errno_step ltac:(apply ClightLocal.step_returnstate).
  errno_step ltac:(apply ClightLocal.step_skip_seq). unfold save_decimal_stmt.
  errno_step ltac:(apply ClightLocal.step_set; apply eval_Etempvar, PTree.gss).
  errno_step ltac:(apply ClightLocal.step_skip_seq). rewrite number_checks_generated.
  do 6 (errno_step ltac:(apply ClightLocal.step_seq)). unfold number_errno_stmt.
  errno_step ltac:(eapply ClightLocal.step_call with (vf := Vptr loc Ptrofs.zero) (vargs := []);
    [reflexivity | |apply eval_Enil | exact Found | reflexivity];
    eapply eval_Elvalue with (loc := loc) (ofs := Ptrofs.zero) (bf := Full);
    [apply eval_Evar_global; [reflexivity | exact Symbol] | apply deref_loc_reference; reflexivity]).
  eapply next; [apply ErrnoResolve |]. errno_step ltac:(apply ClightLocal.step_returnstate).
  errno_step ltac:(apply ClightLocal.step_skip_seq). errno_step ltac:(apply ClightLocal.step_seq).
  unfold read_errno. destruct ep as [| | | | |eb eo] eqn:Ep; try contradiction.
  errno_step ltac:(apply ClightLocal.step_set; eapply eval_Elvalue with (loc := eb) (ofs := eo) (bf := Full);
    [apply eval_Ederef, eval_Etempvar, PTree.gss | eapply deref_loc_value; [reflexivity | exact ReadErrno]]).
  errno_step ltac:(apply ClightLocal.step_skip_seq). apply done.
Qed.

Theorem number_reloads_errno program pid p w src b lo hi out k m value err :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  ProgramLink.linked = Some program -> isptr ep -> Mem.loadv Mint32 m ep = Some (Vint err) ->
  report_c_steps ge pid p w (Clight.Returnstate (Vlong (Int64.repr value)) (number_strtol_cont b src lo hi out ep k) m)
    (Clight.State linked_number check_number_start (number_check_cont k) (number_env b)
      (before_first_check src lo hi out ep value err) m).
Proof.
  cbn zeta. intros Linked Ptr ReadErrno. apply errno_steps_are_report_steps.
  now apply number_errno_suffix.
Qed.

Local Lemma load_local_end ge b te m finish : Mem.loadv Mptr m (Vptr b Ptrofs.zero) = Some finish ->
  Clight.eval_expr ge (number_env b) te m (Evar _end uchar_ptr) finish.
Proof.
  intro Load. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_local, PTree.gss.
  - eapply deref_loc_value; [reflexivity | exact Load].
Qed.

Local Lemma eval_errno_set ge ve te m err : PTree.get _t'10 te = Some (Vint err) ->
  Clight.eval_expr ge ve te m errno_is_set (Val.of_bool (negb (Int.eq err Int.zero))).
Proof.
  intro Load. unfold errno_is_set. eapply eval_Ebinop with (v1 := Vint err) (v2 := Vint Int.zero).
  - now apply eval_Etempvar.
  - apply eval_Econst_int.
  - reflexivity.
Qed.

Local Lemma end_pointer_integer_test ge ve te m src cut :
  PTree.get _text te = Some src -> PTree.get _t'11 te = Some (strtol_end src cut) ->
  pointer_test m src true -> pointer_test m (strtol_end src cut) true -> Z.of_nat cut < Ptrofs.modulus ->
  Clight.eval_expr ge ve te m text_matches_end (Val.of_bool (Nat.eqb cut O)).
Proof.
  intros Text End BeginWeak EndWeak Bound.
  unfold text_matches_end. eapply eval_Ebinop with (v1 := src) (v2 := strtol_end src cut);
    [now apply eval_Etempvar | now apply eval_Etempvar |].
  destruct BeginWeak as [[_ Contra] | (b & pos & -> & _ & Source)]; [discriminate Contra |].
  destruct EndWeak as [[_ Contra] | (eb & eo & Equal & _ & Target)]; [discriminate Contra |].
  unfold strtol_end in Equal. cbn [offset_val] in Equal. injection Equal as <- <-.
  set (offset := Ptrofs.add pos (Ptrofs.repr (Z.of_nat cut))) in *.
  change (option_map Val.of_bool (if eq_block b b then
    if andb (Mem.weak_valid_pointer m b (Ptrofs.unsigned pos)) (Mem.weak_valid_pointer m b (Ptrofs.unsigned offset))
      then Some (Ptrofs.eq pos offset) else None
    else if andb (Mem.valid_pointer m b (Ptrofs.unsigned pos)) (Mem.valid_pointer m b (Ptrofs.unsigned offset))
      then Some false else None) = Some (Val.of_bool (Nat.eqb cut O))).
  unfold eq_block. destruct (peq b b); [|contradiction]. rewrite Source, Target. cbn [andb option_map].
  assert (Offsets : Ptrofs.eq pos offset = Nat.eqb cut O); [|now rewrite Offsets].
  destruct (Nat.eqb_spec cut O) as [-> | Nonempty].
  - unfold offset. cbn [Z.of_nat]. change (Ptrofs.repr 0) with Ptrofs.zero.
    rewrite Ptrofs.add_zero. apply Ptrofs.eq_true.
  - apply Ptrofs.eq_false. intro Equal. apply (f_equal (fun x => Ptrofs.sub x pos)) in Equal.
    unfold offset in Equal. rewrite Ptrofs.sub_add_l, !Ptrofs.sub_idem, Ptrofs.add_zero_l in Equal.
    apply (f_equal Ptrofs.unsigned) in Equal.
    rewrite Ptrofs.unsigned_zero, Ptrofs.unsigned_repr in Equal by rep_lia. lia.
Qed.

Local Lemma bool_cast ge ve te m e flag :
  typeof e = tint -> Clight.eval_expr ge ve te m e (Val.of_bool flag) ->
  Clight.eval_expr ge ve te m (Ecast e tbool) (Val.of_bool flag).
Proof. intros Typed Eval. eapply eval_Ecast; [exact Eval | rewrite Typed; now destruct flag]. Qed.

Definition set_number_start te src cut err :=
  PTree.set _t'4 (Val.of_bool (bad_number_start cut err))
    (if Int.eq err Int.zero then PTree.set _t'11 (strtol_end src cut) te else te).

Local Lemma number_checks_start ge b te k m src cut err :
  PTree.get _text te = Some src -> PTree.get _t'10 te = Some (Vint err) ->
  Mem.loadv Mptr m (Vptr b Ptrofs.zero) = Some (strtol_end src cut) ->
  pointer_test m src true -> pointer_test m (strtol_end src cut) true -> Z.of_nat cut < Ptrofs.modulus ->
  ordinary_steps ge (Clight.State linked_number check_number_start k (number_env b) te m)
    (Clight.State linked_number Sskip k (number_env b) (set_number_start te src cut err) m).
Proof.
  intros Text Err End Begin Finish Bound. unfold check_number_start, set_number_start, bad_number_start.
  ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := negb (Int.eq err Int.zero))
    (v1 := Val.of_bool (negb (Int.eq err Int.zero))); [exact (eval_errno_set ge _ _ _ _ Err) | destruct (Int.eq err Int.zero); reflexivity]).
  destruct (Int.eq err Int.zero) eqn:NoError; cbn [negb orb].
  - ordinary ltac:(apply ClightLocal.step_seq). unfold load_end.
    ordinary ltac:(eapply ClightLocal.step_set; exact (load_local_end ge b te m _ End)).
    ordinary ltac:(apply ClightLocal.step_skip_seq). unfold set_bool_test.
    ordinary ltac:(eapply ClightLocal.step_set; apply bool_cast; [reflexivity |]).
    2: apply done. eapply (end_pointer_integer_test ge _ _ _ src cut);
      [now rewrite PTree.gso by discriminate | apply PTree.gss | exact Begin | exact Finish | exact Bound].
  - unfold set_flag. ordinary ltac:(apply ClightLocal.step_set, eval_Econst_int). apply done.
Qed.

Local Lemma eval_end_byte ge ve te m finish c :
  PTree.get _t'8 te = Some finish -> isptr finish -> Mem.loadv Mint8unsigned m finish = Some (Vubyte c) ->
  Clight.eval_expr ge ve te m (Ederef (Etempvar _t'8 uchar_ptr) tuchar) (Vubyte c).
Proof.
  intros Pointer IsPtr Load. destruct finish as [| | | | |b pos]; try contradiction.
  eapply eval_Elvalue with (loc := b) (ofs := pos) (bf := Full).
  - now apply eval_Ederef, eval_Etempvar.
  - eapply deref_loc_value; [reflexivity | exact Load].
Qed.

Local Lemma eval_tail_test ge ve te m c : PTree.get _t'9 te = Some (Vubyte c) ->
  Clight.eval_expr ge ve te m nonzero_end_byte (Val.of_bool (negb (Int.eq (Int.repr (Byte.unsigned c)) Int.zero))).
Proof.
  intro Read. unfold nonzero_end_byte. eapply eval_Ebinop with (v1 := Vubyte c) (v2 := Vint Int.zero).
  - now apply eval_Etempvar.
  - apply eval_Econst_int.
  - reflexivity.
Qed.

Definition set_number_tail te src token cut err :=
  PTree.set _t'5 (Val.of_bool (bad_number_tail token cut err))
    (if bad_number_start cut err then te
     else PTree.set _t'9 (Vubyte (byte_at_end (token_bytes token) (Z.of_nat cut)))
       (PTree.set _t'8 (strtol_end src cut) te)).

Local Lemma number_checks_tail ge b te k m src token cut err :
  PTree.get _t'4 te = Some (Val.of_bool (bad_number_start cut err)) ->
  Mem.loadv Mptr m (Vptr b Ptrofs.zero) = Some (strtol_end src cut) -> isptr (strtol_end src cut) ->
  Mem.loadv Mint8unsigned m (strtol_end src cut) = Some (Vubyte (byte_at_end (token_bytes token) (Z.of_nat cut))) ->
  Int.eq (Int.repr (Byte.unsigned (byte_at_end (token_bytes token) (Z.of_nat cut)))) Int.zero = Nat.eqb cut (List.length token) ->
  ordinary_steps ge (Clight.State linked_number check_number_tail k (number_env b) te m)
    (Clight.State linked_number Sskip k (number_env b) (set_number_tail te src token cut err) m).
Proof.
  intros Prev End Pointer Byte IsZero. unfold check_number_tail, set_number_tail, bad_number_tail.
  ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := bad_number_start cut err) (v1 := Val.of_bool (bad_number_start cut err));
    [now apply eval_Etempvar | destruct (bad_number_start cut err); reflexivity]).
  destruct (bad_number_start cut err); cbn [orb].
  - unfold set_flag. ordinary ltac:(apply ClightLocal.step_set, eval_Econst_int). apply done.
  - ordinary ltac:(apply ClightLocal.step_seq). unfold load_end.
    ordinary ltac:(eapply ClightLocal.step_set; exact (load_local_end ge b te m _ End)).
    ordinary ltac:(apply ClightLocal.step_skip_seq). ordinary ltac:(apply ClightLocal.step_seq). unfold byte_of_end.
    ordinary ltac:(eapply ClightLocal.step_set; eapply eval_end_byte; [apply PTree.gss | exact Pointer | exact Byte]).
    ordinary ltac:(apply ClightLocal.step_skip_seq). unfold set_bool_test.
    ordinary ltac:(eapply ClightLocal.step_set; apply bool_cast; [reflexivity |]).
    2: apply done. rewrite <- IsZero. apply eval_tail_test, PTree.gss.
Qed.

Definition bound_op (lower : bool) := if lower then Cop.Olt else Cop.Ogt.
Definition outside_bound (lower : bool) value limit := if lower then value <? limit else limit <? value.

Local Lemma eval_number_bound ge ve te m lower bound value limit :
  PTree.get _value te = Some (Vlong (Int64.repr value)) -> PTree.get bound te = Some (Vint (Int.repr limit)) ->
  Int64.min_signed <= value <= Int64.max_signed -> int_range limit ->
  Clight.eval_expr ge ve te m (compare_bound (bound_op lower) bound) (Val.of_bool (outside_bound lower value limit)).
Proof.
  intros Converted Bound Long Int. unfold compare_bound.
  eapply eval_Ebinop with (v1 := Vlong (Int64.repr value)) (v2 := Vint (Int.repr limit));
    [now apply eval_Etempvar | now apply eval_Etempvar |].
  assert (SignedLimit : Int64.signed (Int64.repr (Int.signed (Int.repr limit))) = limit).
  { rewrite Int.signed_repr by exact Int. apply Int64.signed_repr. unfold int_range in Int. rep_lia. }
  assert (SignedValue : Int64.signed (Int64.repr value) = value) by now apply Int64.signed_repr.
  destruct lower.
  - change (Some (Val.of_bool (Int64.lt (Int64.repr value) (Int64.repr (Int.signed (Int.repr limit))))) = Some (Val.of_bool (value <? limit))).
    unfold Int64.lt. rewrite SignedLimit, SignedValue. destruct (zlt value limit) as [Less | AtLeast];
      [now rewrite (proj2 (Z.ltb_lt _ _) Less) | now rewrite (proj2 (Z.ltb_ge value limit) ltac:(lia))].
  - change (Some (Val.of_bool (Int64.lt (Int64.repr (Int.signed (Int.repr limit))) (Int64.repr value))) = Some (Val.of_bool (limit <? value))).
    unfold Int64.lt. rewrite SignedLimit, SignedValue. destruct (zlt limit value) as [Less | AtLeast];
      [now rewrite (proj2 (Z.ltb_lt _ _) Less) | now rewrite (proj2 (Z.ltb_ge limit value) ltac:(lia))].
Qed.

Local Lemma number_checks_bound ge b te k m prior dst lower bound failed value limit :
  PTree.get prior te = Some (Val.of_bool failed) ->
  PTree.get _value te = Some (Vlong (Int64.repr value)) -> PTree.get bound te = Some (Vint (Int.repr limit)) ->
  Int64.min_signed <= value <= Int64.max_signed -> int_range limit ->
  ordinary_steps ge (Clight.State linked_number (check_bound prior dst (bound_op lower) bound) k (number_env b) te m)
    (Clight.State linked_number Sskip k (number_env b) (PTree.set dst (Val.of_bool (orb failed (outside_bound lower value limit))) te) m).
Proof.
  intros Prev Value Limit Range Fits. unfold check_bound.
  ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := failed) (v1 := Val.of_bool failed);
    [now apply eval_Etempvar | destruct failed; reflexivity]).
  destruct failed; cbn [orb].
  - unfold set_flag. ordinary ltac:(apply ClightLocal.step_set, eval_Econst_int). apply done.
  - unfold set_bool_test. ordinary ltac:(eapply ClightLocal.step_set; apply bool_cast; [reflexivity |]).
    + exact (eval_number_bound ge _ te m lower bound value limit Value Limit Range Fits).
    + apply done.
Qed.

Local Lemma ordinary_append ge first second third : ordinary_steps ge first second -> ordinary_steps ge second third -> ordinary_steps ge first third.
Proof. intros Left Right. apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption. Qed.

Definition number_checks_temps src lo hi out ep token cut value err :=
  PTree.set _t'7 (Val.of_bool (bad_number token cut value err lo hi))
    (PTree.set _t'6 (Val.of_bool (bad_number_lower token cut value err lo))
      (set_number_tail (set_number_start (before_first_check src (Int.repr lo) (Int.repr hi) out ep value err) src cut err) src token cut err)).

Definition number_result_site (reject : bool) b k te m :=
  if reject then Clight.State linked_number (return_number false) (Clight.Kseq accept_number k) (number_env b) te m
  else Clight.State linked_number accept_number k (number_env b) te m.

Local Lemma number_select_result ge b k te m reject :
  PTree.get _t'7 te = Some (Val.of_bool reject) ->
  ordinary_steps ge (Clight.State linked_number check_number_reject (Clight.Kseq accept_number k) (number_env b) te m)
    (number_result_site reject b k te m).
Proof.
  intro HasFlag. unfold check_number_reject.
  destruct reject; simpl number_result_site.
  - ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Val.of_bool true); [now apply eval_Etempvar | reflexivity]).
    apply done.
  - ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Val.of_bool false); [now apply eval_Etempvar | reflexivity]).
    ordinary ltac:(apply ClightLocal.step_skip_seq). apply done.
Qed.

Local Ltac load_checked_temp :=
  unfold number_checks_temps, set_number_tail, set_number_start;
  repeat rewrite PTree.gso by discriminate;
  repeat match goal with
  | |- context[if ?b then _ else _] => destruct b
  end;
  unfold before_first_check, number_temps;
  repeat rewrite PTree.gso by discriminate;
  apply PTree.gss.

(* Run the generated short-circuit tests, including their two guarded loads.
   The same Boolean used to select the return branch refines number_spec. *)
Theorem number_guards_select_return ge b src out ep token cut value err lo hi m k :
  strtol_reads m src (Vptr b Ptrofs.zero) ep token cut err ->
  Int64.min_signed <= value <= Int64.max_signed -> int_range lo -> int_range hi ->
  ordinary_steps ge
    (Clight.State linked_number check_number_start (number_check_cont k) (number_env b)
      (before_first_check src (Int.repr lo) (Int.repr hi) out ep value err) m)
    (number_result_site (bad_number token cut value err lo hi) b k (number_checks_temps src lo hi out ep token cut value err) m).
Proof.
  intros (End & _ & Pointer & TailPointer & Tail & Zero & Offset) Range Low High.
  assert (TailIsPtr : isptr (strtol_end src cut)).
  { destruct TailPointer as [[_ Contra] | (? & ? & -> & _)]; [discriminate Contra | exact I]. }
  unfold number_check_cont, number_checks_temps.
  eapply ordinary_append.
  { apply (number_checks_start _ _ _ _ _ src cut err); [|apply PTree.gss |exact End |exact Pointer |exact TailPointer |exact Offset].
    unfold before_first_check, number_temps. now rewrite !PTree.gso, PTree.gss by discriminate. }
  ordinary ltac:(apply ClightLocal.step_skip_seq). eapply ordinary_append.
  { apply (number_checks_tail _ _ _ _ _ src token cut err); [apply PTree.gss |exact End |exact TailIsPtr |exact Tail |exact Zero]. }
  ordinary ltac:(apply ClightLocal.step_skip_seq). eapply ordinary_append.
  { unfold check_number_lower. apply (number_checks_bound _ _ _ _ _ _ _ true _ (bad_number_tail token cut err) value lo);
      try apply PTree.gss; try solve [load_checked_temp]; assumption. }
  ordinary ltac:(apply ClightLocal.step_skip_seq). eapply ordinary_append.
  { unfold check_number_upper. apply (number_checks_bound _ _ _ _ _ _ _ false _ (bad_number_lower token cut value err lo) value hi);
      try apply PTree.gss; try solve [load_checked_temp]; assumption. }
  ordinary ltac:(apply ClightLocal.step_skip_seq).
  apply (number_select_result ge b k (number_checks_temps src lo hi out ep token cut value err) m).
  apply PTree.gss.
Qed.
