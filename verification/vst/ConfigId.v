From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigNumber.
From SemFlow Require IdNormalization Input.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.
Local Open Scope char_scope.

Definition zero_characters := ["0"].
Definition decimal_characters := list_ascii_of_string "0123456789"%string.

Fixpoint span (accept : list ascii) (xs : list ascii) : nat :=
  match xs with
  | [] => O
  | c :: tail => if in_dec ascii_dec c accept then S (span accept tail) else O
  end.

Lemma span_le accept xs : (span accept xs <= List.length xs)%nat.
Proof. induction xs; cbn [span length]; auto. destruct (in_dec ascii_dec a accept); lia. Qed.

Lemma span_all accept xs : span accept xs = List.length xs <-> Forall (fun c => In c accept) xs.
Proof.
  induction xs as [|c tl IH]; cbn [span length].
  - split; constructor.
  - destruct (in_dec ascii_dec c accept).
    + split; intro H.
      * injection H as H. constructor; [assumption | now apply IH].
      * inversion H; subst. f_equal. now apply IH.
    + split; [discriminate | intro H; inversion H; contradiction].
Qed.

Lemma zero_span xs : skipn (span zero_characters xs) xs = IdNormalization.strip_zeroes xs.
Proof.
  induction xs as [|c rest IH]; [reflexivity |]. cbn [span IdNormalization.strip_zeroes].
  destruct (ascii_dec c "0") as [-> | Different].
  - change (skipn (span zero_characters rest) rest = IdNormalization.strip_zeroes rest).
    exact IH.
  - destruct (in_dec ascii_dec c zero_characters) as [Inside | Outside]; [|reflexivity].
    simpl in Inside. intuition congruence.
Qed.

Lemma decimal_set c : In c decimal_characters <-> IdNormalization.decimal_byte c.
Proof.
  destruct c as [a b c d e f g h]. destruct a,b,c,d,e,f,g,h; vm_compute; intuition congruence.
Qed.

Definition has_plus xs :=
  match xs with [] => false | c :: _ => Ascii.eqb c "+" end.
Definition plus_length xs : nat := if has_plus xs then 1%nat else O.
Definition prefix_length xs := (plus_length xs + span zero_characters (IdNormalization.id_digits xs))%nat.
Definition canonical xs := IdNormalization.canonical_id xs.
Definition accepted (xs : list ascii) : bool :=
  match xs with
  | [] => false
  | _ => Nat.eqb (span decimal_characters xs) (List.length xs)
  end.

Lemma after_plus xs : skipn (plus_length xs) xs = IdNormalization.id_digits xs.
Proof.
  destruct xs as [|c tl]; [reflexivity |].
  unfold plus_length. cbn [has_plus IdNormalization.id_digits].
  destruct (Ascii.eqb_spec c "+"), (ascii_dec c "+"); auto; contradiction.
Qed.

Lemma id_cut xs : skipn (prefix_length xs) xs = canonical xs.
Proof.
  unfold prefix_length, canonical, IdNormalization.canonical_id.
  now rewrite <- skipn_skipn, after_plus, zero_span.
Qed.

Lemma plus_length_le xs : (plus_length xs <= List.length xs)%nat.
Proof.
  destruct xs; unfold plus_length; cbn [has_plus length]; try reflexivity.
  destruct (Ascii.eqb _ _); lia.
Qed.

Lemma prefix_length_le xs : (prefix_length xs <= List.length xs)%nat.
Proof.
  pose proof (span_le zero_characters (IdNormalization.id_digits xs)) as Bound.
  assert (Len : List.length (IdNormalization.id_digits xs) = (List.length xs - plus_length xs)%nat).
  { rewrite <- (after_plus xs) at 1. apply length_skipn. }
  pose proof (plus_length_le xs) as Fits.
  unfold prefix_length. lia.
Qed.

Theorem canonical_accepts_exactly_positive_decimal xs :
  accepted (canonical xs) = true <->
    exists n, Input.integer (string_of_list_ascii xs) n /\ 0 < n.
Proof.
  unfold accepted. split.
  - destruct (canonical xs) as [|c tl] eqn:Canon; [discriminate |]. intro Good.
    apply Nat.eqb_eq, span_all in Good.
    exists (IdNormalization.digits_value (c :: tl)).
    apply (proj1 (IdNormalization.id_normalization_spec xs _)).
    fold (canonical xs). rewrite Canon. split; [discriminate |]. split; [|reflexivity].
    rewrite Forall_forall in *. intros a Inside. apply decimal_set. now apply Good.
  - intros (n & H). apply (proj2 (IdNormalization.id_normalization_spec xs n)) in H as (Nonempty & AllDecimal & _).
    fold (canonical xs) in Nonempty, AllDecimal.
    destruct (canonical xs) as [|c tl]; [contradiction |].
    apply Nat.eqb_eq, span_all. rewrite Forall_forall in *. intros a Inside.
    apply decimal_set. now apply AllDecimal.
Qed.

Definition strspn_spec := DECLARE _strspn
  WITH sh : share, p : val, xs : list ascii, sh_accept : share, q : val, accept : list ascii
  PRE [ tptr tuchar, tptr tuchar ]
    PROP (readable_share sh; readable_share sh_accept) PARAMS (p; q)
    SEP (cstring sh (token_bytes xs) p; cstring sh_accept (token_bytes accept) q)
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (Z.of_nat (span accept xs))))
    SEP (cstring sh (token_bytes xs) p; cstring sh_accept (token_bytes accept) q).

Definition id_literals gv :=
  (cstring Ers (token_bytes zero_characters) (gv ___stringlit_1) *
   cstring Ers (token_bytes decimal_characters) (gv ___stringlit_2))%logic.
Definition answer xs p :=
  if accepted (canonical xs) then offset_val (Z.of_nat (prefix_length xs)) p else nullval.

Theorem answer_nonnull_iff_positive_decimal xs p :
  isptr p ->
  (answer xs p <> nullval <-> exists n, Input.integer (string_of_list_ascii xs) n /\ 0 < n).
Proof.
  intro Ptr. rewrite <- canonical_accepts_exactly_positive_decimal.
  unfold answer. destruct (accepted (canonical xs)); [|intuition].
  destruct p; try contradiction. simpl. intuition discriminate.
Qed.

Definition normalize_spec := DECLARE _normalize_task_id
  WITH sh : share, p : val, xs : list ascii, gv : globals
  PRE [ tptr tuchar ] PROP (readable_share sh) PARAMS (p) GLOBALS (gv)
    SEP (cstring sh (token_bytes xs) p; id_literals gv)
  POST [ tptr tuchar ] PROP () RETURN (answer xs p)
    SEP (cstring sh (token_bytes xs) p; id_literals gv).
Definition Gprog : funspecs := ltac:(with_library prog [strspn_spec; normalize_spec]).

Lemma id_literals_are_exact :
  gvar_init v___stringlit_1 = map (fun c => Init_int8 (Int.repr (Byte.unsigned c))) (token_bytes zero_characters ++ [Byte.zero]) /\
  gvar_init v___stringlit_2 = map (fun c => Init_int8 (Int.repr (Byte.unsigned c))) (token_bytes decimal_characters ++ [Byte.zero]).
Proof. split; reflexivity. Qed.

Definition text_at sh xs p := cstring sh (token_bytes xs) p.
Definition text_type (xs : list ascii) := tarray tuchar (Zlength xs + 1).
Definition raw_prefix sh (xs : list ascii) p :=
  data_at sh (tarray tuchar (Zlength xs)) (map Vubyte (token_bytes xs)) p.

Lemma text_fit sh xs p : text_at sh xs p |-- !! field_compatible (text_type xs) [] p.
Proof.
  unfold text_at, text_type, cstring. rewrite data_at_tarray_tschar_tuchar.
  unfold token_bytes. rewrite Zlength_map. Intros. entailer!.
Qed.

Lemma text_split sh front back p :
  field_compatible (text_type (front ++ back)) [] p ->
  ~ In Byte.zero (token_bytes front) ->
  text_at sh (front ++ back) p =
  (raw_prefix sh front p * text_at sh back (offset_val (Zlength front) p))%logic.
Proof.
  intros Fit NoPrefixNul. unfold text_at, cstring, raw_prefix.
  rewrite !data_at_tarray_tschar_tuchar.
  assert (token_bytes (front ++ back) = token_bytes front ++ token_bytes back) as App
    by (unfold token_bytes; apply map_app).
  rewrite App, <- app_assoc, map_app.
  rewrite (split2_data_at_Tarray_app (Zlength front)) by
    (unfold token_bytes; repeat (rewrite Zlength_map || rewrite Zlength_app || rewrite Zlength_cons || rewrite Zlength_nil); lia).
  assert (Zlength (token_bytes front ++ token_bytes back) + 1 = Zlength (front ++ back) + 1) as Len
    by (rewrite <- App; unfold token_bytes; now rewrite Zlength_map).
  rewrite Len, field_address0_offset.
  2: { eapply field_compatible0_cons_Tarray; try reflexivity; [exact Fit |].
       rewrite Zlength_app. pose proof (Zlength_nonneg front). pose proof (Zlength_nonneg back). lia. }
  replace (nested_field_offset (tarray tuchar (Zlength (front ++ back) + 1))
             [ArraySubsc (Zlength front)]) with (Zlength front)
    by (change (Zlength front = 0 + 1 * Zlength front); lia).
  replace (Zlength (front ++ back) + 1 - Zlength front) with (Zlength (token_bytes back) + 1)
    by (rewrite Zlength_app; unfold token_bytes; rewrite Zlength_map; lia).
  apply pred_ext; normalize; entailer!. 
  - rewrite in_app_iff in *; tauto.
  - rewrite in_app_iff in *; tauto.
Qed.

Lemma first_is_plus xs :
  Z.eqb (Byte.unsigned (byte_at_end (token_bytes xs) 0)) 43 = has_plus xs.
Proof.
  destruct xs as [|[a b c d e f g h] tl]; [reflexivity |].
  destruct a,b,c,d,e,f,g,h; reflexivity.
Qed.

Lemma text_cut sh xs p i :
  0 <= i < Zlength xs + 1 -> field_compatible (text_type xs) [] p ->
  let n := Zlength xs + 1 in
  let contents := map Vubyte (token_bytes xs ++ [Byte.zero]) in
  text_at sh xs p =
    (!! (~ In Byte.zero (token_bytes xs)) &&
     (array_at sh (text_type xs) [] 0 i (sublist 0 i contents) p *
      data_at sh tuchar (Vubyte (byte_at_end (token_bytes xs) i)) (offset_val i p) *
      array_at sh (text_type xs) [] (i + 1) n (sublist (i + 1) n contents) p))%logic.
Proof.
  unfold text_at, text_type. unfold token_bytes. intros Index Fit. cbv zeta.
  pose proof (cstring_at_cut sh (map (fun c => Byte.repr (Z.of_nat (nat_of_ascii c))) xs) p i) as H.
  cbv zeta in H. rewrite Zlength_map in H. now apply H.
Qed.

Lemma text_split_at sh xs p n : (n <= List.length xs)%nat ->
  field_compatible (text_type xs) [] p -> ~ In Byte.zero (token_bytes xs) ->
  text_at sh xs p =
  (raw_prefix sh (firstn n xs) p * text_at sh (skipn n xs) (offset_val (Z.of_nat n) p))%logic.
Proof.
  intros Index Fit NoNul.
  assert (Len : Zlength (firstn n xs) = Z.of_nat n)
    by (rewrite Zlength_correct, firstn_length, Nat.min_l; auto).
  assert (PrefixNul : ~ In Byte.zero (token_bytes (firstn n xs))).
  { intro Inside. apply NoNul. rewrite <- (firstn_skipn n xs) at 1.
    unfold token_bytes in *. rewrite map_app. apply in_or_app. now left. }
  pose proof (text_split sh (firstn n xs) (skipn n xs) p (ltac:(now rewrite firstn_skipn)) PrefixNul) as Split.
  now rewrite Len, firstn_skipn in Split.
Qed.

Lemma token_length xs : Zlength (token_bytes xs) = Zlength xs.
Proof. unfold token_bytes. apply Zlength_map. Qed.

Lemma text_long_index p n : isptr p -> 0 <= n <= Int64.max_unsigned ->
  eval_binop Oadd (tptr tuchar) tulong p (Vlong (Int64.repr n)) = offset_val n p.
Proof.
  intros Ptr Range. destruct p as [| | | | |b ofs]; try contradiction.
  change (Vptr b (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr 1) (Ptrofs.of_int64 (Int64.repr n)))) =
          Vptr b (Ptrofs.add ofs (Ptrofs.repr n))).
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by exact Range.
  rewrite ptrofs_mul_repr. now replace (1 * n) with n by lia.
Qed.

Lemma first_is_zero xs : ~ In Byte.zero (token_bytes xs) ->
  Int.eq (Int.repr (Byte.unsigned (byte_at_end (token_bytes xs) 0))) Int.zero =
    match xs with [] => true | _ => false end.
Proof.
  intro NoNul. rewrite cut_byte_zero by (try assumption; pose proof (Zlength_nonneg (token_bytes xs)); lia).
  rewrite token_length. destruct xs; [reflexivity |].
  rewrite Zlength_cons. apply Z.eqb_neq. pose proof (Zlength_nonneg xs); lia.
Qed.

Theorem body_normalize_task_id : semax_body Vprog Gprog f_normalize_task_id normalize_spec.
Proof.
  start_function. unfold id_literals. repeat progress flatten_sepcon_in_SEP.
  fold (text_at sh xs p).
  assert_PROP (field_compatible (text_type xs) [] p) as Fit
    by (sep_apply (text_fit sh xs p); entailer!).
  assert_PROP (~ In Byte.zero (token_bytes xs)) as NoNul by (unfold text_at, cstring; entailer!).
  pose proof (Zlength_nonneg xs) as Len.
  pose proof (proj1 Fit) as Ptr.
  assert (offset_val 0 p = p) as AtZero by (destruct p; try contradiction; apply offset_val_zero_Vptr).
  rewrite (text_cut sh xs p 0) by lia || exact Fit.
  rewrite AtZero. Intros. repeat progress flatten_sepcon_in_SEP.
  forward.
  { entailer!. unfold Vubyte. pose proof (Byte.unsigned_range (byte_at_end (token_bytes xs) 0)); rep_lia. }
  forward_if (PROP ()
    LOCAL (temp _id (offset_val (Z.of_nat (plus_length xs)) p); gvars gv)
    SEP (text_at sh xs p; cstring Ers (token_bytes zero_characters) (gv ___stringlit_1);
         cstring Ers (token_bytes decimal_characters) (gv ___stringlit_2))).
  - apply Z.eqb_eq in H. rewrite first_is_plus in H.
    forward. unfold plus_length. rewrite H. change (Z.of_nat 1) with 1.
    rewrite (text_cut sh xs p 0) by lia || exact Fit.
    rewrite AtZero. entailer!.
  - apply Z.eqb_neq in H. rewrite first_is_plus in H.
    forward. unfold plus_length. rewrite H. change (Z.of_nat 0) with 0.
    rewrite (text_cut sh xs p 0) by lia || exact Fit.
    rewrite AtZero. entailer!.
  - pose proof (text_split_at sh xs p (plus_length xs) (plus_length_le xs) Fit NoNul) as SplitPlus.
    rewrite after_plus in SplitPlus.
    rewrite SplitPlus. repeat progress flatten_sepcon_in_SEP.
    set (q := offset_val (Z.of_nat (plus_length xs)) p) in *.
    set (digits := IdNormalization.id_digits xs) in *.
    unfold text_at in *.
    forward_call (sh, q, digits, Ers, gv ___stringlit_1, zero_characters).
    assert (isptr q) as QPtr by (subst q; now rewrite isptr_offset_val).
    set (skipped := Z.of_nat (span zero_characters digits)) in *.
    assert_PROP (Zlength (token_bytes digits) + 1 < Ptrofs.modulus) as Max by entailer!.
    assert (0 <= skipped <= Int64.max_unsigned) as SkipFits.
    { subst skipped. rewrite token_length, Zlength_correct in Max.
      pose proof (span_le zero_characters digits). rep_lia. }
    forward.
    replace (force_val (sem_binary_operation' Oadd (tptr tuchar) tulong q (Vlong (Int64.repr skipped))))
      with (offset_val skipped q) by (symmetry; apply text_long_index; assumption).
    assert (offset_val skipped q = offset_val (Z.of_nat (prefix_length xs)) p) as Advance.
    { subst q skipped digits. rewrite offset_offset_val by exact Ptr.
      unfold prefix_length. now rewrite Nat2Z.inj_add. }
    rewrite Advance.
    gather_SEP 2 0. cbn [fold_right_sepcon]. rewrite ?sepcon_emp, <- SplitPlus.
    pose proof (text_split_at sh xs p (prefix_length xs) (prefix_length_le xs) Fit NoNul) as SplitCanon.
    rewrite id_cut in SplitCanon. unfold text_at at 1 in SplitCanon.
    rewrite SplitCanon. repeat progress flatten_sepcon_in_SEP.
    set (canonical_ptr := offset_val (Z.of_nat (prefix_length xs)) p) in *.
    set (suffix := canonical xs) in *.
    assert_PROP (field_compatible (text_type suffix) [] canonical_ptr) as SuffixFit
      by (sep_apply (text_fit sh suffix canonical_ptr); entailer!).
    assert_PROP (~ In Byte.zero (token_bytes suffix)) as SuffixNoNul by (unfold text_at, cstring; entailer!).
    pose proof (Zlength_nonneg suffix) as SuffixLength.
    assert (isptr canonical_ptr) as SuffixPtr by exact (proj1 SuffixFit).
    assert (offset_val 0 canonical_ptr = canonical_ptr) as AtStart
      by (destruct canonical_ptr; try contradiction; apply offset_val_zero_Vptr).
    pose proof (text_cut sh suffix canonical_ptr 0 ltac:(lia) SuffixFit) as CutStart.
    cbv zeta in CutStart. rewrite AtStart in CutStart.
    rewrite CutStart. Intros. repeat progress flatten_sepcon_in_SEP.
    forward.
    { entailer!. unfold Vubyte. pose proof (Byte.unsigned_range (byte_at_end (token_bytes suffix) 0)); rep_lia. }
    forward_if.
    + assert (Rejected : accepted (canonical xs) = false).
      { change (accepted suffix = false).
        pose proof (first_is_zero suffix SuffixNoNul) as Zero.
        rewrite H in Zero.
        change (true = match suffix with [] => true | _ => false end) in Zero.
        destruct suffix; [reflexivity | discriminate]. }
      forward.
      unfold answer. rewrite Rejected.
      rewrite SplitCanon, CutStart. unfold id_literals. entailer!.
    + assert (Nonempty : suffix <> []).
      { intro Empty. apply H. rewrite Empty. reflexivity. }
      rewrite prop_true_andp, sepcon_assoc in CutStart by exact SuffixNoNul.
      gather_SEP 1 2 3. cbn [fold_right_sepcon]. rewrite ?sepcon_emp, <- CutStart.
      unfold text_at at 1.
      forward_call (sh, canonical_ptr, suffix, Ers, gv ___stringlit_2, decimal_characters).
      set (n := Z.of_nat (span decimal_characters suffix)) in *.
      assert (NBounds : 0 <= n <= Zlength suffix).
      { subst n. rewrite Zlength_correct. pose proof (span_le decimal_characters suffix). lia. }
      assert_PROP (Zlength (token_bytes suffix) + 1 < Ptrofs.modulus) as MaxSuffix by entailer!.
      assert (NFits : 0 <= n <= Int64.max_unsigned) by (rewrite token_length in MaxSuffix; rep_lia).
      change (cstring sh (token_bytes suffix) canonical_ptr) with (text_at sh suffix canonical_ptr).
      pose proof (text_cut sh suffix canonical_ptr n ltac:(lia) SuffixFit) as CutEnd.
      cbv zeta in CutEnd. rewrite CutEnd. Intros. repeat progress flatten_sepcon_in_SEP.
      assert_PROP (field_compatible tuchar [] (offset_val n canonical_ptr)) as ByteFit by entailer!.
      assert (EvalIndex : force_val (sem_add_ptr_long tuchar canonical_ptr (Vlong (Int64.repr n))) =
                          field_address tuchar [] (offset_val n canonical_ptr)).
      { rewrite field_address_offset by exact ByteFit.
        transitivity (offset_val n canonical_ptr); [now apply text_long_index |].
        change (offset_val n canonical_ptr = offset_val 0 (offset_val n canonical_ptr)).
        pose proof (proj1 ByteFit) as AtByte.
        destruct (offset_val n canonical_ptr); try contradiction.
        now rewrite offset_val_zero_Vptr. }
      forward.
      { entailer!. unfold Vubyte. pose proof (Byte.unsigned_range (byte_at_end (token_bytes suffix) n)); rep_lia. }
      assert (EndByte : Int.eq (Int.repr (Byte.unsigned (byte_at_end (token_bytes suffix) n))) Int.zero =
                        accepted suffix).
      { rewrite cut_byte_zero by (try exact SuffixNoNul; rewrite token_length; exact NBounds).
        rewrite token_length, Zlength_correct. subst n.
        unfold accepted. destruct suffix as [|c tl]; [contradiction |].
        destruct (Nat.eqb_spec (span decimal_characters (c :: tl)) (List.length (c :: tl)));
          [apply Z.eqb_eq | apply Z.eqb_neq]; lia. }
      assert (ZeroAt : Byte.unsigned (byte_at_end (token_bytes suffix) n) = 0 <-> accepted suffix = true).
      { rewrite <- EndByte. split.
        - intro Zero. rewrite Zero. reflexivity.
        - intro Zero. apply int_eq_e in Zero. apply (f_equal Int.unsigned) in Zero.
          rewrite Int.unsigned_repr in Zero by (pose proof (Byte.unsigned_range (byte_at_end (token_bytes suffix) n)); rep_lia).
          exact Zero. }
      forward_if.
      * assert (Rejected : accepted (canonical xs) = false).
        { change (accepted suffix = false). destruct (accepted suffix) eqn:Checked; [|reflexivity].
          exfalso. apply H0. now apply ZeroAt. }
        forward. unfold answer. rewrite Rejected.
        rewrite SplitCanon, CutEnd. unfold id_literals. entailer!; apply VST.msl.seplog.derives_refl.

      * assert (Accepted : accepted (canonical xs) = true) by (change (accepted suffix = true); now apply ZeroAt).
        forward. unfold answer. rewrite Accepted.
        rewrite SplitCanon, CutEnd. unfold id_literals. entailer!; apply VST.msl.seplog.derives_refl.
Qed.
