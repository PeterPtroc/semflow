From Coq Require Import Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From VST.floyd Require Import loadstore_mapsto.
From SemFlow Require Import ConfigClight Input DecimalPrefix.
From SemFlow Require ConfigWords.

#[export] Instance CompSpecs : compspecs := ConfigWords.CompSpecs.
Definition Vprog : varspecs := ConfigWords.Vprog.

Definition token_bytes token := map (fun c => Byte.repr (Z.of_nat (nat_of_ascii c))) token.
(* errno is a writable scalar provided by libc. The application never
   deallocates it or forms a pointer past it. *)
Definition errno_at ep e := mapsto Ews tint ep (Vint e).
Definition int_range x := Int.min_signed <= x <= Int.max_signed.
Definition saturate_long x := Z.max Int64.min_signed (Z.min Int64.max_signed x).
Definition strtol_error x :=
  if orb (x <? Int64.min_signed) (Int64.max_signed <? x)
  then Int.repr 34 else Int.zero.

(* Base 10 in the C locale. The caller supplies a whitespace-free token
   and clears errno. The converted prefix can overflow even when scanning
   the rest of its digits must still advance the end pointer. *)
Inductive strtol_result token : nat -> Z -> int -> Prop :=
| NoDigits err : decimal_scan token None ->
    (err = Int.zero \/ err = Int.repr 22) -> strtol_result token O 0 err
| Digits n cut : decimal_scan token (Some (cut, n)) ->
    strtol_result token cut (saturate_long n) (strtol_error n).

Lemma strtol_total token : exists cut value err, strtol_result token cut value err.
Proof.
  destruct (decimal_scan_total token) as [[[cut n] |] Scan].
  - exists cut, (saturate_long n), (strtol_error n). now constructor 2.
  - exists O, 0, Int.zero. constructor; auto.
Qed.

Lemma strtol_bounds token cut value err : strtol_result token cut value err ->
  (cut <= List.length token)%nat /\ Int64.min_signed <= value <= Int64.max_signed.
Proof.
  destruct 1 as [err NoRead Error | n cut Scan].
  - split; [lia | rep_lia].
  - pose proof (scan_end_in_token _ _ _ Scan).
    unfold saturate_long. rep_lia.
Qed.

Lemma strtol_valid token cut value err lo hi :
  strtol_result token cut value err ->
  err = Int.zero -> (0 < cut)%nat -> cut = List.length token -> lo <= value <= hi ->
  bounded (string_of_list_ascii token) lo hi value.
Proof.
  destruct 1 as [err NoRead Error | n cut Read]; [lia |].
  unfold strtol_error, saturate_long.
  destruct (n <? Int64.min_signed) eqn:Under; destruct (Int64.max_signed <? n) eqn:Over;
    try solve [intro Bad; vm_compute in Bad; discriminate].
  apply Z.ltb_ge in Under; apply Z.ltb_ge in Over.
  rewrite Z.min_r, Z.max_r by lia.
  intros _ Positive Whole Bounds; subst cut. split; [|assumption].
  apply (scan_full_integer _ _ _ Read); reflexivity.
Qed.

Lemma strtol_complete token cut value err lo hi n :
  int_range lo -> int_range hi -> strtol_result token cut value err ->
  bounded (string_of_list_ascii token) lo hi n ->
  err = Int.zero /\ (0 < cut)%nat /\ cut = List.length token /\ value = n.
Proof.
  intros Lo Hi Read [Integer Bounds]; unfold int_range in *.
  destruct Read as [e NoRead Error | m cut Read].
  - apply (scan_full_integer _ _ _ NoRead) in Integer. discriminate.
  - pose proof (scan_end_in_token _ _ _ Read) as Positive.
    apply (scan_full_integer _ _ _ Read) in Integer.
    inversion Integer; subst m cut.
    unfold strtol_error, saturate_long.
    assert ((n <? Int64.min_signed) = false) as -> by (apply Z.ltb_ge; rep_lia).
    assert ((Int64.max_signed <? n) = false) as -> by (apply Z.ltb_ge; rep_lia).
    rewrite Z.min_r, Z.max_r by rep_lia. intuition.
Qed.

Definition errno_location_spec :=
  DECLARE ___errno_location
  WITH ep : val, e : int
  PRE [] PROP () PARAMS () SEP (errno_at ep e)
  POST [ tptr tint ] PROP () RETURN (ep) SEP (errno_at ep e).

Definition strtol_spec :=
  DECLARE _strtol
  WITH p : val, endp : val, ep : val, sh : share, token : list ascii
  PRE [ tptr tuchar, tptr (tptr tuchar), tint ]
    PROP (readable_share sh; token_has_no_space token)
    PARAMS (p; endp; Vint (Int.repr 10))
    SEP (cstring sh (token_bytes token) p;
         data_at_ Tsh (tptr tuchar) endp; errno_at ep Int.zero)
  POST [ tlong ] EX cut : nat, EX value : Z, EX err : int,
    PROP (strtol_result token cut value err)
    RETURN (Vlong (Int64.repr value))
    SEP (cstring sh (token_bytes token) p;
         data_at Tsh (tptr tuchar) (offset_val (Z.of_nat cut) p) endp;
         errno_at ep err).

Definition number_outcome token lo hi (result : option Z) :=
  match result with
  | Some n => bounded (string_of_list_ascii token) lo hi n
  | None => forall n, ~ bounded (string_of_list_ascii token) lo hi n
  end.
Theorem number_contract_exact token lo hi result n : number_outcome token lo hi result ->
  (result = Some n <-> bounded (string_of_list_ascii token) lo hi n).
Proof.
  destruct result as [m |]; cbn [number_outcome].
  - intros Correct. split.
    + intro Equal. injection Equal as Eq. now subst m.
    + intros Candidate. assert (m = n) by (eapply integer_unique; [exact (proj1 Correct) | exact (proj1 Candidate)]).
      now subst m.
  - intro NoValue. split; [discriminate | intro Valid; exact (False_rect _ (NoValue n Valid))].
Qed.

Definition number_spec :=
  DECLARE _number
  WITH p : val, out : val, old : val, lo : Z, hi : Z, sh : share,
       token : list ascii, ep : val, old_err : int
  PRE [ tptr tuchar, tint, tint, tptr tint ]
    PROP (readable_share sh; token_has_no_space token; int_range lo; int_range hi)
    PARAMS (p; Vint (Int.repr lo); Vint (Int.repr hi); out)
    SEP (cstring sh (token_bytes token) p; data_at Tsh tint old out; errno_at ep old_err)
  POST [ tbool ] EX result : option Z, EX err : int,
    PROP (number_outcome token lo hi result)
    RETURN (Val.of_bool (match result with Some _ => true | None => false end))
    SEP (cstring sh (token_bytes token) p;
         data_at Tsh tint (match result with Some n => Vint (Int.repr n) | None => old end) out;
         errno_at ep err).

Definition Gprog : funspecs := ltac:(with_library prog [errno_location_spec; strtol_spec; number_spec]).

Definition byte_at_end bytes i := Znth i (bytes ++ [Byte.zero]).

Lemma cstring_at_cut sh bytes p i :
  let n := Zlength bytes + 1 in
  let chars := tarray tuchar n in
  let contents := map Vubyte (bytes ++ [Byte.zero]) in
  0 <= i < n -> field_compatible chars [] p ->
  cstring sh bytes p =
    (!! (~ In Byte.zero bytes) &&
     (array_at sh chars [] 0 i (sublist 0 i contents) p *
      data_at sh tuchar (Vubyte (byte_at_end bytes i)) (offset_val i p) *
      array_at sh chars [] (i + 1) n (sublist (i + 1) n contents) p))%logic.
Proof.
  intros n chars contents Index Compatible.
  assert (Zlength contents = n) as Count by (subst contents n; list_solve).
  assert (forall j, 0 <= j <= n -> field_compatible0 chars [ArraySubsc j] p) as CompatIndex.
  { intros j Bound. eapply field_compatible0_cons_Tarray; [reflexivity | exact Compatible | exact Bound]. }
  assert (array_at sh chars [] 0 n contents p = data_at sh chars contents p) as Whole.
  { rewrite array_at_data_at' by (try apply CompatIndex; lia).
    rewrite field_address0_offset by (apply CompatIndex; lia).
    change (data_at sh (tarray tuchar (n - 0)) contents (offset_val 0 p) = data_at sh chars contents p).
    rewrite Z.sub_0_r. destruct p; try solve [destruct Compatible; contradiction].
    now rewrite offset_val_zero_Vptr. }
  unfold cstring. rewrite data_at_tarray_tschar_tuchar.
  transitivity (!! (~ In Byte.zero bytes) && array_at sh chars [] 0 n contents p)%logic.
  { rewrite Whole. reflexivity. }
  assert (JMeq (Vubyte (byte_at_end bytes i)) (Znth (i - 0) contents)) as ByteAtCut.
  { subst contents. rewrite Z.sub_0_r, Znth_map by (subst n; list_solve).
    apply JMeq_refl. }
  rewrite (@split3_array_at CompSpecs sh chars [] 0 i n contents (Vubyte (byte_at_end bytes i))
    p Index ltac:(now rewrite Z.sub_0_r) ByteAtCut).
  rewrite !Z.sub_0_r, field_at_data_at, field_address_offset by
    (eapply field_compatible_cons_Tarray; [reflexivity | exact Compatible | exact Index]).
  change (nested_field_offset chars [ArraySubsc i]) with (0 + 1 * i).
  replace (0 + 1 * i) with i by lia. reflexivity.
Qed.

Lemma equal_cut_pointer p cut :
  isptr p -> Z.of_nat cut < Ptrofs.modulus ->
  force_val (sem_cast_i2bool
      (Vint (if eq_dec p (offset_val (Z.of_nat cut) p) then Int.one else Int.zero))) =
  Val.of_bool (Nat.eqb cut O).
Proof.
  destruct p; try contradiction. intros _ Bound.
  destruct (Nat.eqb_spec cut O) as [-> | Nonempty].
  - rewrite offset_val_zero_Vptr. destruct (eq_dec (Vptr b i) (Vptr b i)); [reflexivity | contradiction].
  - destruct (eq_dec (Vptr b i) (offset_val (Z.of_nat cut) (Vptr b i))) as [Equal | Different];
      [|reflexivity].
    cbn [offset_val] in Equal. injection Equal as Same.
    apply (f_equal (fun x => Ptrofs.sub x i)) in Same.
    rewrite Ptrofs.sub_add_l, !Ptrofs.sub_idem, Ptrofs.add_zero_l in Same.
    apply (f_equal Ptrofs.unsigned) in Same.
    rewrite Ptrofs.unsigned_zero, Ptrofs.unsigned_repr in Same by rep_lia. lia.
Qed.

Lemma cut_byte_zero bytes i :
  0 <= i <= Zlength bytes -> ~ In Byte.zero bytes ->
  Int.eq (Int.repr (Byte.unsigned (byte_at_end bytes i))) Int.zero = (i =? Zlength bytes).
Proof.
  intros Bound NoNul. unfold byte_at_end.
  destruct (Z.eqb_spec i (Zlength bytes)) as [-> | BeforeNul].
  - rewrite app_Znth2 by lia. now rewrite Z.sub_diag.
  - rewrite app_Znth1 by lia. apply Int.eq_false.
    intro Bad. apply NoNul.
    assert (Znth i bytes = Byte.zero) as AtZero.
    { apply Vubyte_injective. exact (f_equal Vint Bad). }
    rewrite <- AtZero.
    apply Znth_In; lia.
Qed.

Lemma less_as_bool x y : bool2val (zlt x y) = Val.of_bool (x <? y).
Proof.
  destruct (zlt x y) as [Less | Ge].
  - rewrite (proj2 (Z.ltb_lt x y) Less). reflexivity.
  - rewrite (proj2 (Z.ltb_ge x y) ltac:(lia)). reflexivity.
Qed.

Lemma guard_true b : typed_true tint (Val.of_bool b) -> b = true.
Proof. destruct b; intro Guard; [reflexivity | discriminate Guard]. Qed.
Lemma guard_false b : typed_false tint (Val.of_bool b) -> b = false.
Proof. destruct b; intro Guard; [discriminate Guard | reflexivity]. Qed.

Theorem body_number : semax_body Vprog Gprog f_number number_spec.
Proof.
  start_function.
  forward_call (ep, old_err).
  assert_PROP (isptr ep) as ErrnoPtr by (unfold errno_at; entailer!; rewrite mapsto_isptr; entailer!).
  forward_seq.
  { eapply semax_pre_simple; [apply andp_left2, now_later|].
    eapply semax_store_nth_ram with (n := O) (p := ep) (sh := Ews) (v := Vint Int.zero)
        (Pre := errno_at ep old_err) (Post := errno_at ep Int.zero).
    - reflexivity.
    - entailer!.
    - entailer!.
    - reflexivity.
    - apply writable_Ews.
    - unfold errno_at. rewrite <- sepcon_emp at 1. apply sepcon_derives.
      + apply mapsto_mapsto_.
      + apply wand_sepcon_adjoint. rewrite sepcon_comm, sepcon_emp. apply derives_refl.
    - entailer!. }
  cbn [replace_nth].
  forward_call (p, v_end, ep, sh, token).
  Intros reply. destruct reply as [[cut value] err]. Intros. cbn [fst snd] in *.
  match goal with Read : strtol_result _ _ _ _ |- _ =>
    pose proof (strtol_bounds _ _ _ _ Read) as [Cut Long]
  end.
  repeat (apply -> seq_assoc; abbreviate_semax).
  forward_call (ep, err).
  apply -> seq_assoc. abbreviate_semax.
  forward_seq.
  { eapply semax_pre_simple; [first [apply andp_left2, now_later | apply now_later] |].
    eapply semax_load_nth_ram with (n := O) (p := ep) (sh := Ews) (v := Vint err) (Pre := errno_at ep err).
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - entailer!.
    - reflexivity.
    - apply writable_readable, writable_Ews.
    - unfold errno_at. rewrite <- sepcon_emp at 1. apply sepcon_derives; [apply derives_refl | apply TT_right].
    - entailer!. }
  cbn [remove_localdef_temp rlt_ident_eq ident_eq].
  repeat rewrite Coqlib.peq_false by discriminate.
  set (bytes := token_bytes token).
  set (i := Z.of_nat cut).
  set (n := Zlength bytes + 1).
  set (chars := tarray tuchar n).
  assert (Length : Zlength bytes = Z.of_nat (List.length token)).
  { unfold bytes, token_bytes. now rewrite Zlength_map, Zlength_correct. }
  assert (0 <= i < n) as InRange by (unfold i, n; lia).
  assert_PROP (field_compatible chars [] p) as Compatible.
  { unfold cstring. rewrite data_at_tarray_tschar_tuchar. Intros. entailer!. }
  assert_PROP (isptr p /\ Zlength bytes + 1 < Ptrofs.modulus) as PtrBounds.
  { sep_apply (cstring_local_facts sh bytes p); entailer!. }
  destruct PtrBounds as [Pointer Size].
  pose proof (cstring_at_cut sh bytes p i InRange Compatible) as Split.
  cbv beta zeta in Split.
  rewrite Split. Intros.
  rewrite prop_true_andp in Split by assumption.
  repeat progress flatten_sepcon_in_SEP.
  forward_if (temp _t'4 (Val.of_bool (orb (negb (Int.eq err Int.zero)) (Nat.eqb cut O)))).
  - forward. entailer!. assert (Int.eq err Int.zero = false) as -> by (apply Int.eq_false; assumption).
    reflexivity.
  - forward. forward.
    { entailer!.
      assert (denote_tc_test_eq p (offset_val i p) =
              (weak_valid_pointer p && weak_valid_pointer (offset_val i p))%logic) as ->.
      { destruct p; try contradiction.
        cbn [denote_tc_test_eq offset_val].
        unfold test_eq_ptrs, sameblock.
        destruct (peq b b); [reflexivity | contradiction]. }
      apply andp_right; apply valid_pointer_weak'.
      - eapply derives_trans with (Q := (cstring sh bytes p * TT)%logic).
        + rewrite Split. cancel.
        + apply sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity; assumption.
      - eapply derives_trans with (Q :=
          (data_at sh tuchar (Vubyte (byte_at_end bytes i)) (offset_val i p) * TT)%logic).
        + cancel.
        + apply sepcon_valid_pointer1, data_at_valid_ptr; [now apply readable_nonidentity | reflexivity]. }
    entailer!. unfold i. rewrite equal_cut_pointer by (auto; lia). reflexivity.
  - set (bad_start := orb (negb (Int.eq err Int.zero)) (Nat.eqb cut O)) in *.
    set (bad_tail := orb bad_start (negb (Nat.eqb cut (List.length token)))).
    assert (Int.eq (Int.repr (Byte.unsigned (byte_at_end bytes i))) Int.zero =
            Nat.eqb cut (List.length token)) as EndByte.
    { rewrite cut_byte_zero by (try assumption; unfold n in InRange; lia).
      rewrite Length. unfold i.
      destruct (Nat.eqb_spec cut (List.length token)); [apply Z.eqb_eq | apply Z.eqb_neq]; lia. }
    forward_if (temp _t'5 (Val.of_bool bad_tail)).
    + forward. entailer!. unfold bad_tail.
      assert (bad_start = true) as -> by (now apply guard_true). reflexivity.
    + forward. forward. { entailer!; pose proof (Byte.unsigned_range (byte_at_end bytes i)); rep_lia. }
      forward. entailer!. unfold bad_tail.
      assert (bad_start = false) as -> by (now apply guard_false).
      unfold Int.eq in EndByte.
      rewrite Int.unsigned_repr, Int.unsigned_zero in EndByte by
        (pose proof (Byte.unsigned_range (byte_at_end bytes i)); rep_lia).
      rewrite <- EndByte. now destruct (zeq (Byte.unsigned (byte_at_end bytes i)) 0).
    + set (bad_lower := orb bad_tail (value <? lo)).
      forward_if (temp _t'6 (Val.of_bool bad_lower)).
      * forward. entailer!. unfold bad_lower.
        assert (bad_tail = true) as -> by (now apply guard_true). reflexivity.
      * forward. entailer!. unfold bad_lower.
        assert (bad_tail = false) as -> by (now apply guard_false).
        rewrite Int.signed_repr by assumption. symmetry. apply less_as_bool.
      * set (bad_upper := orb bad_lower (hi <? value)).
        forward_if (temp _t'7 (Val.of_bool bad_upper)).
        -- forward. entailer!. unfold bad_upper.
           assert (bad_lower = true) as -> by (now apply guard_true). reflexivity.
        -- forward. entailer!. unfold bad_upper.
           assert (bad_lower = false) as -> by (now apply guard_false).
           rewrite Int.signed_repr by assumption.
           unfold Int64.cmp, Int64.lt.
           rewrite !Int64.signed_repr by (unfold int_range in *; rep_lia).
           symmetry. apply less_as_bool.
        -- assert (Checks : bad_upper = false <->
              err = Int.zero /\ (0 < cut)%nat /\ cut = List.length token /\ lo <= value <= hi).
           { unfold bad_upper, bad_lower, bad_tail, bad_start.
             repeat rewrite Bool.orb_false_iff.
             rewrite !Bool.negb_false_iff, Nat.eqb_neq, Nat.eqb_eq, !Z.ltb_ge.
             split.
             - intros ((((NoError & Parsed) & Whole) & Lower) & Upper).
               apply int_eq_e in NoError. intuition lia.
             - intros (-> & Parsed & Whole & [Lower Upper]).
               rewrite Int.eq_true. intuition lia. }
           forward_if.
           ++ assert (Rejected : bad_upper = true) by (now apply guard_true).
              assert (NoValue : forall candidate, ~ bounded (string_of_list_ascii token) lo hi candidate).
              { intros candidate Valid.
                destruct (strtol_complete _ _ _ _ _ _ _ H0 H1 H2 Valid)
                  as (NoError & Parsed & Whole & Equal).
                destruct Valid as [_ Bounds]. subst candidate.
                assert (bad_upper = false) by (apply Checks; repeat split; intuition).
                congruence. }
              forward. Exists (@None Z) err. unfold number_outcome.
              progress fold bytes. rewrite Split. entailer!.
           ++ assert (Accepted : bad_upper = false) by (now apply guard_false).
              apply Checks in Accepted. destruct Accepted as (NoError & Parsed & Whole & Bounds).
              forward. forward. Exists (Some value) Int.zero. unfold number_outcome.
              progress fold bytes. rewrite Split. entailer!.
              ** eapply strtol_valid; try reflexivity; eassumption.
              ** replace (Int.repr (Int64.Z_mod_modulus value)) with (Int.repr value).
                 --- cancel.
                 --- apply Int.eqm_samerepr. unfold Int.eqm.
                     apply Zbits.eqmod_divides with Int64.modulus.
                     +++ exact (Int64.eqm_unsigned_repr value).
                     +++ exists 4294967296. reflexivity.
Qed.
