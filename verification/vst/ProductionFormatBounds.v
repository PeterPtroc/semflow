From Coq Require Import Lia List ZArith Strings.Ascii Strings.String.
From VST.zlist Require Import sublist.
From compcert Require Import Integers.
From SemFlow Require Import IdNormalization ProductionDecimal ProductionFormat.
From SemFlow Require ConfigWords Observation.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Local Lemma places xs : Forall decimal_byte xs -> forall start n,
  0 <= start -> (n <= List.length xs)%nat ->
  start * 10 ^ Z.of_nat n <= fold_left (fun k c => 10*k + digit_value c) xs start.
Proof.
  intro Digits. induction Digits as [|c xs Digit Tail IH]; intros start n Pos Length.
  - destruct n; [cbn [fold_left]; lia|cbn in Length; lia].
  - destruct n as [|n].
    + replace (10 ^ Z.of_nat O) with 1 by reflexivity. rewrite Z.mul_1_r. apply evaluation_at_least; [now constructor|assumption].
    + cbn [fold_left]. cbn in Length. unfold decimal_byte in Digit.
      rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
      eapply Z.le_trans; [|exact (IH (10*start+digit_value c) n ltac:(lia) ltac:(lia))].
      rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg|]; lia.
Qed.

Lemma unsigned_width z : 0 <= z <= Int.max_unsigned -> Zlength (number z) <= 10.
Proof.
  intros Bound. destruct z as [|p|p]; [change (1 <= 10); lia| |lia].
  destruct (positive_text p) as [Canonical Value].
  change (Zlength (ConfigWords.bytes (Observation.decimal_text (Z.pos p))) <= 10).
  unfold ConfigWords.bytes. rewrite Zlength_map, Zlength_correct.
  remember (list_ascii_of_string _) as xs. clear Heqxs.
  destruct xs as [|c tail]; [cbn; lia|]. cbn [List.length].
  destruct Canonical as [Digits Nonzero]. inversion Digits as [|? ? First Rest]; subst.
  assert (Nonempty : 0 < digit_value c).
  { change (c <> "0"%char) in Nonzero. unfold decimal_byte in First.
    assert (digit_value c <> 0) by (intro Zero; apply Nonzero, digit_value_injective; exact Zero). lia. }
  destruct (Nat.lt_ge_cases (List.length tail) 10); [lia|].
  pose proof (places tail Rest (digit_value c) 10%nat ltac:(lia) H) as Large.
  change (digit_value c * 10000000000 <= digits_value (c::tail)) in Large.
  change (0 <= Z.pos p <= 4294967295) in Bound. lia.
Qed.

Lemma signed_width z : Int.min_signed <= z <= Int.max_signed -> Zlength (number z) <= 11.
Proof.
  intros Bound. destruct z as [|p|p]; [change (1 <= 11); lia| |].
  - change (-2147483648 <= Z.pos p <= 2147483647) in Bound. pose proof (unsigned_width (Z.pos p) ltac:(change (0 <= Z.pos p <= 4294967295); lia)). lia.
  - change (-2147483648 <= Z.neg p <= 2147483647) in Bound.
    pose proof (unsigned_width (Z.pos p) ltac:(change (0 <= Z.pos p <= 4294967295); lia)) as Limit.
    change (Zlength (dash::number (Z.pos p)) <= 11). rewrite Zlength_cons. lia.
Qed.

Theorem prefix_fits seq event actor pid : 0 <= seq <= Int.max_unsigned ->
  Zlength event <= 7 -> Zlength actor <= 3 -> 0 <= pid <= Int.max_unsigned ->
  Zlength (prefix seq event actor pid) < 96.
Proof.
  intros Seq Name Who Pid. pose proof (unsigned_width _ Seq). pose proof (unsigned_width _ Pid).
  unfold prefix. rewrite !Zlength_app, !Zlength_cons, Zlength_nil. lia.
Qed.

Theorem suffix_fits kind a b value : Zlength a <= 10 -> Zlength b <= 10 -> Zlength value <= 11 ->
  Zlength (suffix kind a b value) < 48.
Proof. unfold suffix. intros. rewrite !Zlength_app, !Zlength_cons, Zlength_nil. lia. Qed.
