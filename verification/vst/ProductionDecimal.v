From Coq Require Import Lia List ZArith Strings.Ascii Strings.String Numbers.DecimalZ Numbers.DecimalString.
From SemFlow Require Import IdNormalization.
From SemFlow Require ConfigId ConfigNumber ConfigTask ConfigTaskRefinement ConfigWords Observation ProductionFormat.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope char_scope.
Local Notation chars d := (list_ascii_of_string (NilEmpty.string_of_uint d)).

Local Lemma decimal_acc d : forall p,
  Z.pos (Pos.of_uint_acc d p) = fold_left (fun n c => 10*n + digit_value c) (chars d) (Z.pos p).
Proof.
  induction d; intro p; [reflexivity|..];
    cbn [Pos.of_uint_acc NilEmpty.string_of_uint list_ascii_of_string fold_left];
    rewrite IHd; f_equal; rewrite ?Pos2Z.inj_add, Pos2Z.inj_mul;
    unfold digit_value; change (Z.pos 10) with 10; rewrite Z.add_comm; reflexivity.
Qed.

Lemma decimal_uint d : Z.of_uint d = digits_value (chars d) /\ Forall decimal_byte (chars d).
Proof.
  induction d. { split; [reflexivity|exact (Forall_nil decimal_byte)]. }
  all: destruct IHd as [IH Digits];
    split; [|constructor; [unfold decimal_byte, digit_value; vm_compute; split; intro H; discriminate H|exact Digits]].
  { exact IH. }
  all: unfold Z.of_uint; cbn [Pos.of_uint Z.of_N]; rewrite decimal_acc; reflexivity.
Qed.

Lemma positive_text p :
  canonical_digits (list_ascii_of_string (Observation.decimal_text (Z.pos p))) /\
  Z.pos p = digits_value (list_ascii_of_string (Observation.decimal_text (Z.pos p))).
Proof.
  pose proof (DecimalZ.of_to (Z.pos p)) as Value.
  change (Z.of_uint (Pos.to_uint p) = Z.pos p) in Value.
  pose proof (DecimalZ.to_of (Decimal.Pos (Pos.to_uint p))) as Norm.
  change (Z.to_int (Z.of_uint (Pos.to_uint p)) = Decimal.Pos (Decimal.unorm (Pos.to_uint p))) in Norm.
  rewrite Value in Norm. change (Decimal.Pos (Pos.to_uint p) = Decimal.Pos (Decimal.unorm (Pos.to_uint p))) in Norm. injection Norm as Normal.
  change (canonical_digits (list_ascii_of_string (NilZero.string_of_uint (Pos.to_uint p))) /\
    Z.pos p = digits_value (list_ascii_of_string (NilZero.string_of_uint (Pos.to_uint p)))).
  remember (Pos.to_uint p) as d. clear Heqd.
  destruct (decimal_uint d) as [Eval Digits]. rewrite Value in Eval.
  assert (NoLeading : forall x u, Decimal.nzhead x <> Decimal.D0 u).
  { induction x; intros u; cbn [Decimal.nzhead]; try discriminate. apply IHx. }
  rewrite Normal in Eval, Digits |- *. unfold Decimal.unorm in *. destruct (Decimal.nzhead d) eqn:Head;
    try solve [split; [split; [exact Digits|discriminate]|exact Eval]].
  - exfalso. exact (NoLeading _ _ Head).
Qed.

Theorem canonical_task_bytes e n : ConfigTaskRefinement.entry_has_id e n ->
  ConfigTask.key e = ProductionFormat.number n.
Proof.
  intros (src & Integer & Positive & ->).
  destruct (proj2 (id_normalization_spec _ _) (conj Integer Positive)) as (Ne & Digits & Value).
  destruct n as [|p|p]; try lia. destruct (positive_text p) as [Canonical Text].
  unfold ConfigTask.canonical_bytes, ConfigId.canonical, ConfigNumber.token_bytes, ProductionFormat.number, ConfigWords.bytes.
  f_equal. apply canonical_digits_injective; [now apply strip_zeroes_canonical|exact Canonical|exact (eq_trans (eq_sym Value) Text)].
Qed.
