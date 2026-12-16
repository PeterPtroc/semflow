From Coq Require Import Lia List ZArith Strings.Ascii Strings.String.
From compcert Require Import Integers.
From SemFlow Require Import ProductionExecution ProductionFormat ProductionRowCount.
From SemFlow Require ConfigWords Input Observation.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Lemma text_bytes text : map ascii_of_byte (ConfigWords.bytes text) = list_ascii_of_string text.
Proof.
  unfold ConfigWords.bytes, ascii_of_byte. induction (list_ascii_of_string text) as [|c xs IH]; [reflexivity|].
  cbn [map]. rewrite Byte.unsigned_repr by (pose proof (nat_ascii_bounded c); change Byte.max_unsigned with 255; lia).
  now rewrite Nat2Z.id, ascii_nat_embedding, IH.
Qed.

Local Lemma chars_append x y : list_ascii_of_string (String.append x y) =
  list_ascii_of_string x ++ list_ascii_of_string y.
Proof. induction x; [reflexivity|]. cbn. now rewrite IHx. Qed.

Definition csv_pieces seq e pre id post :=
  exists name key ty na nb v kind,
    Observation.csv_fields e = Some (name, (key, ty, na, nb, v)) /\ ConfigWords.bytes ty = [Byte.repr kind] /\
    pre = prefix (Z.of_nat seq) (ConfigWords.bytes name) (ConfigWords.bytes (Input.actor_name (Observation.who e))) (Observation.pid e) /\
    id = ConfigWords.bytes key /\ post = suffix kind (ConfigWords.bytes na) (ConfigWords.bytes nb) (ConfigWords.bytes v).

Theorem pieces_bytes seq e pre id post : csv_pieces seq e pre id post ->
  exists row, Observation.csv_row seq e = Some row /\ map ascii_of_byte (pre ++ id ++ post) = row_bytes row.
Proof.
  intros (name & key & ty & na & nb & v & kind & Fields & TyEq & -> & -> & ->).
  unfold Observation.csv_row. rewrite Fields. eexists. split; [reflexivity|].
  pose proof (text_bytes ty) as Char. rewrite TyEq in Char.
  unfold row_bytes, prefix, suffix, number, Observation.decimal_text.
  cbn [String.concat]. rewrite !chars_append, <- Char, !map_app, !text_bytes.
  cbn [list_ascii_of_string map app]. repeat (rewrite <- app_assoc; cbn [app]). reflexivity.
Qed.

Lemma visible_csv events n e : nth_error (visible_rows events) n = Some e -> forall seq,
  nth_error (Observation.csv_rows seq events) n = Observation.csv_row (seq+n) e.
Proof.
  unfold visible_rows. revert n. induction events as [|x xs IH]; intros n Eq seq.
  { destruct n; discriminate Eq. }
  cbn [filter] in Eq. cbn [Observation.csv_rows]. unfold logged in Eq. unfold Observation.csv_row at 1.
  destruct (Observation.csv_fields x) as [[name [[[[key ty] na] nb] v]]|] eqn:Fields.
  - destruct n as [|n].
    + injection Eq as ->. rewrite Nat.add_0_r. unfold Observation.csv_row. now rewrite Fields.
    + cbn [nth_error]. rewrite (IH n Eq). now rewrite Nat.add_succ_r.
  - exact (IH n Eq seq).
Qed.

Theorem indexed_line events n e pre id post : nth_error (visible_rows events) n = Some e ->
  csv_pieces (S n) e pre id post ->
  nth_error (map row_bytes (Observation.csv_rows 1 events)) n = Some (map ascii_of_byte (pre ++ id ++ post)).
Proof.
  intros At Pieces. destruct (pieces_bytes _ _ _ _ _ Pieces) as (row & Read & ->).
  rewrite nth_error_map, (visible_csv _ _ _ At). cbn [Nat.add]. now rewrite Read.
Qed.
