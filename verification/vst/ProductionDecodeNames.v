From Coq Require Import Lia List Strings.Ascii Strings.String ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProductionDecimal.
From SemFlow Require ConfigActors ConfigLibc ConfigTask ConfigTaskRefinement ConfigWords IdNormalization Input Observation Protocol.
Import ListNotations.
Local Open Scope Z_scope.

(* A terminating C string fits in the pointer address space. The decoder
   stops at its first NUL, without a separate limit on decimal task IDs. *)
Fixpoint read_chars m b z fuel := match fuel with
  | O => []
  | S k => match Mem.loadbytes m b z 1 with
    | Some [Byte x] => if Byte.eq_dec x Byte.zero then [] else
        ascii_of_nat (Z.to_nat (Byte.unsigned x)) :: read_chars m b (z+1) k
    | _ => [] end end.
Definition text_at m p := match p with
  | Vptr b ofs => read_chars m b (Ptrofs.unsigned ofs) (Z.to_nat Ptrofs.modulus)
  | _ => [] end.

Local Lemma read_terminated m b xs z fuel : ~ In Byte.zero xs -> Zlength xs < Z.of_nat fuel ->
  Mem.loadbytes m b z (ConfigLibc.cstring_size xs) = Some (ConfigLibc.terminated_bytes xs) ->
  read_chars m b z fuel = map (fun x => ascii_of_nat (Z.to_nat (Byte.unsigned x))) xs.
Proof.
  revert z fuel. induction xs as [|x xs IH]; intros z [|k] Clear Room Load;
    try solve [rewrite Zlength_correct in Room; lia].
  - change (Mem.loadbytes m b z 1 = Some [Byte Byte.zero]) in Load.
    cbn [read_chars]. rewrite Load. reflexivity.
  - rewrite Zlength_cons in Room. unfold ConfigLibc.cstring_size in Load. rewrite Zlength_cons in Load.
    replace (Z.succ (Zlength xs)+1) with (1+(Zlength xs+1)) in Load by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Load ltac:(lia) ltac:(pose proof (Zlength_nonneg xs); lia))
      as (head & tail & First & Rest & Eq).
    pose proof (Mem.loadbytes_length _ _ _ _ _ First) as One. change (List.length head = 1%nat) in One.
    destruct head as [|v [|w more]]; try discriminate One. injection Eq as E F. subst v tail.
    cbn [read_chars]. rewrite First. destruct (Byte.eq_dec x Byte.zero) as [->|Ne]; [exfalso; apply Clear; now left|].
    cbn [map]. f_equal. apply IH; [intro InTail; apply Clear; now right|lia|exact Rest].
Qed.

Lemma text_read m p s : ConfigLibc.dry_cstring m p (ConfigWords.bytes s) -> text_at m p = list_ascii_of_string s.
Proof.
  destruct p; try contradiction. intros (NoZero & Fit & Load). unfold text_at.
  rewrite (read_terminated _ _ _ _ (Z.to_nat Ptrofs.modulus) NoZero ltac:(rewrite Z2Nat.id; unfold ConfigLibc.cstring_size in Fit;
    pose proof (Zlength_nonneg (ConfigWords.bytes s)); lia) Load).
  unfold ConfigWords.bytes. rewrite map_map. induction (list_ascii_of_string s) as [|c xs IH]; [reflexivity|].
  cbn [map]. rewrite Byte.unsigned_repr by (pose proof (nat_ascii_bounded c); change Byte.max_unsigned with 255; lia).
  now rewrite Nat2Z.id, ascii_nat_embedding, IH.
Qed.

Definition read_actor m p := match text_at m p with
  | [r;k;i] => Input.actor_key (if Ascii.eqb r "P"%char then Input.Produces else Input.Consumes)
    (if Ascii.eqb k "A"%char then Protocol.A else Protocol.B) (IdNormalization.digit_value i)
  | _ => Input.actor_key Input.Produces Protocol.A 0 end.
Definition read_id m p := IdNormalization.digits_value (text_at m p).

Theorem actor_read m p a : 1 <= Input.ordinal a <= 8 ->
  ConfigLibc.dry_cstring m p (ConfigWords.bytes (Input.actor_name a)) -> read_actor m p = a.
Proof.
  intros Bound Text. unfold read_actor. rewrite (text_read _ _ _ Text).
  destruct a as [r k i]. cbn [Input.ordinal] in Bound.
  assert (Digit : IdNormalization.digit_value (ascii_of_nat (Z.to_nat (48 + i))) = i).
  { unfold IdNormalization.digit_value. rewrite nat_ascii_embedding by lia. rewrite Z2Nat.id by lia. lia. }
  destruct r,k; cbn [Input.actor_name Input.role Input.kind Input.ordinal String.append list_ascii_of_string];
    rewrite Digit; reflexivity.
Qed.

Theorem id_read m p e n : ConfigTaskRefinement.entry_has_id e n ->
  ConfigLibc.dry_cstring m p (ConfigTask.key e) -> read_id m p = n.
Proof.
  intros Key Text. rewrite (canonical_task_bytes _ _ Key) in Text.
  destruct Key as (src & _ & Pos & _). destruct n as [|n|n]; try lia.
  unfold read_id. rewrite (text_read _ _ _ Text). exact (eq_sym (proj2 (positive_text n))).
Qed.
