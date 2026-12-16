From Coq Require Import List Arith Lia.
Import ListNotations.

(* Remove the bytes acknowledged by one positive writev return. Keeping the
   remaining vectors preserves order without bounding the length of any ID. *)
Section Vectors.
Context {Byte : Type}.
Implicit Types vectors : list (list Byte).

Fixpoint pending_vectors consumed vectors : list (list Byte) :=
  match vectors with
  | [] => []
  | front :: rest =>
      if length front <=? consumed
      then pending_vectors (consumed - length front) rest
      else skipn consumed front :: rest
  end.

Theorem pending_vectors_bytes consumed vectors :
  concat (pending_vectors consumed vectors) = skipn consumed (concat vectors).
Proof.
  revert consumed. induction vectors as [|front rest IH]; intro consumed; cbn [pending_vectors concat].
  - now destruct consumed.
  - rewrite skipn_app. destruct (length front <=? consumed) eqn:Whole.
    + apply Nat.leb_le in Whole. rewrite skipn_all2 by exact Whole. apply IH.
    + apply Nat.leb_gt in Whole. replace (consumed - length front) with 0 by lia. reflexivity.
Qed.

Definition positive_vectors vectors := Forall (fun bytes => 0 < length bytes) vectors.

Theorem pending_vectors_remain_positive consumed vectors :
  positive_vectors vectors -> positive_vectors (pending_vectors consumed vectors).
Proof.
  revert consumed; induction vectors as [|front rest IH]; intros consumed Valid; [constructor |].
  inversion Valid as [|? ? Positive Remaining]; subst; cbn [pending_vectors].
  destruct (length front <=? consumed) eqn:Whole.
  - now apply IH.
  - constructor; [|exact Remaining]. apply Nat.leb_gt in Whole. rewrite length_skipn. lia.
Qed.

Lemma nonempty_vector_bytes vectors : positive_vectors vectors -> concat vectors = [] -> vectors = [].
Proof.
  destruct vectors as [|front tail]; [reflexivity |].
  intros Valid Empty. inversion Valid; subst. cbn in Empty. apply app_eq_nil in Empty as [-> _].
  cbn in *. lia.
Qed.

Inductive WriteReturn := Interrupted | BytesWritten (count : nat) | WriteError.
Inductive WriteState := Pending (vectors : list (list Byte)) | Complete | Failed.
Definition remaining state := match state with Pending vectors => concat vectors | _ => [] end.

(* A file step begins with a nonempty vector array. On a regular file, a
   positive write appends the transferred prefix at the current end offset
   in this use of writev. EINTR leaves the stream unchanged. A zero return
   on a nonempty request is reported as an error by the application. *)
Inductive write_step : WriteState -> list Byte -> WriteReturn -> WriteState -> list Byte -> Prop :=
| WriteRetry vectors out :
    vectors <> [] -> write_step (Pending vectors) out Interrupted (Pending vectors) out
| WriteZero vectors out :
    vectors <> [] -> write_step (Pending vectors) out (BytesWritten 0) Failed out
| WriteReject vectors out :
    vectors <> [] -> write_step (Pending vectors) out WriteError Failed out
| WritePositive vectors out n :
    0 < n <= length (concat vectors) ->
    let next := pending_vectors n vectors in
    write_step (Pending vectors) out (BytesWritten n)
      (match next with [] => Complete | _ => Pending next end) (out ++ firstn n (concat vectors)).

Definition prefix_invariant expected state out :=
  match state with
  | Complete => out = expected
  | Failed => exists rest, expected = out ++ rest
  | Pending vectors => expected = out ++ concat vectors /\ positive_vectors vectors
  end.

Theorem write_step_preserves_written_prefix expected state out ret state' out' :
  prefix_invariant expected state out -> write_step state out ret state' out' ->
  prefix_invariant expected state' out'.
Proof.
  intros Inv Step. destruct Step as [vectors out Nonempty | vectors out Nonempty | vectors out Nonempty | vectors out n Hn].
  - exact Inv.
  - exists (concat vectors). exact (proj1 Inv).
  - exists (concat vectors). exact (proj1 Inv).
  - cbn [prefix_invariant] in Inv. destruct Inv as [-> Positive]. cbv zeta.
    pose proof (pending_vectors_bytes n vectors) as Bytes.
    pose proof (pending_vectors_remain_positive n vectors Positive) as AllPositive.
    destruct (pending_vectors n vectors) as [|front tail].
    + cbn [prefix_invariant concat] in *.
      pose proof (firstn_skipn n (concat vectors)) as Split.
      rewrite <- Bytes, app_nil_r in Split.
      now rewrite Split.
    + cbn [prefix_invariant]. split; [|exact AllPositive].
      unfold next. rewrite Bytes, <- app_assoc, firstn_skipn. reflexivity.
Qed.

Theorem write_positive_strictly_advances vectors out n state' out' :
  0 < n -> write_step (Pending vectors) out (BytesWritten n) state' out' ->
  length (remaining state') < length (concat vectors).
Proof.
  intros Positive Step. inversion Step; subst; [lia |]. cbv zeta in *.
  pose proof (pending_vectors_bytes n vectors) as Bytes.
  destruct (pending_vectors n vectors) as [|front tail]; unfold next; cbn [remaining length]; [lia |].
  rewrite Bytes, length_skipn. lia.
Qed.
End Vectors.
