From Coq Require Import Lia List Sorting.Permutation ZArith.
From compcert Require Import Integers.
From SemFlow Require Import Input Observation.
Local Open Scope Z_scope.

Definition exact_result e := match event e with Result j v => v = process_task j | _ => True end.

Lemma track_computes rs a p events : actor_history rs a p events ->
  Forall exact_result (filter (fun e => actor_key_eqb (who e) a) events).
Proof.
  intros (birth & h & Eq & Life). rewrite Eq. constructor; [exact I|].
  clear Eq. destruct (role a); induction Life; repeat first [assumption | apply Forall_nil | apply Forall_cons | exact I | reflexivity].
Qed.

Lemma result_member e j v events : In e events -> event e = Result j v -> In j (results events).
Proof.
  induction events as [|x xs IH]; [contradiction|]. intros [<-|InTail] At.
  - unfold results. cbn [fold_right]. rewrite At. now left.
  - specialize (IH InTail At). unfold results. cbn [fold_right]. destruct (event x); try exact IH. now right.
Qed.

Definition result_word op := match op with Result _ v => Int.min_signed <= v <= Int.max_signed | _ => True end.

Theorem normal_result_word bytes conf rs events e : valid_input bytes conf rs -> normal_timeline conf rs events ->
  In e events -> result_word (event e).
Proof.
  intros Valid (_ & _ & Perm & Known & p & All & _) Here.
  pose proof (track_computes _ _ _ _ (proj2 (All (who e) (Known _ Here)))) as Compute.
  rewrite Forall_forall in Compute. specialize (Compute e (proj2 (filter_In _ _ _) (conj Here (String.eqb_refl _)))).
  unfold exact_result in Compute. destruct (event e) eqn:At; try exact I.
  pose proof (Permutation_in _ Perm (result_member _ _ _ _ Here At)) as Member.
  destruct Valid as [_ Tokens]. destruct Tokens.
  match goal with D : data_records _ _ _ |- _ => pose proof (configured_task_results _ _ _ D) as Bounds end.
  rewrite Forall_forall in Bounds. specialize (Bounds _ Member).
  cbn [result_word]. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
Qed.
