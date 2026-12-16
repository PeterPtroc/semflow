From Coq Require Import Lia List Sorting.Permutation ZArith.
From SemFlow Require Import Protocol Input Observation Workload ProductionTraceBudget.
From SemFlow Require TraceRecordProof.

Import ListNotations.
Local Open Scope Z_scope.

Local Lemma team_unique conf r : NoDup (team conf r).
Proof.
  unfold team, members. apply NoDup_app.
  - apply FinFun.Injective_map_NoDup; [intros i j Eq; injection Eq; lia|apply seq_NoDup].
  - apply FinFun.Injective_map_NoDup; [intros i j Eq; injection Eq; lia|apply seq_NoDup].
  - intros a Left Right. apply in_map_iff in Left as (i & <- & _).
    apply in_map_iff in Right as (j & Eq & _). discriminate Eq.
Qed.

Local Lemma team_role conf r a : In a (team conf r) -> role a = r.
Proof.
  unfold team, members. rewrite in_app_iff. intros [H|H]; apply in_map_iff in H as (n & <- & _); reflexivity.
Qed.

Local Lemma unique_jobs jobs : NoDup jobs -> NoDup (flat_map task_rows jobs).
Proof.
  induction 1 as [|j rest Fresh Unique IH]; [constructor|]. cbn [flat_map]. apply NoDup_app.
  - unfold task_rows. repeat constructor; simpl; intuition discriminate.
  - exact IH.
  - intros x Here There. apply in_flat_map in There as (k & InK & Other).
    assert (Ne : j <> k) by congruence. simpl in Here, Other. intuition congruence.
Qed.

Theorem credit_unique bytes conf rs : valid_input bytes conf rs -> NoDup (credits conf rs).
Proof.
  intro Valid. destruct (valid_input_bounds _ _ _ Valid) as (_ & _ & _ & _ & _ & _ & Unique).
  unfold credits. apply NoDup_app.
  - apply unique_jobs, (NoDup_map_inv task_id), Unique.
  - apply NoDup_app.
    + apply FinFun.Injective_map_NoDup; [intros x y E; congruence|apply team_unique].
    + apply NoDup_app.
      * apply FinFun.Injective_map_NoDup; [intros x y E; congruence|apply team_unique].
      * apply FinFun.Injective_map_NoDup; [intros x y E; congruence|apply team_unique].
      * intros x A B. apply in_map_iff in A as (a & <- & _). apply in_map_iff in B as (b & E & _). discriminate E.
    + intros x P C. apply in_map_iff in P as (a & <- & P). apply team_role in P.
      apply in_app_iff in C as [C|C]; apply in_map_iff in C as (b & E & C); apply team_role in C; congruence.
  - intros x Job Life. apply in_flat_map in Job as (j & _ & J). simpl in J.
    rewrite !in_app_iff in Life. destruct Life as [L|[L|L]]; apply in_map_iff in L as (a & <- & _); intuition discriminate.
Qed.

(* Remaining tokens are split between worker plans, the physical queue,
   consumer locals and the parent's live PID slots. They can be regrouped
   at any time, including between two writes under one lock. *)
Definition reserve conf rs index used pending := accounted conf rs index used /\
  Permutation (used ++ pending) (credits conf rs).

Definition lifetime conf := map Report (team conf Produces) ++ map Report (team conf Consumes) ++
  map FirstGet (team conf Consumes).
Definition plan_rows plans := flat_map task_rows (concat plans).

Theorem initial_reserve bytes conf rs : valid_input bytes conf rs ->
  reserve conf rs 0 [] (plan_rows (plans_for conf A rs) ++ plan_rows (plans_for conf B rs) ++ lifetime conf).
Proof.
  intro Valid. split; [apply empty_account|]. cbn [app]. rewrite app_assoc.
  unfold plan_rows, credits, lifetime. apply Permutation_app_tail. rewrite <- flat_map_app. apply Permutation_flat_map.
  symmetry. now apply (producer_plans_cover_input bytes).
Qed.

Lemma regroup conf rs index used pending other : reserve conf rs index used pending ->
  Permutation pending other -> reserve conf rs index used other.
Proof.
  intros (Acc & All) Move. split; [exact Acc|]. eapply Permutation_trans; [|exact All].
  apply Permutation_app_head. now symmetry.
Qed.

Theorem spend bytes conf rs index used token rest : valid_input bytes conf rs ->
  reserve conf rs index used (token :: rest) ->
  0 <= index < TraceRecordProof.trace_cap /\ reserve conf rs (index+1) (token :: used) rest.
Proof.
  intros Valid ((Size & _ & _) & All).
  assert (Next : Permutation ((token :: used) ++ rest) (credits conf rs)).
  { eapply Permutation_trans; [apply Permutation_middle|exact All]. }
  pose proof (Permutation_NoDup (Permutation_sym Next) (credit_unique _ _ _ Valid)) as Unique.
  pose proof (Permutation_length Next) as Total. rewrite app_length in Total. cbn [length] in Total.
  pose proof (credit_bound _ _ _ Valid). split; [lia|]. split; [|exact Next]. split; [cbn [length]; lia|].
  split; [eapply NoDup_app_remove_r; exact Unique|]. intros x Member. eapply Permutation_in; [exact Next|].
  apply in_or_app. now left.
Qed.

Theorem spend_pair bytes conf rs index used job rest : valid_input bytes conf rs ->
  reserve conf rs index used (DoneRow job :: Again job :: rest) ->
  0 <= index /\ index+1 < TraceRecordProof.trace_cap /\
  reserve conf rs (index+1) (DoneRow job :: used) (Again job :: rest) /\
  reserve conf rs (index+2) (Again job :: DoneRow job :: used) rest.
Proof.
  intros Valid Ledger. destruct (spend _ _ _ _ _ _ _ Valid Ledger) as (First & Middle).
  destruct (spend _ _ _ _ _ _ _ Valid Middle) as (Second & End).
  replace (index+2) with (index+1+1) by lia. split; [lia|]. split; [lia|now split].
Qed.
