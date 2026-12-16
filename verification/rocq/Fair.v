From Coq Require Import List ZArith Lia Arith.Wf_nat Sorting.Permutation.
From SemFlow Require Import Protocol Safety Progress Liveness.
Import ListNotations.
Local Open Scope Z_scope.

Section Fair.
Context {Job : Type}.

Lemma consumer_counts k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s ->
  length (cs (lane_a s)) = ca /\ length (cs (lane_b s)) = cb.
Proof.
  intro R; induction R as [|s t a s' R [LA LB] S].
  - cbn [initial initial_lane lane_a lane_b cs]. now rewrite !repeat_length.
  - destruct S as [s t a l H _ _]; pose proof (local_actor_counts _ _ _ H) as [_ C].
    destruct t; cbn [select replace_lane lane_a lane_b] in *; split; congruence.
Qed.

Lemma reachable_has_consumers k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s -> (0 < ca)%nat -> (0 < cb)%nat ->
  cs (lane_a s) <> [] /\ cs (lane_b s) <> [].
Proof.
  intros R A B. destruct (consumer_counts _ _ _ _ _ _ R) as [LA LB].
  split; intro E; rewrite E in *; cbn [length] in *; lia.
Qed.

Theorem reachable_progress k pa pb ca cb (s : @State Job) :
  Reachable (initial k pa pb ca cb) s -> 2 <= k -> (0 < ca)%nat -> (0 < cb)%nat ->
  terminal s \/ enabled s.
Proof.
  intros R K A B. destruct (resource_invariant _ _ _ _ _ _ K R) as [Acc N].
  destruct (closure_invariant _ _ _ _ _ _ R) as [SA SB].
  destruct (reachable_has_consumers _ _ _ _ _ _ R A B) as [CA CB].
  exact (no_nonterminal_deadlock k s K Acc N SA SB CA CB).
Qed.

(* The enabled-state argument also constructs a finite terminal path from each
   reachable state, without a fairness premise. *)
Theorem terminal_reachable k pa pb ca cb :
  2 <= k -> (0 < ca)%nat -> (0 < cb)%nat ->
  forall s : @State Job, Reachable (initial k pa pb ca cb) s ->
    exists final, Reachable (initial k pa pb ca cb) final /\ terminal final.
Proof.
  intros K CA CB.
  refine (well_founded_induction (@progress_well_founded Job)
    (fun s => Reachable (initial k pa pb ca cb) s ->
      exists final, Reachable (initial k pa pb ca cb) final /\ terminal final) _).
  intros s IH R. destruct (reachable_progress _ _ _ _ _ _ R K CA CB) as [F|[t [a [s' H]]]].
  - now exists s.
  - apply (IH s'); [now exists t, a | eapply AfterStep; eassumption].
Qed.

Definition Run := nat -> @State Job.
Definition execution start (run : Run) := run 0%nat = start /\
  forall n, run (S n) = run n \/ successor (run (S n)) (run n).

(* Weak fairness at a fixed state. If progress is enabled now, the scheduler
   cannot stutter there forever. The witness is a progress step, not a result. *)
Definition weak_progress (run : Run) := forall n, enabled (run n) ->
  exists m, (n <= m)%nat /\ successor (run (S m)) (run m).

Lemma execution_reachable start run : execution start run -> forall n, Reachable start (run n).
Proof.
  intros [Init Next] n; induction n as [|n IH].
  - rewrite Init; constructor.
  - destruct (Next n) as [->|[t [a S]]]; [exact IH | eapply AfterStep; eassumption].
Qed.

Lemma execution_rank_monotone start run : execution start run -> forall n m,
  (n <= m)%nat -> rank (run m) <= rank (run n).
Proof.
  intros [_ Next] n m LE; induction LE.
  - lia.
  - destruct (Next m) as [->|[t [a H]]]; [assumption |].
    pose proof (step_decreases_rank _ _ _ _ H); lia.
Qed.

Theorem every_fair_run_terminates k pa pb ca cb run :
  2 <= k -> (0 < ca)%nat -> (0 < cb)%nat -> execution (initial k pa pb ca cb) run ->
  weak_progress run -> exists n, terminal (run n).
Proof.
  intros K CA CB Ex Fair.
  assert (Go : forall fuel n, Z.to_nat (rank (run n)) = fuel -> exists m, terminal (run m)).
  { induction fuel using lt_wf_ind; intros n Fuel.
    pose proof (execution_reachable _ _ Ex n) as R.
    destruct (reachable_progress _ _ _ _ _ _ R K CA CB) as [F|E].
    - now exists n.
    - destruct (Fair n E) as [m [LE [t [a Step]]]].
      pose proof (execution_rank_monotone _ _ Ex _ _ LE) as Monotone.
      pose proof (step_decreases_rank _ _ _ _ Step) as Less.
      pose proof (nonnegative_rank (run (S m))) as Pos.
      eapply (H (Z.to_nat (rank (run (S m))))); [| reflexivity]. lia. }
  exact (Go _ 0%nat eq_refl).
Qed.

Theorem abstract_normal_completion k pa pb ca cb run :
  2 <= k -> (0 < ca)%nat -> (0 < cb)%nat -> execution (initial k pa pb ca cb) run ->
  weak_progress run -> exists n, terminal (run n) /\
    Permutation (concat pa ++ concat pb) (done (lane_a (run n)) ++ done (lane_b (run n))).
Proof.
  intros K A B Ex Fair. destruct (every_fair_run_terminates _ _ _ _ _ _ K A B Ex Fair) as [n F].
  pose proof (execution_reachable _ _ Ex n) as R.
  destruct (reachable_has_consumers _ _ _ _ _ _ R A B) as [CA CB].
  exists n. split; [exact F | exact (terminal_completed _ _ _ _ _ _ R CA CB F)].
Qed.

End Fair.
