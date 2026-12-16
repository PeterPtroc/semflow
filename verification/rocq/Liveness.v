From Coq Require Import List ZArith Lia Arith.Wf_nat.
From SemFlow Require Import Protocol Safety.
Import ListNotations.

Section Liveness.
Context {Job : Type}.

Definition p_rank (p : @Producer Job) : nat :=
  match p with
  | PWait _ todo => 7 * length todo + 2
  | PReserved _ _ todo => 7 * length todo + 8
  | PStored _ todo => 7 * length todo + 3
  | PExited _ => 1 | PReaped _ => 0
  end.
Definition c_rank (c : @Consumer Job) : nat :=
  match c with
  | CWait => 4 | CReserved => 3 | CTaken _ => 6 | CWork _ => 5
  | CExitPermit => 2 | CExited => 1 | CReaped => 0
  end.
Definition f_rank f := match f with Open => 3 | CloseLocked => 2 | CloseMarked => 1 | Published => 0 end.
Local Open Scope Z_scope.

Definition lane_rank (l : @Lane Job) :=
  tally (fun p => Z.of_nat (p_rank p)) (ps l) +
  tally (fun c => Z.of_nat (c_rank c)) (cs l) +
  (4 * Z.of_nat (length (queue l)) + Z.of_nat (f_rank (closure l)))%Z.
Definition rank (s : @State Job) := (lane_rank (lane_a s) + lane_rank (lane_b s))%Z.

Theorem local_rank_step (x y : @Lane Job) a : LocalStep x a y -> (lane_rank y + 1 = lane_rank x)%Z.
Proof.
  intro H; destruct H; unfold lane_rank; cbn [ps cs queue closure];
    repeat rewrite tally_app; repeat rewrite length_app;
    cbn [tally p_rank c_rank f_rank length];
    repeat (rewrite Nat2Z.inj_succ || rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul); lia.
Qed.

Theorem step_decreases_rank (s s' : @State Job) t a : Step s t a s' -> (rank s' + 1 = rank s)%Z.
Proof.
  intro S; destruct S as [s t a l H _ _]; pose proof (local_rank_step _ _ _ H).
  unfold rank; destruct t; cbn [replace_lane lane_a lane_b select] in *; lia.
Qed.

Lemma nonnegative_lane_rank l : (0 <= lane_rank l)%Z.
Proof.
  unfold lane_rank.
  assert (0 <= tally (fun p => Z.of_nat (p_rank p)) (ps l)) by (apply tally_nonnegative; lia).
  assert (0 <= tally (fun c => Z.of_nat (c_rank c)) (cs l)) by (apply tally_nonnegative; lia).
  lia.
Qed.
Lemma nonnegative_rank s : (0 <= rank s)%Z.
Proof. unfold rank; pose proof (nonnegative_lane_rank (lane_a s)); pose proof (nonnegative_lane_rank (lane_b s)); lia. Qed.

Definition successor (s' s : @State Job) := exists t a, Step s t a s'.

Theorem progress_well_founded : well_founded successor.
Proof.
  apply (well_founded_lt_compat _ (fun s => Z.to_nat (rank s))).
  intros s s' [t [a H]]. pose proof (step_decreases_rank _ _ _ _ H).
  pose proof (nonnegative_rank s). pose proof (nonnegative_rank s'). lia.
Qed.

Lemma rank_initial_lane (plans : list (list Job)) n :
  lane_rank (initial_lane plans n) = (7 * Z.of_nat (length (concat plans)) +
     2 * Z.of_nat (length plans) + 4 * Z.of_nat n + 3)%Z.
Proof.
  unfold lane_rank, initial_lane; cbn [ps cs queue length closure f_rank].
  assert (T : forall c, tally (fun c => Z.of_nat (c_rank c)) (repeat CWait c) = (4 * Z.of_nat c)%Z).
  { induction c; [reflexivity |]. cbn [repeat tally c_rank]. rewrite Nat2Z.inj_succ, IHc; lia. }
  rewrite T. induction plans as [|p tail IH]; [cbn; lia |].
  cbn [map concat length tally p_rank]. rewrite length_app, !Nat2Z.inj_add, Nat2Z.inj_succ, Nat2Z.inj_mul. lia.
Qed.

Theorem rank_initial k (pa pb : list (list Job)) ca cb :
  rank (initial k pa pb ca cb) = (7 * Z.of_nat (length (concat pa ++ concat pb)) +
     2 * Z.of_nat (length pa + length pb) + 4 * Z.of_nat (ca + cb) + 6)%Z.
Proof.
  unfold rank; cbn [initial lane_a lane_b]; rewrite !rank_initial_lane, length_app, !Nat2Z.inj_add; lia.
Qed.

Inductive Steps (start : @State Job) : nat -> State -> Prop :=
| ZeroStep : Steps start 0%nat start
| MoreSteps n s t a s' : Steps start n s -> Step s t a s' -> Steps start (S n) s'.

Theorem step_bound s n s' : Steps s n s' -> (Z.of_nat n <= rank s)%Z.
Proof.
  intro H. assert (E : (rank s' + Z.of_nat n = rank s)%Z).
  { induction H; [simpl; lia |]. pose proof (step_decreases_rank _ _ _ _ H0). lia. }
  pose proof (nonnegative_rank s'); lia.
Qed.

End Liveness.
