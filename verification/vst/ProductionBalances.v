From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionExecution ProductionPermitInterval
  ProductionPrivateSteps ProductionPublicScan ProductionSemop ProductionTraceBudget SysV.
From SemFlow Require Input.
Import ListNotations.

(* Grants include the parent, whose list contains the report rows in reap
   order. A finish_get label is tied to the task taken by that section. *)
Record Allocation := allocation {
  participants : list positive;
  grant : positive -> list Charge;
  taken_at : nat -> Input.Task
}.

Definition settle (picked : Input.Task) (batch : list SemOp) (old : list Charge) :=
  match batch with
  | sem_op Mutex 1 true :: suffix =>
    match suffix with
    | [] => match old with DoneRow _ :: _ => skipn 2 old | _ => tl old end
    | [_] => match old with PutRow _ :: _ => skipn 4 old | _ => old end
    | [_; _] => DoneRow picked :: Again picked :: old
    | _ => old
    end
  | _ => old
  end.

Definition committed_by (run : ConcreteRun) t pid :=
  match action_at run t with
  | Some (KernelEvent (ProcessAction p (SemopEnded batch Committed))) =>
      if Pos.eq_dec p pid then Some batch else None
  | _ => None
  end.

Fixpoint balance run start plan pid (t : nat) : list Charge :=
  match t with
  | O => grant plan pid
  | S j => if Nat.ltb j start then grant plan pid else
      let old := balance run start plan pid j in
      match committed_by run j pid with
      | Some batch => settle (taken_at plan j) batch old
      | None => old
      end
  end.

Definition balances run start plan t := flat_map (fun pid => balance run start plan pid t) (participants plan).

Lemma balance_start run start plan pid : balance run start plan pid start = grant plan pid.
Proof. destruct start as [|j]; [reflexivity|]. cbn [balance]. now rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r j)). Qed.

Lemma balances_start run start plan : balances run start plan start = flat_map (grant plan) (participants plan).
Proof. unfold balances. apply flat_map_ext. intro pid. apply balance_start. Qed.

Lemma commit_selected run t pid batch : committed_by run t pid = Some batch <->
  action_at run t = Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))).
Proof.
  split.
  - unfold committed_by. destruct (action_at run t) as [e|]; [|intros E; discriminate E].
    repeat match goal with
    | |- context [match ?x with _ => _ end] => destruct x; try (intros E; discriminate E)
    end. intros E. injection E as <-. congruence.
  - intro Event. unfold committed_by. rewrite Event. destruct (Pos.eq_dec pid pid); congruence.
Qed.

Lemma balance_step run start plan pid t : start <= t -> balance run start plan pid (S t) =
  match committed_by run t pid with
  | Some batch => settle (taken_at plan t) batch (balance run start plan pid t)
  | None => balance run start plan pid t
  end.
Proof. intro Le. cbn [balance]. now rewrite (proj2 (Nat.ltb_ge _ _) Le). Qed.

Lemma balance_commit run start plan pid t sid batch : start <= t -> batch_event run t pid sid batch Committed ->
  balance run start plan pid (S t) = settle (taken_at plan t) batch (balance run start plan pid t).
Proof. intros Le (Act & _). now rewrite balance_step by exact Le; rewrite (proj2 (commit_selected _ _ _ _) Act). Qed.

Lemma balance_quiet run start plan pid t u : start <= t <= u ->
  (forall j batch, t <= j < u -> action_at run j <> Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed)))) ->
  balance run start plan pid u = balance run start plan pid t.
Proof.
  intros (Born & Le). induction Le as [|u Le IH]; [reflexivity|]. intro Quiet. rewrite balance_step by lia.
  destruct (committed_by run u pid) as [batch|] eqn:Step.
  - exfalso. apply (Quiet u batch ltac:(lia)). now apply commit_selected.
  - apply IH. intros j batch Range. apply Quiet. lia.
Qed.

Lemma balance_private run start plan pid t u : start <= t <= u -> private_span run pid t u ->
  balance run start plan pid u = balance run start plan pid t.
Proof.
  intros Range Span. apply balance_quiet; [exact Range|]. intros j batch B Act.
  destruct (Span j _ B Act eq_refl) as ([[Eq _]|(other & Eq & _)] & _); discriminate Eq.
Qed.

Lemma balance_held run start plan pid first last sid batch : start <= first < last ->
  acquire_batch batch -> batch_event run first pid sid batch Committed -> permit_interval run (Some pid) (S first) last ->
  balance run start plan pid last = balance run start plan pid first.
Proof.
  intros Bounds Acquire Event Quiet. rewrite (balance_quiet run start plan pid (S first) last ltac:(lia)).
  - rewrite (balance_commit _ _ _ _ _ _ _ (proj1 Bounds) Event). destruct Acquire; try reflexivity; destruct t; reflexivity.
  - intros j other B Act. destruct (Quiet _ _ _ B Act) as (p & Eq & Ne). congruence.
Qed.

Lemma balances_idle run start plan stop : idle_stock run start stop (balances run start plan).
Proof.
  intros t B Quiet. enough (Eq : balances run start plan t = balances run start plan (S t)) by now rewrite Eq.
  unfold balances. apply flat_map_ext. intro pid. symmetry.
  apply balance_quiet; [lia|]. intros j batch R Act. destruct (Quiet _ _ _ R Act) as (who & Eq & _). discriminate Eq.
Qed.

Lemma balance_available run start plan pid t cost : In pid (participants plan) -> balance run start plan pid t = cost ->
  available (balances run start plan) t cost.
Proof.
  intros Member <-. apply in_split in Member as (l & r & Eq). unfold available, balances. rewrite Eq, flat_map_app.
  cbn [flat_map]. eexists. apply Permutation_app_swap_app.
Qed.
