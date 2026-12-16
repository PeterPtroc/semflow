From Coq Require Import List ZArith Lia Sorting.Permutation.
Import ListNotations.
Local Open Scope Z_scope.

Inductive Kind := A | B.

Section Protocol.
Context {Job : Type}.

(* Producer histories are stored newest first. The list positions identify actors;
   a transition updates exactly one position and never moves or creates actors. *)
Inductive Producer :=
| PWait (put_rev todo : list Job)
| PReserved (put_rev : list Job) (job : Job) (todo : list Job)
| PStored (put_rev todo : list Job)
| PExited (put_rev : list Job)
| PReaped (put_rev : list Job).
Inductive Consumer :=
| CWait | CReserved | CTaken (job : Job) | CWork (job : Job)
| CExitPermit | CExited | CReaped.
Inductive Closure := Open | CloseLocked | CloseMarked | Published.

Record Lane := lane {
  ps : list Producer;
  cs : list Consumer;
  closure : Closure;
  queue : list Job;
  puts : list Job;
  gets : list Job;
  done : list Job
}.

Inductive Action :=
| PutAcquire (actor : nat) | PutCommit (actor : nat) (job : Job) | PutPublish (actor : nat)
| ProducerExit (actor : nat) | ProducerReap (actor : nat)
| GetAcquire (actor : nat) | GetCommit (actor : nat) (job : Job) | GetRelease (actor : nat)
| Done (actor : nat) (job : Job)
| ExitCommit (actor : nat) | ConsumerExit (actor : nat) | ConsumerReap (actor : nat)
| CloseAcquire | CloseCommit | ClosePublish (permits : nat).

Definition reaped_p p := match p with PReaped _ => True | _ => False end.
Definition reaped_c c := match c with CReaped => True | _ => False end.

(* A finite list context (before, after) identifies the worker by its index.
   Acquires are further constrained below by the semaphore state. *)
Inductive LocalStep : Lane -> Action -> Lane -> Prop :=
| LPutAcquire l r ds j todo c f q p g d :
    LocalStep (lane (l ++ PWait ds (j :: todo) :: r) c f q p g d)
      (PutAcquire (length l)) (lane (l ++ PReserved ds j todo :: r) c f q p g d)
| LPutCommit l r ds j todo c f q p g d :
    LocalStep (lane (l ++ PReserved ds j todo :: r) c f q p g d)
      (PutCommit (length l) j) (lane (l ++ PStored (j :: ds) todo :: r) c f
                                   (q ++ [j]) (p ++ [j]) g d)
| LPutPublish l r ds todo c f q p g d :
    LocalStep (lane (l ++ PStored ds todo :: r) c f q p g d)
      (PutPublish (length l)) (lane (l ++ PWait ds todo :: r) c f q p g d)
| LProducerExit l r ds c f q p g d :
    LocalStep (lane (l ++ PWait ds [] :: r) c f q p g d)
      (ProducerExit (length l)) (lane (l ++ PExited ds :: r) c f q p g d)
| LProducerReap l r ds c f q p g d :
    LocalStep (lane (l ++ PExited ds :: r) c f q p g d)
      (ProducerReap (length l)) (lane (l ++ PReaped ds :: r) c f q p g d)
| LGetAcquire l r s f q p g d :
    LocalStep (lane s (l ++ CWait :: r) f q p g d)
      (GetAcquire (length l)) (lane s (l ++ CReserved :: r) f q p g d)
| LGetCommit l r s f j q p g d :
    LocalStep (lane s (l ++ CReserved :: r) f (j :: q) p g d)
      (GetCommit (length l) j) (lane s (l ++ CTaken j :: r) f q p (g ++ [j]) d)
| LGetRelease l r s f j q p g d :
    LocalStep (lane s (l ++ CTaken j :: r) f q p g d)
      (GetRelease (length l)) (lane s (l ++ CWork j :: r) f q p g d)
| LDone l r s f j q p g d :
    LocalStep (lane s (l ++ CWork j :: r) f q p g d)
      (Done (length l) j) (lane s (l ++ CWait :: r) f q p g (j :: d))
| LExitCommit l r s p g d :
    LocalStep (lane s (l ++ CReserved :: r) Published [] p g d)
      (ExitCommit (length l)) (lane s (l ++ CExitPermit :: r) Published [] p g d)
| LConsumerExit l r s f q p g d :
    LocalStep (lane s (l ++ CExitPermit :: r) f q p g d)
      (ConsumerExit (length l)) (lane s (l ++ CExited :: r) f q p g d)
| LConsumerReap l r s f q p g d :
    LocalStep (lane s (l ++ CExited :: r) f q p g d)
      (ConsumerReap (length l)) (lane s (l ++ CReaped :: r) f q p g d)
| LCloseAcquire s c q p g d :
    Forall reaped_p s ->
    LocalStep (lane s c Open q p g d) CloseAcquire (lane s c CloseLocked q p g d)
| LCloseCommit s c q p g d :
    LocalStep (lane s c CloseLocked q p g d) CloseCommit (lane s c CloseMarked q p g d)
| LClosePublish s c q p g d :
    LocalStep (lane s c CloseMarked q p g d) (ClosePublish (length c))
              (lane s c Published q p g d).

Fixpoint tally {T : Type} (f : T -> Z) (xs : list T) : Z :=
  match xs with [] => 0 | x :: tail => f x + tally f tail end.
Lemma tally_app {T} (f : T -> Z) (xs ys : list T) :
  tally f (xs ++ ys) = tally f xs + tally f ys.
Proof. induction xs; simpl; lia. Qed.
Lemma tally_nonnegative {T} (f : T -> Z) (xs : list T) :
  (forall x, 0 <= f x) -> 0 <= tally f xs.
Proof. intro H; induction xs; simpl; [lia | specialize (H a); lia]. Qed.
Lemma tally_ones {T} (f : T -> Z) (xs : list T) :
  (forall x, 0 <= f x <= 1) -> 0 <= tally f xs <= Z.of_nat (length xs).
Proof. intro H; induction xs as [|x tail IH]; [cbn; lia |].
  change (0 <= f x + tally f tail <= Z.of_nat (S (length tail))).
  rewrite Nat2Z.inj_succ; specialize (H x); lia. Qed.

Definition p_reserved p := match p with PReserved _ _ _ => 1 | _ => 0 end.
Definition p_stored p := match p with PStored _ _ => 1 | _ => 0 end.
Definition c_reserved c := match c with CReserved => 1 | _ => 0 end.
Definition c_taken c := match c with CTaken _ => 1 | _ => 0 end.
Definition c_exiting c := match c with CExitPermit => 1 | _ => 0 end.
Definition c_burned c := match c with CExitPermit | CExited | CReaped => 1 | _ => 0 end.
Definition parent_lock f := match f with CloseLocked | CloseMarked => 1 | _ => 0 end.

Definition owners l := tally p_reserved (ps l) + tally p_stored (ps l) +
  tally c_reserved (cs l) + tally c_taken (cs l) + tally c_exiting (cs l) +
  parent_lock (closure l).
Definition used_slots l := Z.of_nat (length (queue l)) +
  tally p_reserved (ps l) + tally c_taken (cs l).
Definition issued l := match closure l with Published => Z.of_nat (length (cs l)) | _ => 0 end.
Definition ready l := Z.of_nat (length (queue l)) - tally p_stored (ps l) +
  issued l - tally c_burned (cs l) - tally c_reserved (cs l).

(* Effects of the atomic batches. The lock and space columns count resources
   in use, while the last column counts available READY permits. *)
Definition effect a : Z * Z * Z :=
  match a with
  | PutAcquire _ => (1, 1, 0)
  | PutPublish _ => (-1, 0, 1)
  | GetAcquire _ => (1, 0, -1)
  | GetRelease _ => (-1, -1, 0)
  | ConsumerExit _ => (-1, 0, 0)
  | CloseAcquire => (1, 0, 0)
  | ClosePublish n => (-1, 0, Z.of_nat n)
  | _ => (0, 0, 0)
  end.
Definition lock_delta a := fst (fst (effect a)).
Definition slot_delta a := snd (fst (effect a)).
Definition ready_delta a := snd (effect a).

Lemma local_accounting x a y : LocalStep x a y ->
  owners y = owners x + lock_delta a /\
  used_slots y = used_slots x + slot_delta a /\
  ready y = ready x + ready_delta a.
Proof.
  intro H; destruct H; unfold owners, used_slots, ready, issued, lock_delta, slot_delta, ready_delta;
    cbn [ps cs closure queue effect fst snd]; repeat rewrite tally_app;
    repeat rewrite length_app; simpl length;
    repeat rewrite Nat2Z.inj_add; repeat rewrite Nat2Z.inj_succ;
    cbn [tally p_reserved p_stored c_reserved c_taken c_exiting c_burned parent_lock];
    try (destruct f; cbn [tally p_reserved p_stored c_reserved c_taken c_exiting c_burned parent_lock];
      repeat rewrite length_app; simpl length; repeat rewrite Nat2Z.inj_add;
      repeat rewrite Nat2Z.inj_succ); repeat split; lia.
Qed.

Record Semaphores := sems {
  mutex : Z; empty : Z; quota_a : Z; quota_b : Z; ready_a : Z; ready_b : Z
}.
Record State := state { lane_a : Lane; lane_b : Lane; permits : Semaphores }.
Definition select t s := match t with A => lane_a s | B => lane_b s end.
Definition replace_lane t s l m :=
  match t with A => state l (lane_b s) m | B => state (lane_a s) l m end.
Definition apply_batch t a m :=
  let delta := slot_delta a in
  let (da, db) := match t with A => (delta, 0) | B => (0, delta) end in
  let (ra, rb) := match t with A => (ready_delta a, 0) | B => (0, ready_delta a) end in
  sems (mutex m - lock_delta a) (empty m - delta)
    (quota_a m - da) (quota_b m - db) (ready_a m + ra) (ready_b m + rb).
Definition nonnegative m :=
  0 <= mutex m /\ 0 <= empty m /\ 0 <= quota_a m /\ 0 <= quota_b m /\
  0 <= ready_a m /\ 0 <= ready_b m.
Definition needs_log_lock a : Prop :=
  match a with Done _ _ | ProducerReap _ | ConsumerReap _ => True | _ => False end.

Inductive Step : State -> Kind -> Action -> State -> Prop :=
| Advance s t a l :
    LocalStep (select t s) a l ->
    (needs_log_lock a -> mutex (permits s) = 1) ->
    nonnegative (apply_batch t a (permits s)) ->
    Step s t a (replace_lane t s l (apply_batch t a (permits s))).

Definition accounts k s :=
  permits s = sems (1 - owners (lane_a s) - owners (lane_b s))
    (k - used_slots (lane_a s) - used_slots (lane_b s))
    (k - 1 - used_slots (lane_a s)) (k - 1 - used_slots (lane_b s))
    (ready (lane_a s)) (ready (lane_b s)).

Theorem resource_step k s t a s' :
  accounts k s -> Step s t a s' -> accounts k s' /\ nonnegative (permits s').
Proof.
  intros H Hstep; destruct Hstep as [s t a l L G N].
  unfold accounts in *; pose proof (local_accounting _ _ _ L) as [M [E R]].
  destruct t; cbn [select replace_lane permits lane_a lane_b] in *; split; [|exact N| |exact N];
    unfold apply_batch; rewrite H; cbn [mutex empty quota_a quota_b ready_a ready_b]; f_equal; lia.
Qed.

Lemma owners_nonnegative l : 0 <= owners l.
Proof.
  unfold owners.
  pose proof (tally_nonnegative p_reserved (ps l) ltac:(destruct x; cbn [p_reserved]; lia)).
  pose proof (tally_nonnegative p_stored (ps l) ltac:(destruct x; cbn [p_stored]; lia)).
  pose proof (tally_nonnegative c_reserved (cs l) ltac:(destruct x; cbn [c_reserved]; lia)).
  pose proof (tally_nonnegative c_taken (cs l) ltac:(destruct x; cbn [c_taken]; lia)).
  pose proof (tally_nonnegative c_exiting (cs l) ltac:(destruct x; cbn [c_exiting]; lia)).
  destruct (closure l); cbn [parent_lock]; lia.
Qed.

Lemma used_slots_queue l : Z.of_nat (length (queue l)) <= used_slots l.
Proof.
  unfold used_slots.
  assert (0 <= tally p_reserved (ps l)) by (apply tally_nonnegative; destruct x; cbn [p_reserved c_taken]; lia).
  assert (0 <= tally c_taken (cs l)) by (apply tally_nonnegative; destruct x; cbn [p_reserved c_taken]; lia).
  lia.
Qed.

Theorem capacity_safety k s : accounts k s -> nonnegative (permits s) ->
  0 <= Z.of_nat (length (queue (lane_a s))) <= k - 1 /\
  0 <= Z.of_nat (length (queue (lane_b s))) <= k - 1 /\
  Z.of_nat (length (queue (lane_a s))) + Z.of_nat (length (queue (lane_b s))) <= k.
Proof.
  intros H N. unfold accounts in H; rewrite H in N; unfold nonnegative in N; cbn [mutex empty quota_a quota_b ready_a ready_b] in N.
  pose proof (used_slots_queue (lane_a s)); pose proof (used_slots_queue (lane_b s)).
  repeat split; lia.
Qed.

Theorem mutual_exclusion k s : accounts k s -> nonnegative (permits s) ->
  0 <= mutex (permits s) <= 1 /\ mutex (permits s) + owners (lane_a s) + owners (lane_b s) = 1.
Proof.
  intros H N. unfold accounts in H; rewrite H in *; unfold nonnegative in N; cbn [mutex empty quota_a quota_b ready_a ready_b] in *.
  pose proof (owners_nonnegative (lane_a s)); pose proof (owners_nonnegative (lane_b s)).
  split; [split |]; lia.
Qed.

Definition initial_lane (plans : list (list Job)) n :=
  lane (map (PWait []) plans) (repeat CWait n) Open [] [] [] [].
Definition initial k plans_a plans_b cons_a cons_b :=
  state (initial_lane plans_a cons_a) (initial_lane plans_b cons_b) (sems 1 k (k-1) (k-1) 0 0).

Lemma tally_zero {T} (f : T -> Z) xs : (forall x, In x xs -> f x = 0) -> tally f xs = 0.
Proof.
  intros H; induction xs; simpl; [reflexivity |].
  rewrite H by (left; reflexivity); rewrite IHxs by (intros; apply H; now right); reflexivity.
Qed.

Lemma tally_map_zero {T U} (f : U -> Z) (g : T -> U) xs :
  (forall x, f (g x) = 0) -> tally f (map g xs) = 0.
Proof. intros H; apply tally_zero; intros x [y [<- _]]%in_map_iff; apply H. Qed.
Lemma tally_repeat_zero {T} (f : T -> Z) x n : f x = 0 -> tally f (repeat x n) = 0.
Proof. intro H; apply tally_zero; intros y Hy; rewrite (repeat_spec _ _ _ Hy); apply H. Qed.

Theorem initial_accounts k pa pb ca cb : 2 <= k ->
  accounts k (initial k pa pb ca cb) /\ nonnegative (permits (initial k pa pb ca cb)).
Proof.
  intro K; unfold accounts, initial, initial_lane; cbn [permits lane_a lane_b].
  split; [|unfold nonnegative; simpl; lia].
  unfold owners, used_slots, ready, issued; cbn [ps cs closure queue length parent_lock].
  repeat rewrite tally_map_zero by reflexivity.
  repeat rewrite tally_repeat_zero by reflexivity.
  simpl; f_equal; lia.
Qed.

Inductive Reachable (start : State) : State -> Prop :=
| AtStart : Reachable start start
| AfterStep s t a s' : Reachable start s -> Step s t a s' -> Reachable start s'.

Theorem resource_invariant k pa pb ca cb s : 2 <= k -> Reachable (initial k pa pb ca cb) s ->
  accounts k s /\ nonnegative (permits s).
Proof.
  intros K H; induction H; [now apply initial_accounts |].
  eapply resource_step; [exact (proj1 IHReachable) | eassumption].
Qed.

End Protocol.
