From Coq Require Import List ZArith Lia Bool.
From SemFlow Require Import Protocol.
Import ListNotations.
Local Open Scope Z_scope.

(* Linux interface fragment for a live six-semaphore set. Every submitted
   operation adds a nonzero delta; SemFlow uses neither IPC_NOWAIT nor wait-for-zero.
   The numeric key encoding and SEM_UNDO flag are also used in the Clight contracts. *)
Inductive SemKey := Mutex | Empty | QuotaA | QuotaB | ReadyA | ReadyB.
Lemma key_eq_dec (x y : SemKey) : {x = y} + {x <> y}.
Proof. decide equality. Defined.
Definition key_number key :=
  match key with Mutex => 0 | Empty => 1 | QuotaA => 2 | QuotaB => 3 | ReadyA => 4 | ReadyB => 5 end.
Definition quota_key t := match t with A => QuotaA | B => QuotaB end.
Definition ready_key t := match t with A => ReadyA | B => ReadyB end.
Record SemOp := sem_op { sem_key : SemKey; sem_delta : Z; undo_on_exit : bool }.
Definition sem_index c := key_number (sem_key c).
Definition sem_flags c := if undo_on_exit c then 4096 else 0.
Definition lock_batch := [sem_op Mutex (-1) true].
Definition unlock_batch := [sem_op Mutex 1 true].
Definition begin_put_batch t := [sem_op (quota_key t) (-1) false; sem_op Empty (-1) false; sem_op Mutex (-1) true].
Definition publish_batch t n := [sem_op Mutex 1 true; sem_op (ready_key t) n false].
Definition begin_get_batch t := [sem_op (ready_key t) (-1) false; sem_op Mutex (-1) true].
Definition finish_get_batch t := [sem_op Mutex 1 true; sem_op Empty 1 false; sem_op (quota_key t) 1 false].

Definition sem_get m k :=
  match k with
  | Mutex => mutex m | Empty => empty m | QuotaA => quota_a m
  | QuotaB => quota_b m | ReadyA => ready_a m | ReadyB => ready_b m
  end.
Definition sem_set m k z :=
  match k with
  | Mutex => sems z (empty m) (quota_a m) (quota_b m) (ready_a m) (ready_b m)
  | Empty => sems (mutex m) z (quota_a m) (quota_b m) (ready_a m) (ready_b m)
  | QuotaA => sems (mutex m) (empty m) z (quota_b m) (ready_a m) (ready_b m)
  | QuotaB => sems (mutex m) (empty m) (quota_a m) z (ready_a m) (ready_b m)
  | ReadyA => sems (mutex m) (empty m) (quota_a m) (quota_b m) z (ready_b m)
  | ReadyB => sems (mutex m) (empty m) (quota_a m) (quota_b m) (ready_a m) z
  end.
Definition adjust m k d := sem_set m k (sem_get m k + d).
Definition run_op m c := adjust m (sem_key c) (sem_delta c).
Definition sum_batch batch m := fold_left run_op batch m.

Definition semvmx := 32767.
Definition in_sem_range z := 0 <= z <= semvmx.
Definition set_in_range m := forall k, in_sem_range (sem_get m k).
Definition range_check z := (0 <=? z) && (z <=? semvmx).
Lemma range_check_spec z : range_check z = true <-> in_sem_range z.
Proof. unfold range_check, in_sem_range. now rewrite Bool.andb_true_iff, Z.leb_le, Z.leb_le. Qed.

(* Candidate prefix updates are private to the kernel. No intermediate prefix
   occurs as an external step. Failing a range check cannot publish a prefix. *)
Fixpoint checked_batch batch m :=
  match batch with
  | [] => Some m
  | c :: rest =>
      if range_check (sem_get (run_op m c) (sem_key c))
      then checked_batch rest (run_op m c)
      else None
  end.

Lemma get_set_here m k v : sem_get (sem_set m k v) k = v.
Proof. now destruct k. Qed.
Lemma get_set_other m k k' v : k <> k' -> sem_get (sem_set m k v) k' = sem_get m k'.
Proof. destruct k, k'; simpl; congruence. Qed.

Lemma checked_batch_exact batch m m' : checked_batch batch m = Some m' -> m' = sum_batch batch m.
Proof.
  revert m; induction batch as [|c rest IH]; cbn [checked_batch sum_batch fold_left]; intros m E.
  - congruence.
  - destruct range_check; [exact (IH _ E) | discriminate].
Qed.
Lemma checked_batch_range batch m m' : checked_batch batch m = Some m' -> set_in_range m -> set_in_range m'.
Proof.
  revert m; induction batch as [|c rest IH]; cbn [checked_batch]; intros m E R.
  - inversion E; subst; exact R.
  - destruct range_check eqn:Checked; [|discriminate]. apply (IH _ E).
    apply range_check_spec in Checked. intros key.
    destruct (key_eq_dec (sem_key c) key) as [<- | Different]; [exact Checked |].
    unfold run_op, adjust. rewrite get_set_other by exact Different. apply R.
Qed.

Lemma absent_key_kept batch m key : ~ In key (map sem_key batch) ->
  sem_get (sum_batch batch m) key = sem_get m key.
Proof.
  revert m; induction batch as [|c rest IH]; cbn [sum_batch fold_left map]; intros m Absent.
  - reflexivity.
  - rewrite IH by (intro InRest; apply Absent; now right).
    unfold run_op, adjust. apply get_set_other. intro Eq. apply Absent. now left.
Qed.
Lemma checked_distinct_batch batch m : NoDup (map sem_key batch) ->
  set_in_range (sum_batch batch m) -> checked_batch batch m = Some (sum_batch batch m).
Proof.
  revert m; induction batch as [|c rest IH]; cbn [map sum_batch fold_left checked_batch]; intros m D R.
  - reflexivity.
  - inversion D as [|key keys Absent Tail]. assert (range_check (sem_get (run_op m c) (sem_key c)) = true) as OK.
    { apply range_check_spec. specialize (R (sem_key c)).
      rewrite absent_key_kept in R by exact Absent. exact R. }
    rewrite OK. now apply IH.
Qed.

Section ProtocolBatches.
Context {Job : Type}.
(* [] denotes an abstract action without a batch, not semop(..., 0).
   A DONE/REAP trace lock spans concrete steps not represented by this projection. *)
Definition sync_batch t (a : @Action Job) :=
  match a with
  | PutAcquire _ => begin_put_batch t | PutPublish _ => publish_batch t 1
  | GetAcquire _ => begin_get_batch t | GetRelease _ => finish_get_batch t
  | CloseAcquire => lock_batch | ClosePublish n => publish_batch t (Z.of_nat n)
  | ConsumerExit _ => unlock_batch
  | _ => []
  end.
Lemma sync_keys_distinct t a : NoDup (map sem_key (sync_batch t a)).
Proof. destruct a, t; cbn; repeat (constructor; try solve [simpl; intuition discriminate]). Qed.
Theorem batch_deltas_match t a m : sum_batch (sync_batch t a) m = apply_batch t a m.
Proof.
  destruct a, t, m as [mu e qa qb ra rb]; unfold apply_batch, slot_delta, lock_delta, ready_delta;
    cbn [sync_batch begin_put_batch publish_batch begin_get_batch finish_get_batch lock_batch unlock_batch
         quota_key ready_key sum_batch fold_left run_op adjust sem_key sem_delta sem_get sem_set
         mutex empty quota_a quota_b ready_a ready_b effect fst snd];
    f_equal; lia.
Qed.
Theorem batch_matches_step s t a s' : Step s t a s' ->
  set_in_range (permits s') -> checked_batch (sync_batch t a) (permits s) = Some (permits s').
Proof.
  intros Step Bounds. destruct Step as [s t a l Local Lock Nonnegative].
  assert (sum_batch (sync_batch t a) (permits s) = permits (replace_lane t s l (apply_batch t a (permits s)))) as Same
    by (rewrite batch_deltas_match; destruct t; reflexivity).
  rewrite <- Same in *. apply checked_distinct_batch; [apply sync_keys_distinct | exact Bounds].
Qed.
End ProtocolBatches.

(* An interrupted or otherwise rejected syscall does not modify the set
   or its caller's undo adjustment. Availability is retried separately. *)
Definition undo_step c (adj : Semaphores) :=
  if undo_on_exit c then adjust adj (sem_key c) (-sem_delta c) else adj.
Definition undo_batch batch adj := fold_left (fun current c => undo_step c current) batch adj.
Inductive SemopResult := Committed | Interrupted | Rejected.
Inductive semop_finish : list SemOp -> Semaphores -> Semaphores -> SemopResult -> Semaphores -> Semaphores -> Prop :=
| BatchCommit c rest m adj m' :
    checked_batch (c :: rest) m = Some m' ->
    semop_finish (c :: rest) m adj Committed m' (undo_batch (c :: rest) adj)
| BatchEINTR c rest m adj : semop_finish (c :: rest) m adj Interrupted m adj
| BatchReject c rest m adj : semop_finish (c :: rest) m adj Rejected m adj.
Definition may_wait batch m := exists key, sem_get (sum_batch batch m) key < 0.

Theorem failed_batch_has_no_effect batch m adj ret m' adj' :
  semop_finish batch m adj ret m' adj' -> ret <> Committed -> m' = m /\ adj' = adj.
Proof. destruct 1; intuition. Qed.

Definition only_mutex_undo batch :=
  Forall (fun c => undo_on_exit c = true -> sem_key c = Mutex) batch.

Theorem only_mutex_adjusted batch adj key : only_mutex_undo batch -> key <> Mutex ->
  sem_get (undo_batch batch adj) key = sem_get adj key.
Proof.
  intros Only Other; revert adj.
  induction Only as [|c rest MutexFlag Only IH]; intro adj; [reflexivity |].
  change (sem_get (undo_batch rest (undo_step c adj)) key = sem_get adj key).
  rewrite IH. unfold undo_step.
  destruct (undo_on_exit c) eqn:Undo; [|reflexivity].
  unfold adjust; rewrite (MutexFlag eq_refl). apply get_set_other; congruence.
Qed.

Theorem sync_undo_scope {Job} t (a : @Action Job) : only_mutex_undo (sync_batch t a).
Proof.
  destruct a, t; cbn; repeat (constructor; try solve [cbn; congruence]).
Qed.

Lemma bounded_set_nonnegative m : set_in_range m -> nonnegative m.
Proof.
  intro Bounds; unfold nonnegative.
  pose proof (Bounds Mutex); pose proof (Bounds Empty); pose proof (Bounds QuotaA).
  pose proof (Bounds QuotaB); pose proof (Bounds ReadyA); pose proof (Bounds ReadyB).
  unfold in_sem_range in *; cbn [sem_get] in *; intuition lia.
Qed.

Lemma ready_upper {Job} (l : @Lane Job) :
  ready l <= Z.of_nat (length (queue l)) + Z.of_nat (length (cs l)).
Proof.
  unfold ready, issued.
  assert (0 <= tally p_stored (ps l)) by (apply tally_nonnegative; intros []; cbn [p_stored]; lia).
  assert (0 <= tally c_burned (cs l)) by (apply tally_nonnegative; intros []; cbn [c_burned]; lia).
  assert (0 <= tally c_reserved (cs l)) by (apply tally_nonnegative; intros []; cbn [c_reserved]; lia).
  pose proof (Nat2Z.is_nonneg (length (cs l))). destruct (closure l); lia.
Qed.

Theorem course_semval_bounded {Job} k (s : @State Job) :
  2 <= k <= 32 -> accounts k s -> nonnegative (permits s) ->
  (length (cs (lane_a s)) <= 8)%nat -> (length (cs (lane_b s)) <= 8)%nat ->
  set_in_range (permits s).
Proof.
  intros K Acc Nonneg CA CB.
  pose proof (capacity_safety _ _ Acc Nonneg) as [A [B Both]].
  pose proof (owners_nonnegative (lane_a s)).
  pose proof (owners_nonnegative (lane_b s)).
  pose proof (used_slots_queue (lane_a s)).
  pose proof (used_slots_queue (lane_b s)).
  pose proof (ready_upper (lane_a s)).
  pose proof (ready_upper (lane_b s)).
  rewrite Acc in Nonneg. unfold nonnegative in Nonneg; cbn [mutex empty quota_a quota_b ready_a ready_b] in Nonneg.
  intros key; unfold in_sem_range, semvmx; rewrite Acc; destruct key; cbn [sem_get mutex empty quota_a quota_b ready_a ready_b];
    split; lia.
Qed.
