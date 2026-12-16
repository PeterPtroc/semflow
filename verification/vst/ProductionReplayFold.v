From Coq Require Import Lia List ZArith.
From SemFlow Require Import Protocol Input Observation ProductionDrain ProductionQueueReplay ProductionTimeline.
Import ListNotations.
Local Open Scope nat_scope.

(* The fold computes the candidate queues. A GET still has to justify
   the exact head, and both kinds of updates have to justify their snapshot. *)
Definition advance q e := match event e with
  | Enqueue j _ _ => enqueue q j
  | Dequeue j _ _ => replace (task_kind j) q (tl (pick (task_kind j) q))
  | _ => q end.
Definition queue_at f start t := fold_left advance (interval f start t) (queues [] []).
Definition update_ok conf q e := match event e with
  | Enqueue j na nb => snapshot_ok (capacity conf) (enqueue q j) na nb
  | Dequeue j na nb => exists rest, pick (task_kind j) q = j :: rest /\
      snapshot_ok (capacity conf) (replace (task_kind j) q rest) na nb
  | _ => True end.
Definition checked_updates conf f start lo hi := forall t e, lo <= t < hi -> In e (f t) ->
  update_ok conf (queue_at f start t) e.
Definition checked_exits conf f start last := forall t e status, start <= t < last -> In e (f t) ->
  event e = Exit status -> role (who e) = Consumes -> pick (kind (who e)) (queue_at f start t) = [] /\
    producers_out conf (kind (who e)) (interval f start t).

Lemma interval_snoc f start t : start <= t -> interval f start (S t) = interval f start t ++ f t.
Proof.
  intro Time. rewrite (interval_split f start t (S t) ltac:(lia)), (interval_step f t (S t) ltac:(lia)).
  unfold interval at 2. rewrite Nat.sub_diag. cbn [seq flat_map]. now rewrite app_nil_r.
Qed.

Lemma advance_empty conf rs events pid_for lane past future rest q :
  cast_history conf rs events pid_for -> events = past ++ future ++ rest ->
  producers_out conf lane past -> pick lane q = [] ->
  pick lane (fold_left advance future q) = [] /\ producers_out conf lane (past ++ future).
Proof.
  intros Cast. revert past q. induction future as [|e future IH]; intros past q Eq Gone Empty.
  - rewrite app_nil_r. exact (conj Empty Gone).
  - change (pick lane (fold_left advance future (advance q e)) = [] /\ producers_out conf lane (past ++ [e] ++ future)).
    rewrite app_assoc. apply IH.
    + rewrite <- app_assoc. exact Eq.
    + intros a A P K. apply Exists_app. left. exact (Gone a A P K).
    + unfold advance. destruct (event e) as [|j|j na nb| | |j na nb| |j v|status|status] eqn:Op; try exact Empty.
      * destruct (enqueue_origin _ _ _ _ past e (future ++ rest) _ _ _ Cast Eq Op) as (A & P & K & Active).
        assert (Diff : task_kind j <> lane) by (intro Same; exact (Active (Gone _ A P (eq_trans K Same)))).
        unfold enqueue. destruct lane,(task_kind j); try contradiction; exact Empty.
      * destruct lane,(task_kind j); try exact Empty; cbn [pick replace qa qb] in Empty |- *; now rewrite Empty.
Qed.

Theorem remains_empty conf rs pid_for f start last lane first t :
  cast_history conf rs (interval f start last) pid_for -> start <= first <= t -> t <= last ->
  producers_out conf lane (interval f start first) -> pick lane (queue_at f start first) = [] ->
  pick lane (queue_at f start t) = [] /\ producers_out conf lane (interval f start t).
Proof.
  intros Cast Time Limit Gone Empty. unfold queue_at. rewrite (interval_split f start first t Time), fold_left_app.
  eapply advance_empty; [exact Cast| |exact Gone|exact Empty].
  rewrite (interval_split f start first last ltac:(lia)), (interval_split f first t last ltac:(lia)). reflexivity.
Qed.

Theorem fold_replay conf f start last : start <= last -> (forall t, length (f t) <= 1) ->
  checked_updates conf f start start last -> checked_exits conf f start last ->
  replay conf (interval f start last) (queue_at f start last).
Proof.
  intros Range One Updates Exits. assert (Build : forall t, start <= t <= last ->
    replay conf (interval f start t) (queue_at f start t)).
  { intros t [Early Late]. induction Early as [|t Early IH].
    - unfold queue_at, interval. rewrite Nat.sub_diag. apply ReplayEmpty.
    - specialize (IH ltac:(lia)). specialize (One t). specialize (Updates t). specialize (Exits t).
      unfold queue_at. rewrite interval_snoc by lia. rewrite fold_left_app. fold (queue_at f start t).
      destruct (f t) as [|e [|p tail]]; [now rewrite app_nil_r| |cbn [length] in One; lia].
      cbn [fold_left]. eapply ReplayNext; [exact IH|]. specialize (Updates e (conj Early Late) (or_introl eq_refl)).
      unfold observation_step, advance. unfold update_ok in Updates.
      destruct (event e) as [|j|j na nb| | |j na nb| |j v|status|status] eqn:Op; try reflexivity.
      + exact (conj eq_refl Updates).
      + destruct Updates as (rest & Head & Snap). exists rest. rewrite Head. exact (conj eq_refl (conj eq_refl Snap)).
      + split; [reflexivity|]. exact (Exits e status (conj Early Late) (or_introl eq_refl) Op). }
  apply Build. lia.
Qed.
