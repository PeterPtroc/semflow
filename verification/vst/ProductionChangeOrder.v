From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProcessCore ProcessSleep Input Observation ProductionDrain ProductionExecution ProductionObservedTimeline
  ProductionQueueAgreement ProductionTimeline ProductionWorkerLog SysV.
Import ListNotations.

Definition handoff op := match op with PublishPut | ReleaseSlot => True | _ => False end.
Definition paired h := forall left e rest, h = left ++ e :: rest -> changes (event e) ->
  exists x tail, rest = x :: tail /\ handoff (event x).

Local Lemma paired_cons e h : (changes (event e) -> exists x tail, h = x :: tail /\ handoff (event x)) ->
  paired h -> paired (e :: h).
Proof.
  intros Head More [|p l] y rest Eq; injection Eq as <- E; [subst; exact Head|exact (More l y rest E)].
Qed.
Local Lemma paired_nil : paired [].
Proof. intros [|x l] e rest Eq; discriminate Eq. Qed.

Lemma paired_actor rs a p events : actor_history rs a p events ->
  paired (filter (fun x => actor_key_eqb (who x) a) events).
Proof.
  intros (birth & h & -> & Life). apply paired_cons; [contradiction|].
  destruct (role a); induction Life;
    repeat (apply paired_cons; [first [contradiction|intro; do 2 eexists; split; [reflexivity|exact I]]|]);
    first [assumption|apply paired_nil].
Qed.

Lemma separate_changes conf rs events pid_for past e middle x rest : cast_history conf rs events pid_for ->
  events = past ++ e :: middle ++ x :: rest -> who e = who x -> changes (event e) -> changes (event x) ->
  exists v, In v middle /\ handoff (event v).
Proof.
  intros (Known & Actors & _) Eq Key A B.
  assert (Member : In e events) by (rewrite Eq; apply in_or_app; right; now left).
  pose proof (paired_actor _ _ _ _ (proj2 (Actors _ (Known _ Member)))) as Pairs.
  unfold paired in Pairs. rewrite Eq, filter_app in Pairs. cbn [filter] in Pairs. rewrite filter_app in Pairs.
  cbn [filter] in Pairs. rewrite Key in Pairs.
  assert (Self : actor_key_eqb (who x) (who x) = true) by apply String.eqb_refl. rewrite Self in Pairs.
  destruct (Pairs _ e _ eq_refl A) as (v & tail & After & Done).
  destruct (filter (fun y => actor_key_eqb (who y) (who x)) middle) as [|p more] eqn:Filtered.
  - injection After as <- _. destruct (event x); contradiction.
  - injection After as <- _. exists p. split; [|exact Done].
    assert (In p (filter (fun y => actor_key_eqb (who y) (who x)) middle)) by (rewrite Filtered; now left).
    now apply filter_In in H as [H _].
Qed.

Lemma handoff_commit program call run c actors tasks conf i child start records t op :
  occurrence program call run c actors tasks conf i child start records t op -> handoff op ->
  exists batch, action_at run t = Some (KernelEvent (ProcessAction child (SemopEnded batch Committed))).
Proof.
  destruct 1 as [t Launch|t op [Put _]|t op [Get _]|t sid job Commit|t sid Commit|t Exit Empty|t j jm index na nb Time Wait Row];
    intro Boundary; try contradiction; try solve [eexists; exact (proj1 Commit)].
  - destruct Put as (r & job & [] & index & jm & na & nb & _ & _ & _ & -> & _); contradiction.
  - destruct Get as (index & jm & na & nb & [(-> & _)|(r & job & x & _ & _ & _ & [(-> & _)|(-> & _)])]); contradiction.
Qed.

Lemma single_point (f : Samples) t e : (forall j, length (f j) <= 1) -> In e (f t) -> f t = [e].
Proof.
  intros One Here. specialize (One t). destruct (f t) as [|x [|y ys]]; [contradiction| |cbn in One; lia].
  destruct Here as [->|[]]. reflexivity.
Qed.

Theorem changes_commit program call run conf records c start actors tasks ids stop f t u e x :
  observed_timeline program call run conf records c start actors tasks ids stop f -> (forall j, length (f j) <= 1) ->
  t < u -> In e (f t) -> In x (f u) -> who e = who x -> changes (event e) -> changes (event x) ->
  exists j pid batch, t < j < u /\ action_at run j = Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))).
Proof.
  intros (At & _ & _ & Cast) One Less Here There Same A B.
  pose proof (proj1 (At t e Here)) as T. pose proof (proj1 (At u x There)) as U.
  assert (Eq : interval f start stop = interval f start t ++ e :: interval f (S t) u ++ x :: interval f (S u) stop).
  { rewrite (interval_split f start t stop ltac:(lia)), (interval_step f t stop ltac:(lia)),
      (interval_split f (S t) u stop ltac:(lia)), (interval_step f u stop ltac:(lia)),
      (single_point f t e One Here), (single_point f u x One There). reflexivity. }
  destruct (separate_changes _ _ _ _ _ _ _ _ _ Cast Eq Same A B) as (v & Member & Done).
  apply interval_members in Member as (j & Bound & Seen).
  destruct (At j v Seen) as (_ & _ & pid & _ & _ & _ & i & _ & _ & Occurs).
  destruct (handoff_commit _ _ _ _ _ _ _ _ _ _ _ _ _ Occurs Done) as (batch & Commit).
  exists j,pid,batch. split; [lia|exact Commit].
Qed.
