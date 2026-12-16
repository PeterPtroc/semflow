From Coq Require Import Bool Lia List Sorting.Permutation ZArith.
From SemFlow Require Import Protocol Input Observation ProductionResults.
From SemFlow Require ProductionComposition.
Import ListNotations.
Local Open Scope Z_scope.

Definition stopped e := event e = Exit 0.
Definition no_restart h := forall left right, h = left ++ right -> Exists stopped left -> flat_map puts right = [].

Local Lemma no_restart_step e h : ~ stopped e -> no_restart h -> no_restart (e :: h).
Proof.
  intros Active Tail [|p l] r Eq Done; [inversion Done|]. injection Eq as <- Eq.
  inversion Done; [contradiction|]. eapply Tail; eassumption.
Qed.

Local Lemma producer_stops a p d start jobs h : producer_history a p d start jobs h -> no_restart h.
Proof.
  induction 1; repeat (apply no_restart_step; [intro Bad; discriminate Bad|]); try assumption.
  all: intros [|x [|y [|z l]]] r Eq Done; try solve [inversion Done | discriminate Eq];
    inversion Eq; subst; reflexivity.
Qed.

Definition cast_history conf rs events pid_for :=
  (forall e, In e events -> actor_exists conf (who e)) /\
  (forall a, actor_exists conf a -> 0 < pid_for a /\ actor_history rs a (pid_for a) events) /\
  (forall a b, actor_exists conf a -> actor_exists conf b -> pid_for a = pid_for b -> a = b).

Theorem enqueue_origin conf rs events pid_for past e rest j na nb :
  cast_history conf rs events pid_for -> events = past ++ e :: rest -> event e = Enqueue j na nb ->
  actor_exists conf (who e) /\ role (who e) = Produces /\ kind (who e) = task_kind j /\
  ~ Exists (exited_producer (who e)) past.
Proof.
  intros (Known & Actors & _) -> Op.
  assert (ExistsE : actor_exists conf (who e)) by (apply Known, in_or_app; right; now left).
  pose proof (proj2 (Actors (who e) ExistsE)) as History.
  pose proof (proj1 (local_results _ _ _ _ History)) as Jobs.
  unfold track in Jobs. rewrite filter_app in Jobs. cbn [filter] in Jobs.
  assert (Self : actor_key_eqb (who e) (who e) = true) by apply String.eqb_refl.
  rewrite Self, flat_map_app in Jobs. cbn [flat_map] in Jobs.
  assert (Here : In j (assignment rs (who e))).
  { rewrite <- Jobs. apply in_or_app. right. unfold puts at 1. rewrite Op. now left. }
  destruct History as (birth & h & Eq & Life). unfold assignment in Here.
  split; [exact ExistsE|]. destruct (role (who e)); [|contradiction]. split; [reflexivity|].
  split.
  - apply filter_In in Here as (_ & Match). apply andb_true_iff in Match as (Kind & _).
    destruct (kind (who e)), (task_kind j); try reflexivity; discriminate Kind.
  - intro Old. rewrite filter_app in Eq. cbn [filter] in Eq. rewrite Self in Eq.
    pose proof (no_restart_step (stamp (who e) (pid_for (who e)) birth Spawn) h
      ltac:(intro Bad; discriminate Bad) (producer_stops _ _ _ _ _ _ Life)) as End.
    specialize (End _ _ (eq_sym Eq)).
    assert (Earlier : Exists stopped (filter (fun x => actor_key_eqb (who x) (who e)) past)).
    { apply Exists_exists in Old as (x & InX & Same & ExitX). apply Exists_exists.
      exists x. split; [apply filter_In; rewrite Same; exact (conj InX Self)|exact ExitX]. }
    specialize (End Earlier). cbn [flat_map] in End. unfold puts at 1 in End. rewrite Op in End. discriminate End.
Qed.

Definition retired t e := stopped e /\ role (who e) = Consumes /\ kind (who e) = t.
Definition producers_out conf t past := forall a, actor_exists conf a -> role a = Produces -> kind a = t ->
  Exists (exited_producer a) past.

(* The first successful exit of a consumer witnesses an empty queue and
   earlier producer exits. All later updates must be on the other lane. *)
Theorem stays_empty conf rs events pid_for t past q : cast_history conf rs events pid_for ->
  replay conf past q -> forall rest, events = past ++ rest -> Exists (retired t) past ->
  pick t q = [] /\ producers_out conf t past.
Proof.
  intros Cast Replay. induction Replay as [|past e q q' Trace IH Step]; intros rest Eq Done; [inversion Done|].
  apply Exists_app in Done as [Old|New].
  - rewrite <- app_assoc in Eq. destruct (IH (e :: rest) Eq Old) as (Empty & Gone).
    split.
    2: { intros a A P K. apply Exists_app. left. exact (Gone a A P K). }
    unfold observation_step in Step. destruct (event e) as [|j|j na nb| | |j na nb| |j v|status|status] eqn:Op;
      try solve [subst q'; exact Empty].
    + destruct Step as (-> & _).
      destruct (enqueue_origin _ _ _ _ _ _ _ _ _ _ Cast Eq Op) as (Valid & Role & Lane & Active).
      assert (Diff : task_kind j <> t) by (intro Same; exact (Active (Gone _ Valid Role (eq_trans Lane Same)))).
      destruct t, (task_kind j); try contradiction; exact Empty.
    + destruct Step as (tail & Head & -> & _). destruct t, (task_kind j); try exact Empty; congruence.
    + destruct Step as (-> & _). exact Empty.
  - apply Exists_exists in New as (x & [<-|[]] & Op & Role & Kind). unfold stopped in Op.
    unfold observation_step in Step. rewrite Op in Step. destruct Step as (-> & ExitOK).
    destruct (ExitOK Role) as (Empty & Gone). subst t. split; [exact Empty|].
    intros a A P K. apply Exists_app. left. exact (Gone a A P K).
Qed.

Local Lemma consumer_stops a p d start h : consumer_history a p d start h ->
  exists e, In e h /\ stopped e /\ who e = a.
Proof.
  induction 1.
  - eexists. split; [right; left; reflexivity|split; reflexivity].
  - destruct IHconsumer_history as (e & Member & Proof). exists e. split; [|exact Proof].
    right; right; right; right; exact Member.
Qed.

Theorem lane_completion bytes conf rs events pid_for t : valid_input bytes conf rs ->
  cast_history conf rs events pid_for -> Exists (retired t) events.
Proof.
  intros Valid (_ & Hist & _). destruct (valid_input_bounds _ _ _ Valid) as (_ & _ & _ & Ca & Cb & _).
  assert (Member : actor_exists conf (actor_key Consumes t 1)).
  { unfold actor_exists. destruct t; cbn [ordinal role kind group_size]; lia. }
  destruct (Hist _ Member) as (_ & birth & h & Eq & Life).
  destruct (consumer_stops _ _ _ _ _ Life) as (e & InE & Op & Key).
  apply Exists_exists. exists e. split.
  - assert (H : In e (filter (fun x => actor_key_eqb (who x) (actor_key Consumes t 1)) events)).
    { rewrite Eq. now right. } apply filter_In in H. exact (proj1 H).
  - unfold retired. rewrite Key. exact (conj Op (conj eq_refl eq_refl)).
Qed.

Theorem replay_drained bytes conf rs events pid_for q : valid_input bytes conf rs ->
  cast_history conf rs events pid_for -> replay conf events q -> q = queues [] [].
Proof.
  intros Valid Cast Replay. destruct q as [a b].
  assert (Empty : forall t, pick t (queues a b) = []).
  { intro t. exact (proj1 (stays_empty _ _ _ _ t _ _ Cast Replay [] (eq_sym (app_nil_r events))
      (lane_completion _ _ _ _ _ t Valid Cast))). }
  rewrite (Empty A : a = []), (Empty B : b = []). reflexivity.
Qed.

Theorem replay_shape bytes conf rs events pid_for q : valid_input bytes conf rs ->
  cast_history conf rs events pid_for -> ordered_times events -> replay conf events q ->
  ProductionComposition.timed_history_shape conf rs events.
Proof.
  intros Valid Cast Times Replay. rewrite (replay_drained _ _ _ _ _ _ Valid Cast Replay) in Replay.
  destruct Cast as (Known & Life). exact (conj Times (conj Replay (conj Known (ex_intro _ pid_for Life)))).
Qed.
