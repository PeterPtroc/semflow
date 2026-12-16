From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionChangeOrder ProductionQueueAgreement ProductionReplayFold ProductionTimeline.
From SemFlow Require Observation.
Import ListNotations.

Definition unchanged f lo hi := forall t e, lo <= t < hi -> In e (f t) -> ~ changes (Observation.event e).

Lemma skip_span conf f start lo hi : start <= lo <= hi -> unchanged f lo hi ->
  queue_at f start hi = queue_at f start lo /\ checked_updates conf f start lo hi.
Proof.
  intros Range Idle. split.
  - unfold queue_at. rewrite (interval_split _ _ _ _ Range), fold_left_app.
    assert (Quiet : forall e, In e (interval f lo hi) -> ~ changes (Observation.event e)).
    { intros e Member. apply interval_members in Member as (t & Bound & Here). exact (Idle t e Bound Here). }
    induction (interval f lo hi) as [|e tail IH]; [reflexivity|].
    pose proof (Quiet e (or_introl eq_refl)) as No. cbn [fold_left].
    specialize (IH (fun x H => Quiet x (or_intror H))).
    assert (Eq : forall q, advance q e = q).
    { intro q. unfold advance. destruct (Observation.event e); first [reflexivity|exfalso; apply No; exact I]. }
    rewrite Eq. exact IH.
  - intros t e T Here. specialize (Idle t e T Here). unfold update_ok.
    destruct (Observation.event e); first [exact I|exfalso; apply Idle; exact I].
Qed.

Lemma checked_join conf f start lo mid hi : checked_updates conf f start lo mid ->
  checked_updates conf f start mid hi -> checked_updates conf f start lo hi.
Proof.
  intros Left Right t e T Here. destruct (Nat.lt_ge_cases t mid);
    [exact (Left t e ltac:(lia) Here)|exact (Right t e ltac:(lia) Here)].
Qed.

Theorem change_span conf f start lo hi t e : start <= lo -> lo <= t < hi ->
  (forall j, length (f j) <= 1) -> In e (f t) ->
  (forall u x, lo <= u < hi -> In x (f u) -> changes (Observation.event x) -> u = t) ->
  update_ok conf (queue_at f start lo) e ->
  queue_at f start hi = advance (queue_at f start lo) e /\ checked_updates conf f start lo hi.
Proof.
  intros Early Range One Here Only Step.
  destruct (skip_span conf f start lo t ltac:(lia) ltac:(intros u x U X C; specialize (Only u x ltac:(lia) X C); lia))
    as (Before & Left).
  destruct (skip_span conf f start (S t) hi ltac:(lia) ltac:(intros u x U X C; specialize (Only u x ltac:(lia) X C); lia))
    as (After & Right).
  split.
  - rewrite After, <- Before. unfold queue_at. rewrite interval_snoc by lia.
    rewrite (single_point f t e One Here), fold_left_app. reflexivity.
  - eapply checked_join; [exact Left|]. eapply checked_join; [|exact Right]. intros u x U X.
    assert (u = t) by lia. subst u. rewrite (single_point f t e One Here) in X. destruct X as [<-|[]]. now rewrite Before.
Qed.
