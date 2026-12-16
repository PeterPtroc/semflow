From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionConsumerLog ProductionCritical ProductionExecution ProductionMutation
  ProductionQueueIdentity ProductionQueueReplay ProductionReplayFold.
From SemFlow Require Buffer ConfigOwned ConfigTask Input Observation Protocol.

Lemma lane_agreement bytes conf records tasks items left right :
  Input.valid_input bytes conf records -> NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  Forall2 (task_origin conf tasks) items left -> Forall2 (task_origin conf tasks) items right ->
  incl left (Input.tasks records) -> incl right (Input.tasks records) -> left = right.
Proof.
  intros Valid Unique L. revert right. induction L as [|j x js xs Origin Tail IH]; intros right R A B; inversion R; subst;
    [reflexivity|]. f_equal.
  - destruct (Input.valid_input_bounds _ _ _ Valid) as (_ & _ & _ & _ & _ & _ & Ids).
    eapply (ProductionQueueIdentity.key_unique _ _ _ _ Ids); [apply A; now left|apply B; now left|].
    eapply origin_id_unique; eassumption.
  - eapply IH; [eassumption|intros z Z; apply A; now right|intros z Z; apply B; now right].
Qed.

Lemma queue_agreement bytes conf records tasks live q q' i used pending index paid rest :
  Input.valid_input bytes conf records -> NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  represents conf tasks live q -> represents conf tasks live q' ->
  booked conf records i used pending q -> booked conf records index paid rest q' -> q = q'.
Proof.
  intros Valid Unique L R A B. assert (Same : forall t, Observation.pick t q = Observation.pick t q').
  { intro t. exact (lane_agreement _ _ _ _ _ _ _ Valid Unique (L t) (R t)
      (fun job => booked_member _ _ _ _ _ _ t job A) (fun job => booked_member _ _ _ _ _ _ t job B)). }
  destruct q,q'. f_equal; [exact (Same Protocol.A)|exact (Same Protocol.B)].
Qed.

Theorem pool_queue_unique bytes conf records tasks run b sid t q q' :
  Input.valid_input bytes conf records -> NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  pool_queue run b sid conf tasks records t q -> pool_queue run b sid conf tasks records t q' -> q = q'.
Proof.
  intros Valid Unique (na & nb & live & i & used & pending & Free & L & A)
    (xa & xb & out & index & paid & rest & Post & R & B).
  destruct (free_live_unique _ _ _ _ _ _ _ _ _ _ _ _ _ Free Post) as (_ & _ & ->).
  exact (queue_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Unique L R A B).
Qed.

Definition changes op := match op with
  | Observation.Enqueue _ _ _ | Observation.Dequeue _ _ _ => True | _ => False end.

Lemma mutation_step run pid b conf tasks records t e first last :
  mutation run pid b conf tasks records t (Observation.event e) first last ->
  exists sid ac rel q, first < t < last /\ change_batches (Observation.event e) ac rel /\
    ProductionSemop.batch_event run first pid sid ac SysV.Committed /\
    ProductionPermitInterval.permit_interval run (Some pid) (S first) last /\
    ProductionSemop.batch_event run last pid sid rel SysV.Committed /\
    pool_queue run b sid conf tasks records first q /\ update_ok conf q e /\
    pool_queue run b sid conf tasks records (S last) (advance q e).
Proof.
  intros (sid & ac & rel & q & next & Time & Batches & Begin & Held & End & Before & After & a & p & tm & Step).
  exists sid,ac,rel,q. refine (conj Time (conj Batches (conj Begin (conj Held (conj End (conj Before _)))))).
  unfold advance,update_ok. destruct (Observation.event e) as [|j|j na nb| | |j na nb| |j v|status|status]; try contradiction;
    cbn [Observation.observation_step Observation.stamp Observation.event] in Step.
  - destruct Step as (-> & Snap). exact (conj Snap After).
  - destruct Step as (tail & Head & -> & Snap). rewrite Head. split; [exists tail; exact (conj eq_refl Snap)|exact After].
Qed.
