From Coq Require Import Lia List PArith ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBalanceScan ProductionBalanceSection ProductionCollectLoop
  ProductionCritical ProductionExecution ProductionFairEvent ProductionMutation ProductionMutexInterval ProductionMutexSchedule
  ProductionObservedTimeline ProductionPermitInterval ProductionQueueAgreement ProductionQueueReplay ProductionRound
  ProductionSectionScan ProductionSections ProductionSemop ProductionTimeline ProductionWorkerLog SysV.
From SemFlow Require Observation ProductionDiagnostics.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma batches_acquire op ac rel : change_batches op ac rel -> acquire_batch ac.
Proof. destruct op; try contradiction; intros [-> _]; constructor. Qed.

Lemma observed_change program call run conf records c start actors tasks ids stop f t e :
  observed_timeline program call run conf records c start actors tasks ids stop f -> In e (f t) ->
  changes (Observation.event e) -> exists pid first last, start <= first /\ In pid ids /\
    Observation.who e = ProductionAllocation.worker_key ids actors pid /\
    mutation run pid (shared_addr c) conf tasks records t (Observation.event e) first last.
Proof.
  intros (At & _) Here Changed. destruct (At t e Here) as (_ & _ & pid & Member & Who & _ & i & _ & _ & Ev).
  exists pid. remember (Observation.event e) as op. destruct Ev; try contradiction;
    match goal with H : located_row _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & _ & Located) end;
    destruct op; try contradiction; destruct Located as (first & last & Lo & Proof);
    exists first,last; exact (conj Lo (conj Member (conj Who Proof))).
Qed.

Lemma free_before_change points program call run b sid conf tasks records start lo stop na nb live i pid t op j k :
  execution program (linux points) call run -> client_interval program b run start stop ->
  free_pool conf tasks (at_state run lo) b sid na nb live i -> start <= j -> lo <= t < stop ->
  mutation run pid b conf tasks records t op j k -> lo <= j.
Proof.
  intros Exec Client (_ & Live & _) Early Range (actual & ac & rel & q & next & Time & Batches & Begin & Quiet & _ &
    (a & d & xs & index & used & pending & (Attached & Free & _) & _) & _).
  destruct (Nat.le_gt_cases lo j); [assumption|]. exfalso.
  destruct (critical_prefix _ _ _ _ j lo _ _ _ _ Exec ltac:(lia) Attached Free (batches_acquire _ _ _ Batches) Begin
    ltac:(intros z ev Z; apply Client; lia) ltac:(intros z p ev Z; apply Quiet; lia)) as (_ & _ & _ & Held).
  pose proof (proj2 (holds_iff _ _ _ pid (proj1 Held)) eq_refl) as Hold.
  pose proof (proj1 (holds_iff _ _ _ pid (proj1 Live)) Hold) as Bad. discriminate Bad.
Qed.

Lemma idle_no_change points program call run b sid conf tasks records start lo hi stop na nb live i pid t op j k :
  execution program (linux points) call run -> client_interval program b run start stop ->
  free_pool conf tasks (at_state run lo) b sid na nb live i -> permit_interval run None lo hi ->
  start <= j -> lo <= t < hi -> hi <= stop -> mutation run pid b conf tasks records t op j k -> False.
Proof.
  intros Exec Client Free Idle Early Time Limit Change.
  pose proof (free_before_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t _ _ _ Exec Client Free Early ltac:(lia) Change).
  destruct Change as (actual & ac & rel & q & next & Range & _ & Begin & _).
  destruct (Idle j pid _ ltac:(lia) (proj1 Begin)) as (p & Bad & _). discriminate Bad.
Qed.

Theorem section_change points program call run b sid conf tasks records start stop first last pid ac rel na nb live i
    peer t op j k :
  execution program (linux points) call run -> client_interval program b run start stop -> last < stop ->
  opened run b sid conf tasks start last first pid ac na nb live i ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> batch_event run last pid sid rel Committed ->
  start <= j -> first <= t <= last -> mutation run peer b conf tasks records t op j k ->
  peer = pid /\ j = first /\ k = last /\ first < t < last /\ change_batches op ac rel.
Proof.
  intros Exec Client Limit Open Free End Early Time Change.
  pose proof (free_before_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t _ _ _ Exec Client Free Early ltac:(lia) Change) as Lo.
  destruct Change as (actual & take & give & q & next & Range & Batches & Begin & Quiet & Release & _).
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Open))) as Lower.
  pose proof (held_excludes_commit points program call run b sid conf tasks start last first pid ac na nb live i Exec
    ltac:(intros z ev Z; apply Client; lia) Open Free) as Inside.
  assert (j = first) by (destruct (Nat.eq_dec j first); [assumption|exfalso; exact (Inside j peer take ltac:(lia) (proj1 Begin))]).
  subst j. destruct Open as (_ & Lt & Acquire & Lock & Held).
  assert (peer = pid /\ take = ac /\ actual = sid).
  { destruct Begin as (A & v & _ & V & _). destruct Lock as (B & w & _ & W & _). split; [congruence|split; congruence]. }
  destruct H as [-> [-> ->]].
  pose proof (release_time_unique run pid first k last sid _ _ ltac:(lia) Quiet Release Lt Held End) as ->.
  assert (give = rel) by (pose proof (proj1 Release); pose proof (proj1 End); congruence). subst give.
  exact (conj eq_refl (conj eq_refl (conj eq_refl (conj Range Batches)))).
Qed.
