From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionBalance ProductionBufferAppend
  ProductionBufferRemove ProductionCritical ProductionExecution ProductionInitialPool ProductionMutexInterval
  ProductionPermitInterval ProductionRound ProductionSections ProductionSemop ProductionTraceFields Protocol SysV.
From SemFlow Require Buffer Input ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Open Scope Z_scope.

Definition broadcast run sid lane start stop := exists first last pid count,
  (start <= first < last /\ last < stop)%nat /\ 0 < count /\
  batch_event run first pid sid lock_batch Committed /\ permit_interval run (Some pid) (S first) last /\
  batch_event run last pid sid (publish_batch lane count) Committed.

Definition surplus lane v na nb := match lane with A => ready_a v - na | B => ready_b v - nb end.

Lemma excess_origin b m na nb ac rel xa xb v lane :
  settlement b m na nb ac rel xa xb ->
  0 < surplus lane (sum_batch rel (sum_batch ac v)) xa xb ->
  0 < surplus lane v na nb \/ (ac = lock_batch /\ exists count, 0 < count /\ rel = publish_batch lane count).
Proof.
  destruct 1 as [[]|[]|[] Zero| |[] n Count Closed]; destruct lane;
    unfold surplus, bumped, reduced, Buffer.count_delta; cbn; intro Excess;
    try solve [left; lia].
  all: destruct (Z.eq_dec n 0); [left; lia|right; split; [reflexivity|exists n; split; [lia|reflexivity]]].
Qed.

Lemma broadcast_extend run sid lane start t u : (t <= u)%nat -> broadcast run sid lane start t -> broadcast run sid lane start u.
Proof. intros Le (first & last & pid & n & Time & More). exists first,last,pid,n. split; [lia|exact More]. Qed.

(* Removing one job also removes one permit. An empty take can only
   consume an excess permit, and only a close can have produced one. *)
Theorem surplus_broadcast points program call run b sid conf records tasks start stop na nb live i lane :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> history run b sid conf tasks start stop na nb live i ->
  client_interval program b run start stop -> forall values,
    semaphore_set (host run stop) = Some (sid,values) -> 0 < surplus lane values na nb -> broadcast run sid lane start stop.
Proof.
  intros Linked Exec Initial Steps. unfold history in Steps.
  induction Steps as [|t u na nb live i Steps IH Le Quiet|first last pid na nb live i xa xb out index Steps IH Round];
    intros Client values Sem Excess.
  - rewrite (proj1 (proj2 Initial)) in Sem. injection Sem as <-. destruct lane; cbn in Excess; lia.
  - pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
    assert (Prefix : client_interval program b run start t) by (intros j e B; apply Client; lia).
    assert (Suffix : client_interval program b run t u) by (intros j e B; apply Client; lia).
    pose proof (proj2 (proj2 (proj2 (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Steps)))) as Pool.
    rewrite (proj1 (interval_permits _ _ _ _ _ _ _ _ _ Exec Le (proj1 (proj2 Pool)) Suffix Quiet)) in Sem.
    exact (broadcast_extend _ _ _ _ _ _ Le (IH Prefix values Sem Excess)).
  - destruct Round as (Lt & Quiet & ac & rel & bytes & raw & m & after & next & base & final & Begin & End & Map & Import & Edit & _).
    pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
    assert (Prefix : client_interval program b run start first) by (intros j e B; apply Client; lia).
    assert (Locked : client_interval program b run (S first) last) by (intros j e B; apply Client; lia).
    pose proof (proj2 (proj2 (proj2 (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Steps)))) as Pool.
    destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Pool Map Import) as (Image & Size & v & Values & Range & Balance).
    destruct (committed_values _ _ _ _ _ _ Values Begin) as (Middle & Check).
    destruct (counted_edit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Balance Range Check Edit) as (_ & _ & Done).
    assert (Acquire : acquire_batch ac) by (destruct Done; constructor).
    destruct (critical_prefix _ _ _ _ _ _ _ _ _ _ Exec Lt (proj1 Pool) (proj1 (proj2 Pool)) Acquire Begin Locked Quiet)
      as (_ & Same & _). rewrite <- Same in Middle.
    rewrite (proj1 (committed_values _ _ _ _ _ _ Middle End)) in Sem. injection Sem as <-.
    destruct (excess_origin _ _ _ _ _ _ _ _ _ _ Done Excess) as [Earlier|(-> & n & Positive & ->)].
    + exact (broadcast_extend _ _ _ _ first (S last) ltac:(lia) (IH Prefix v Values Earlier)).
    + exists first,last,pid,n. split; [lia|exact (conj Positive (conj Begin (conj Quiet End)))].
Qed.

Theorem empty_take_broadcast points program call run b sid conf records tasks start t na nb live i lane pid :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start t ->
  history run b sid conf tasks start t na nb live i -> lane_count (lane_bit lane) na nb = 0 ->
  batch_event run t pid sid (begin_get_batch lane) Committed -> broadcast run sid lane start t.
Proof.
  intros Linked Exec Initial Client Steps Empty Take.
  destruct (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Client Steps)
    as (_ & _ & _ & _ & ((v & Values & Range & _) & _) & _).
  pose proof (proj2 (committed_values _ _ _ _ _ _ Values Take)) as Check.
  pose proof (bounded_set_nonnegative _ (checked_batch_range _ _ _ Check Range)) as Nonnegative.
  apply (surplus_broadcast _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Client v Values).
  destruct lane; unfold nonnegative in Nonnegative; cbn in Nonnegative, Empty |- *; lia.
Qed.
