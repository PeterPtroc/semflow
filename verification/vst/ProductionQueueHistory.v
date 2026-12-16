From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionCritical ProductionExecution
  ProductionInitialPool ProductionLockedPool ProductionMutexInterval ProductionQueueImage ProductionQueueReplay
  ProductionRound ProductionSections ProductionSectionScan ProductionSemop SysV.
From SemFlow Require Input Observation ProductionDiagnostics ProgramLink.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Replay each actual successful batch using the queue imported at acquisition.
   A close, a log-only section and a wakeup on an empty lane leave both FIFOs alone. *)
Lemma section_represents run pid b sid conf tasks first last na nb live i xa xb out index q :
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  section run pid b sid conf tasks first last na nb live i xa xb out index ->
  represents conf tasks live q -> exists next, represents conf tasks out next.
Proof.
  intros Free (_ & _ & ac & rel & bytes & raw & m & after & next & base & final & Begin & _ & Map & Read & Edit & _) Images.
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Read) as (((Ok & _) & _) & _ & v & Values & Range & Balance).
  pose proof (proj2 (committed_values _ _ _ _ _ _ Values Begin)) as Check.
  destruct Edit as [r job after t side pa Index Match Store|ge n k x written t r after side Apart Get|t Zero| |t n after Count Store];
    try solve [exists q; exact Images].
  - assert (Batch : admission_batch (PutOn side) = begin_put_batch t) by (unfold side; destruct t; reflexivity).
    rewrite <- Batch in Check. destruct (committed_admission (PutOn side) _ _ _ _ _ _ Balance Range Check
      ltac:(intros z Eq; discriminate Eq)) as (Room & Lane).
    exists (enqueue q job). exact (proj1 (represented_put conf tasks live q r job na nb Images Ok Index Match Room Lane)).
  - destruct (represented_get conf tasks live q ge b n k x m written after na nb t r Images Get)
      as (job & tail & _ & _ & _ & New & _). now exists (Observation.replace t q tail).
Qed.

Theorem sections_represent points program call run b sid conf tasks start a d queue count stop na nb live i q :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run start) b sid a d queue count -> represents conf tasks queue q ->
  sections run b sid conf tasks start a d queue count stop na nb live i -> client_interval program b run start stop ->
  exists next, represents conf tasks live next.
Proof.
  intros Linked Exec Initial Start Steps. induction Steps as [|t u na nb live i Steps IH Le Quiet|
    first last pid na nb live i xa xb out index Steps IH Round]; intros Client.
  - now exists q.
  - apply IH. intros j e Range. apply Client. lia.
  - pose proof (proj1 Round) as Lt.
    assert (Prefix : client_interval program b run start first) by (intros j e Range; apply Client; lia).
    destruct (IH Prefix) as (before & Images).
    eapply section_represents; [|exact Round|exact Images].
    exact (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Prefix).
Qed.

Theorem acquired_queue points program call run b sid conf records tasks start stop first pid acquire :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  owner_steps run b sid conf tasks start stop -> (start <= first <= stop)%nat -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed ->
  exists na nb live i q, history run b sid conf tasks start first na nb live i /\
    free_pool conf tasks (at_state run first) b sid na nb live i /\ represents conf tasks live q /\
    Observation.snapshot_ok (Input.capacity conf) q (Z.to_nat na) (Z.to_nat nb).
Proof.
  intros Linked Exec Initial Client Owners Le Acquire Event.
  destruct (acquired_history _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Client Owners Le Acquire Event)
    as (na & nb & live & i & Steps).
  assert (Prefix : client_interval program b run start first) by (intros j e R; apply Client; lia).
  destruct (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Steps) as (_ & _ & _ & Free).
  destruct (sections_represent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec
    (initial_free_pool _ _ _ _ _ _ Initial) (represents_empty conf tasks) Steps Prefix) as (q & Images).
  exists na,nb,live,i,q. refine (conj Steps (conj Free (conj Images _))).
  destruct Free as (_ & _ & bytes & raw & m & v & _ & _ & (base & synced & _ & Ok & _) & _).
  exact (represented_snapshot _ _ _ _ _ _ Images Ok).
Qed.
