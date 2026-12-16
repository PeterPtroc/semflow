From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAttachedPool ProductionBackingFrame ProductionExecution ProductionLockedPool
  ProductionMutexInterval ProductionMutexSchedule ProductionQueuePool ProductionTimedFrame ProductionWorkerRun.
From SemFlow Require ConfigOwned ConfigReadPrefix ConfigTask Input MainClight ProductionComposition ProductionDiagnostics
  ProductionParent ProgramLink SharedInit WorkerClight.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).

Definition pool_interval program run start stop b sid :=
  attached_backing (at_state run start) b SharedInit.shared_size /\ mutex_refines (host run start) sid None /\
  client_interval program b run start stop.

(* Only facts at the actual entry are needed. The queue and the admission
   check may come from different imports of the same bytes. *)
Definition entry_pool run start stop pid parent ep b cfg conf tasks :=
  forall t c op archived, (t < stop)%nat -> worker_entry conf tasks b cfg c op ->
    current_process (at_state run t) pid = Some (process parent ep (Running (c archived))) ->
    (start <= t)%nat /\ holds (host run t) pid /\
    exists bytes cap na nb live, mapping (host run t) = Some (shared_view b bytes) /\
      queue_view conf tasks b bytes cap na nb live /\
      exists raw m, import_shared (Some (shared_view b bytes)) raw = Some m /\ admitted_access op m b cap na nb.

Lemma pool_prefix points program call run start stop b sid t :
  execution program (linux points) call run ->
  pool_interval program run start stop b sid -> (start <= t <= stop)%nat ->
  attached_backing (at_state run t) b SharedInit.shared_size /\ exists owner, live_mutex (host run t) sid owner.
Proof.
  intros Exec (Full & Free & Client) Bound.
  assert (Prefix : client_interval program b run start t) by (intros i e R; apply Client; lia).
  split.
  { eapply attached_interval_backing; [exact Exec|exact (proj1 Bound)|exact Full|].
    intros i e R Act. destruct (Prefix _ _ R Act) as (op & -> & _). now exists op. }
  assert (First : live_mutex (host run start) sid None) by (split; [exact Free|intros p Eq; discriminate Eq]).
  destruct (interval_live_mutex _ _ _ _ _ _ _ _ _ Exec (proj1 Bound) First Prefix)
    as (owner & Live & _). now exists owner.
Qed.

Theorem entry_locked_pool points program call run start stop b sid pid parent ep cfg conf tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  pool_interval program run start stop b sid -> entry_pool run start stop pid parent ep b cfg conf tasks ->
  locked_pool run stop pid parent ep b cfg conf tasks.
Proof.
  intros Linked Exec Pool Entries t c op archived Limit Entry Found.
  destruct (Entries _ _ _ _ Limit Entry Found) as (From & Held & bytes & cap & na & nb & live & Map & Queue & raw & m & Import & Access).
  destruct (pool_prefix _ _ _ _ _ _ _ _ t Exec Pool ltac:(lia)) as (Attached & owner & Mutex).
  apply (holds_iff _ _ _ _ (proj1 Mutex)) in Held. subst owner.
  destruct Pool as (_ & _ & Client). split.
  - eapply owner_protected_view; [exact Linked|exact Exec|exact Attached|exact Mutex|].
    intros i e R; apply Client; lia.
  - destruct Attached as (Active & (old & View & Size) & Rights). rewrite Map in View. injection View as <-.
    assert (Memory : state_mem (c archived) = archived) by (destruct Entry; reflexivity).
    pose proof (proj2 (Rights pid _ _ Found eq_refl)) as Full. rewrite Memory in Full.
    split; [exact Full|]. exists bytes, raw, m, cap, na, nb, live.
    split; [unfold visible_mapping, uses_shared_view; rewrite Active; exact Map|].
    split; [now rewrite Zlength_correct|]. split; [exact Import|]. split; [|exact Access].
    eapply read_queue_view; [exact Queue|exact Import|]. rewrite Size. change (784 <= 18328). lia.
Qed.
