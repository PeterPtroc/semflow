From Coq Require Import Arith Lia List PArith ZArith.
From compcert Require Import AST Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionConcurrentFork ProductionControl ProductionCritical
  ProductionCriticalImage ProductionExecution ProductionLockedView ProductionMutexInterval ProductionMutexSchedule
  ProductionQueuePool ProductionRound ProductionSectionWrites ProductionSemop ProductionTimedFrame SysV.
From SemFlow Require ProductionDiagnostics ProgramLink SharedInit TraceAtomic TraceLockedEntry TraceRecordProof.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation acquire_at := TraceLockedEntry.at_trace_count_acquire.
Local Open Scope nat_scope.

(* The protocol is needed only until the next nonlocal action of the
   owner. In particular it says nothing about cleanup after unlocking. *)
Definition held_clients program b run pid first n (cut : nat -> Prop) := forall t,
  n <= t -> cut t -> local_interval run pid n t -> client_interval program b run (S first) t.

Lemma held_clients_suffix program b run pid first n t cut :
  held_clients program b run pid first n cut -> n <= t -> local_interval run pid n t ->
  held_clients program b run pid first t cut.
Proof.
  intros Clients Time Left u Later Limit Right. apply Clients; [lia|exact Limit|].
  intros j e Range. destruct (Nat.lt_ge_cases j t); [apply Left|apply Right]; lia.
Qed.

Lemma held_clients_here program b run pid first n cut :
  held_clients program b run pid first n cut -> cut n -> client_interval program b run (S first) n.
Proof. intros Clients Limit. apply Clients; [lia|exact Limit|intros j e B; lia]. Qed.

Lemma bounded_held_clients program b run pid first n stop :
  client_interval program b run (S first) stop -> held_clients program b run pid first n (fun t => t <= stop).
Proof. intros Client t From Time Local j e B. apply Client. lia. Qed.

Lemma held_guarded_view points program call run first n pid b sid cut :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> first < n ->
  attached_backing (at_state run n) b SharedInit.shared_size -> live_mutex (host run n) sid (Some pid) ->
  held_clients program b run pid first n cut -> guarded_view run pid n cut.
Proof.
  intros Linked Exec From Attached Mutex Clients. split.
  { intros j Time Limit Local. pose proof (Clients j Time Limit Local) as Client.
    destruct (interval_live_mutex _ _ _ _ n j b _ _ Exec Time Mutex ltac:(intros i e R; apply Client; lia))
      as (owner & Live & Stable). exact (proj2 (holds_iff _ _ _ _ (proj1 Live)) (Stable pid eq_refl Local)). }
  intros j event Time Limit Local Act Other.
  assert (More : local_interval run pid n (S j)) by (apply local_interval_step; [exact Local|congruence]).
  pose proof (Clients (S j) ltac:(lia) Limit More) as Client.
  exact (proj2 (owner_protected_view _ _ _ _ n (S j) _ _ _ _ Linked Exec Attached Mutex
    ltac:(intros z e B; apply Client; lia)) j event ltac:(lia) Local Act Other).
Qed.

Lemma staged_count_load run b conf tasks first n na nb live i acquire release xa xb out index sid pid bytes raw fresh :
  free_pool conf tasks (at_state run first) b sid na nb live i -> batch_event run first pid sid acquire Committed ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  attached_backing (at_state run n) b SharedInit.shared_size -> mapping (host run n) = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) raw = Some fresh -> Mem.load Mint32 fresh b 788 = Some (TraceRecordProof.vint index).
Proof.
  intros Free Begin (old & base & m & after & next & src & final & Map & Import & Edit & Rows & View & Direct)
    (_ & (actual & Mapped & Size) & _) Current Sync.
  rewrite Current in Mapped, View. injection Mapped as <-. injection View as <-.
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as (Image & _ & v & Values & Range & Balance).
  destruct (counted_edit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Balance Range
    (proj2 (committed_values _ _ _ _ _ _ Values Begin)) Edit) as (Middle & _).
  destruct (counted_suffix _ _ _ _ _ _ _ _ _ _ Rows Middle) as (Last & _).
  change (Z.of_nat (length bytes) = 18328)%Z in Size.
  exact (proj2 (proj1 (counted_peer _ _ _ _ _ _ _ _ _ _ _ _ Direct Sync ltac:(lia) Last))).
Qed.

Lemma trace_acquire_ready program ext call pid parent ep k rb ev actor who task code b archived bytes fresh index :
  ProgramLink.linked = Some program -> import_shared (Some (shared_view b bytes)) archived = Some fresh ->
  Mem.load Mint32 fresh b 788 = Some (TraceRecordProof.vint index) -> forall s, pid = root_pid call ->
  exact_view pid parent ep (acquire_at k rb ev actor who task code b archived, Some (shared_view b bytes)) s ->
  ~ returned call s /\ pid_enabled program ext pid s.
Proof.
  intros Linked Refresh Load s Root (Found & Idle & Map). cbn [fst snd] in Found, Map. split.
  - intros (status & pr & mem & Present & _ & Return). rewrite Root in Found.
    assert (pr = process parent ep (Running (acquire_at k rb ev actor who task code b archived))) as -> by congruence.
    discriminate Return.
  - unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate Map].
    eapply attached_schedule_enabled; [exact Linked|exact Uses|exact Idle|].
    eapply Scheduled with (p := process parent ep (Running (acquire_at k rb ev actor who task code b archived)))
      (original := acquire_at k rb ev actor who task code b archived) (synchronized := fresh) (w' := host_of s)
      (region := Some (shared_view b bytes)) (l := Running (Returnstate (TraceRecordProof.vint index)
        (TraceLockedEntry.load_index_cont k rb ev actor who task code b) fresh)).
    + exact Found.
    + reflexivity.
    + rewrite Map. exact Refresh.
    + unfold acquire_at, TraceAtomic.trace_acquire_call, syscall. cbn [with_mem]. apply ReduceAcquireLoad. exact Load.
    + cbn [reconcile state_mem]. rewrite Map. exact (shared_snapshot_round_trip _ _ _ Refresh).
Qed.
