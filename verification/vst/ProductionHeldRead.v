From Coq Require Import Arith Lia PArith.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessMutex ProductionControl ProductionCritical
  ProductionExecution ProductionHeldProgress ProductionLockedView ProductionMutexInterval ProductionPermitInterval ProductionQueuePool
  ProductionSectionWrites ProductionSemop ProductionTraceAcquire ProductionWorkerBound SysV.
From SemFlow Require ProcessLinuxFile ProcessProjectionLifecycle ProductionComposition ProductionDiagnostics
  ProgramLink SharedProjection TraceLockedEntry TraceRecordProof.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation vint := TraceRecordProof.vint.

From SemFlow Require Export ProductionPrivateSteps.

Lemma extend_permits run pid first n u :
  permit_interval run (Some pid) first n -> local_interval run pid n u -> permit_interval run (Some pid) first u.
Proof.
  intros Quiet Local j p op R. destruct (lt_dec j n); [apply Quiet; lia|apply (local_permits _ _ _ _ Local); lia].
Qed.

Theorem progress_held_read points program call run conf tasks b sid pid parent ep first n (cut : nat -> Prop) na nb live i acquire release
    xa xb out index base k rb ev actor who task code :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> first < n -> cut n -> view_progress program (linux points) call run pid cut ->
  held_clients program b run pid first n cut -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  at_control pid parent ep b base (TraceLockedEntry.at_trace_count_acquire k (ptr rb) ev actor who task code b) (at_state run n) ->
  exists j t r, n <= j < t /\ cut t /\ local_interval run pid n t /\
    permit_interval run (Some pid) (S first) t /\
    staged run b conf tasks first j na nb live i acquire release xa xb out index /\
    count_read run j pid b base r /\ mapping (host run t) = mapping (host run j) /\
    mapping (host run j) = mapping (host run n) /\
    at_control pid parent ep b base (TraceLockedEntry.at_trace_count_guard k (ptr rb) ev actor who task code b r) (at_state run t).
Proof.
  intros Linked Exec Healthy Free Acq Begin From Time Progress Clients Quiet Stage Start.
  pose proof (held_clients_here _ _ _ _ _ _ _ Clients Time) as Client.
  destruct (critical_prefix _ _ _ _ first n _ _ _ _ Exec From (proj1 Free) (proj1 (proj2 Free)) Acq Begin Client Quiet)
    as (_ & _ & Initial & Mutex).
  pose proof (held_guarded_view _ _ _ _ _ _ _ _ _ _ Linked Exec From Initial Mutex Clients) as Stable.
  destruct Start as (old & current & m & Found0 & Idle0 & Map0 & Len & Original).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Len Original) as (fresh0 & Sync0 & Refresh).
  pose proof (visible_backing _ _ _ _ Map0) as CurrentMap.
  pose proof (staged_count_load _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Free Begin Stage Initial CurrentMap Sync0) as Count.
  set (c := TraceLockedEntry.at_trace_count_acquire k (ptr rb) ev actor who task code b).
  destruct (progress_view_selects _ _ _ _ n n cut pid parent ep (c m, Some (shared_view b current))
    Exec Progress (le_n n) Time Stable ltac:(intros z e B; lia) (conj Found0 (conj Idle0 Map0))
    (trace_acquire_ready _ _ _ _ _ _ k (ptr rb) ev actor who task code _ _ _ _ _ Linked Refresh Count))
    as (j & event & Bounds & Cut & Limit & Local & (Found1 & Idle1 & Map1) & Action & Self & Move).
  cbn [fst snd] in Found1, Map1.
  assert (At : at_control pid parent ep b base c (at_state run j)).
  { exists old,current,m. exact (conj Found1 (conj Idle1 (conj Map1 (conj Len Original)))). }
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j,event; now split).
  destruct (selected_trace_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked At Action Self Clean Move) as (r & Read & Reply).
  assert (Cert : c_ticket (at_state run j) pid).
  { split; [|left; exact (proj1 Stable j ltac:(lia) Cut Local)].
      intros prog a Link _ _ whole _ q src fresh Present Active Before target reduced Reduce _.
    change (current_process (at_state run j) pid = Some q) in Present. rewrite Found1 in Present. injection Present as <-.
    change (Running (c m) = Running src) in Active. injection Active as <-.
    cbn [c TraceLockedEntry.at_trace_count_acquire TraceAtomic.trace_acquire_call with_mem] in Reduce.
    inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
    left. apply Mem.unchanged_on_refl. }
  specialize (Limit ltac:(pose proof (proj1 Read); congruence) Cert).
  pose proof (eq_trans (visible_backing _ _ _ _ Map1) (eq_sym CurrentMap)) as BeforeMap.
  assert (Current : staged run b conf tasks first j na nb live i acquire release xa xb out index)
    by (eapply staged_move; [exact Stage|exact BeforeMap]).
  assert (More : local_interval run pid n (S j)).
  { apply local_interval_step; [exact Local|]. intros; split; [|exact Cert]. pose proof (proj1 Read). congruence. }
  destruct (critical_prefix _ _ _ _ first (S j) _ _ _ _ Exec ltac:(lia) (proj1 Free) (proj1 (proj2 Free)) Acq Begin)
    as (_ & _ & Attached & Held); [exact (Clients (S j) ltac:(lia) Limit More)|exact (extend_permits _ _ _ _ _ Quiet More)|].
  pose proof (held_guarded_view _ _ _ _ first (S j) _ _ _ _ Linked Exec ltac:(lia) Attached Held
    (held_clients_suffix _ _ _ _ _ _ (S j) _ Clients ltac:(lia) More)) as TailStable.
  destruct Read as (Tick & Range & bytes & fresh & Visible & Sync & Load & Transition).
  destruct Transition as (Map & Same & Rest).
  assert (View : visible_mapping (at_state run (S j)) (Some pid) = Some (shared_view b bytes)).
  { unfold visible_mapping, uses_shared_view. rewrite (proj1 Attached). now rewrite Same. }
  pose proof (TraceLockedEntry.trace_count_guard_path (globalenv program) k (ptr rb) ev actor who task code b r) as Path.
  pose proof (unchanged_view_path _ _ _ _ (control_path_at _ _ _ fresh Path)
    (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Sync)) as Steps.
  destruct (progress_locked_call _ _ _ _ (S j) cut _ _ _ _ _ _ _ _
    (TraceLockedEntry.at_trace_count_guard k (ptr rb) ev actor who task code b r fresh, Some (shared_view b bytes))
    Linked Exec Healthy Limit Progress
    TailStable Reply View Sync ltac:(intro; now split) ltac:(intros mem E; discriminate E) Steps)
    as (t & T & TimeT & Tail & Found & Idle & Mapped).
  assert (Whole : local_interval run pid n t).
  { intros u e R. destruct (lt_dec u (S j)); [apply More; lia|apply Tail; lia]. }
  exists j,t,r. split; [lia|]. refine (conj TimeT (conj Whole (conj (extend_permits _ _ _ _ _ Quiet Whole)
    (conj Current (conj (conj Tick (conj Range _)) (conj _ _)))))).
  - exists bytes,fresh. exact (conj Visible (conj Sync (conj Load (conj Map (conj Same Rest))))).
  - rewrite Map. exact (visible_backing _ _ _ _ Mapped).
  - split; [exact BeforeMap|]. exists bytes,bytes,fresh. exact (conj Found (conj Idle (conj Mapped (conj eq_refl Sync)))).
Qed.

Theorem held_read points program call run conf tasks b sid pid parent ep first n stop na nb live i acquire release
    xa xb out index base k rb ev actor who task code :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> first < n <= stop -> ~ running_at pid (at_state run stop) ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  at_control pid parent ep b base (TraceLockedEntry.at_trace_count_acquire k (ptr rb) ev actor who task code b) (at_state run n) ->
  exists j t r, n <= j < t /\ t < stop /\ local_interval run pid n t /\
    permit_interval run (Some pid) (S first) t /\
    staged run b conf tasks first j na nb live i acquire release xa xb out index /\
    count_read run j pid b base r /\ mapping (host run t) = mapping (host run j) /\
    mapping (host run j) = mapping (host run n) /\
    at_control pid parent ep b base (TraceLockedEntry.at_trace_count_guard k (ptr rb) ev actor who task code b r) (at_state run t).
Proof.
  intros Linked Exec Healthy Free Acq Begin Time End Client Quiet Stage Start.
  destruct (progress_held_read points program call run conf tasks b sid pid parent ep first n (fun t => t <= stop)
    na nb live i acquire release xa xb out index base k rb ev actor who task code Linked Exec Healthy Free Acq Begin
    (proj1 Time) (proj2 Time) (or_introl (ex_intro _ stop (conj eq_refl (or_introl End)))) (bounded_held_clients _ _ _ _ _ _ _ Client)
    Quiet Stage Start) as (j & t & r & J & T & Rest).
  assert (t <> stop).
  { intro Eq. subst t. destruct Rest as (_ & _ & _ & _ & _ & _ & Here). apply End. eapply control_running; exact Here. }
  exists j,t,r. split; [exact J|]. split; [lia|exact Rest].
Qed.
