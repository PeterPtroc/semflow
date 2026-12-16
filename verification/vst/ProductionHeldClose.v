From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionApply ProductionPrivateSteps.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionBufferAppend ProductionConsumerBegin
  ProductionCommitSpan ProductionConsumerClose ProductionControl ProductionCritical ProductionExecution ProductionHeldEntry ProductionHeldMutex
  ProductionHeldRead ProductionIntervalPool ProductionLockedPool ProductionMutexInterval ProductionPublicImage
  ProductionPublicQueue ProductionQueuePool ProductionRound ProductionSectionWrites ProductionSemop ProductionTraceFields
  ProductionWorkerBound SysV.
From SemFlow Require ConfigActors Input ProductionComposition ProductionDiagnostics ProgramLink.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).

(* An empty lane after a committed wait implies a broadcast token. Read the
   flag in the consumer's own imported memory before allowing the unlock. *)
Theorem deadline_held_empty_get points program call run conf tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell a actors x bytes common :
  let typ := lane a in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (first < t <= stop)%nat -> private_deadline run pid stop -> is_call_cont k -> x <> b ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> projected_state pool b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> lane_count (lane_bit typ) na nb = 0 ->
  exists last, (t < last <= stop)%nat /\
    batch_event run last pid sid unlock_batch Committed /\
    section run pid b sid conf tasks first last na nb live i na nb live i /\
    free_pool conf tasks (at_state run (S last)) b sid na nb live i /\
    (public_interval program b cfg tasks run first (S last) -> projected_state pool b bytes b common (at_state run (S last))) /\
    (forall limit, (last < limit)%nat -> private_deadline run pid limit -> exists finish dry,
    (last < finish <= limit)%nat /\ no_commit run pid (S last) finish /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish)).
Proof.
  intros typ pool Linked Exec Healthy Time End Caller Apart Begin Span Reserved Free State Interval Zero.
  destruct (held_buffer_entry points program call run conf tasks b cfg sid pid first t na nb live i _ bytes common
    Linked Exec Free (AcquireGet typ) Begin (proj1 Time) Span State
    (public_slice _ _ _ _ _ _ _ first t Interval ltac:(lia) ltac:(lia))) as (Before & Quiet & Held & Len & Queue).
  destruct (public_buffer_entry _ _ _ _ t stop _ _ _ _ _ _ _ _ _ _ _ Linked Exec Before
    (public_slice _ _ _ _ _ _ _ t stop Interval ltac:(lia) ltac:(lia)) Held (proj2 (proj2 (proj2 Reserved))))
    as (Stable & Map & synced & Import).
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free (proj1 (proj2 State)) Import)
    as (((Ok & Words & _) & _) & _ & v & Values & Range & Balance).
  pose proof (committed_admission (GetFor a) _ _ _ _ _ _ Balance Range
    (proj2 (committed_values _ _ _ _ _ _ Values Begin)) ltac:(intros z Eq; discriminate Eq) Zero) as Closed.
  destruct (deadline_consumer_close _ _ _ _ t stop _ _ _ _ base k x te _ _ _ _ _ _ _ bytes synced _ na nb
    Linked Exec Healthy ltac:(lia) End Caller Apart Reserved Stable Map Import Closed (proj1 Ok) Words Zero)
    as (last & Order & Event & (u & U & Local & View & BeforeUnlock) & Return).
  pose proof (extend_permits _ _ _ _ _ Quiet Local) as Silent.
  assert (Client : client_interval program b run (S first) last) by (intros j e B; apply (proj1 Interval); lia).
  destruct (held_span_mapping points program call run conf tasks b sid pid first u last na nb live i _
    Linked Exec Free (AcquireGet typ) Begin ltac:(lia) ltac:(lia) Client Silent BeforeUnlock) as (Q & Same).
  destruct (critical_prefix _ _ _ _ first last _ _ _ _ Exec ltac:(lia) (proj1 Free) (proj1 (proj2 Free))
    (AcquireGet typ) Begin Client Q) as (_ & _ & Attached & Locked).
  pose proof (proj2 (mutex_release_simulates _ _ _ _ _ (proj1 Locked) ReleaseUnlock
    (proj2 (attached_commit _ _ _ _ _ _ _ _ _ Exec Attached Event)))) as Released.
  assert (Current : mapping (host_of (at_state run last)) = mapping (host_of (at_state run first))).
  { rewrite Same, (proj1 (proj2 State)). exact (visible_backing _ _ _ _ View). }
  pose proof (staged_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (staged_empty _ _ _ _ _ _ _ _ _ _ typ Free Zero) Current) as Stage.
  pose proof (staged_release _ _ _ _ _ _ first last _ _ _ _ _ _ _ _ _ _ ltac:(lia) Q Begin Event Stage) as Section.
  exists last. split; [exact Order|]. split; [exact Event|]. split; [exact Section|].
  split; [exact (proj1 (section_free_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Client Free Section))|].
  split; [|exact Return]. intro Through. eapply public_same_mapping; [exact Linked|exact Exec| |exact State| |exact (eq_trans Released Current)].
  - lia.
  - exact Through.
Qed.

Theorem held_empty_get points program call run conf tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell a actors x bytes common :
  let typ := lane a in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (first < t < stop)%nat -> ~ running_at pid (at_state run stop) -> is_call_cont k -> x <> b ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> projected_state pool b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> lane_count (lane_bit typ) na nb = 0 ->
  exists last finish dry, (t < last < finish)%nat /\ (finish < stop)%nat /\
    batch_event run last pid sid unlock_batch Committed /\
    section run pid b sid conf tasks first last na nb live i na nb live i /\
    free_pool conf tasks (at_state run (S last)) b sid na nb live i /\
    projected_state pool b bytes b common (at_state run (S last)) /\
    no_commit run pid (S last) finish /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish).
Proof.
  intros typ pool L E H T End C X B S R F St I Z.
  destruct (deadline_held_empty_get points program call run conf tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell a actors x bytes common L E H ltac:(lia) (or_introl End) C X B S R F St I Z)
    as (last & O & Event & Sec & Free & Project & Resume).
  assert (last <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact E|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (finish & dry & Order & Quiet & At).
  assert (finish <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact At).
  exists last,finish,dry. split; [lia|]. split; [lia|].
  refine (conj Event (conj Sec (conj Free (conj (Project _) (conj Quiet At))))).
  eapply public_slice; [exact I|lia|lia].
Qed.
