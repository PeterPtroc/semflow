From Coq Require Import Lia List Sorting.Permutation ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionControl ProductionCritical ProductionExecution
  ProductionHeldEntry ProductionInitialPool ProductionMutexInterval ProductionMutexSchedule ProductionPublicImage
  ProductionPublicOrigin ProductionQueueReplay ProductionSections ProductionSectionScan ProductionSemop ProductionSpawn
  ProductionTraceBudget ProductionTraceReserve ProductionPermitInterval SysV.
From SemFlow Require Input ProductionComposition ProductionDiagnostics ProgramLink Protocol.

Local Notation linux := ProductionDiagnostics.linux_integration.

Definition opening_stock conf records := plan_rows (Input.plans_for conf Protocol.A records) ++
  plan_rows (Input.plans_for conf Protocol.B records) ++ lifetime conf.

Lemma rebook conf records i used pending other q : booked conf records i used pending q ->
  Permutation pending other -> booked conf records i used other q.
Proof. intros Before Move. eapply regroup; [exact Before|now apply Permutation_app_tail]. Qed.

Definition accounted_pool program b cfg tasks run conf records (stock : nat -> list Charge) : pool_predicate :=
  fun t na nb live i => public_at program b cfg tasks run t /\
    exists q used, represents conf tasks live q /\ booked conf records i used (stock t) q.

Lemma accounted_origin program call conf records tasks cfg run start b sid (stock : nat -> list Charge) :
  ProductionComposition.valid_invocation call conf records -> pool_origin call conf records (at_state run start) b sid ->
  (forall ep st, current_process (at_state run start) (root_pid call) = Some (process None ep (Running st)) ->
    ProductionMainChildren.mapped_inputs program b cfg tasks ep (state_mem st)) ->
  Permutation (opening_stock conf records) (stock start) ->
  initial_pool conf records tasks (at_state run start) b sid /\
  accounted_pool program b cfg tasks run conf records stock start 0%Z 0%Z nil 0%Z.
Proof.
  intros Valid Origin Inputs Open. destruct (public_origin _ _ _ _ _ _ _ _ _ Valid Origin Inputs)
    as (Initial & bytes & common & _ & _ & State & _).
  split; [exact Initial|]. split; [now exists bytes,common|].
  do 2 eexists. split; [apply represents_empty|exact (rebook _ _ _ _ _ _ _ (initial_booking _ _ _ Valid) Open)].
Qed.

Definition idle_stock run start stop (stock : nat -> list Charge) := forall t,
  start <= t < stop -> permit_interval run None t (S t) -> Permutation (stock t) (stock (S t)).

Lemma accounted_idle points program call run b cfg sid conf records tasks start stop stock :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  public_interval program b cfg tasks run start stop -> idle_stock run start stop stock ->
  idle_preserves run b sid conf tasks start stop (accounted_pool program b cfg tasks run conf records stock).
Proof.
  intros Linked Exec Interval Idle t a d xs j Range (Full & Initial & _) Quiet (State & q & used & Rep & Paid).
  pose proof (public_slice _ _ _ _ _ _ _ t (S t) Interval ltac:(lia) ltac:(lia)) as One.
  destruct (quiet_mapping _ _ _ _ _ _ _ _ _ Linked Exec (Nat.le_succ_diag_r t) Full Initial (proj1 One) Quiet
    ltac:(intros u op p _ _ _ Eq; discriminate Eq)) as (Same & _).
  split; [exact (transfer_same _ _ _ _ _ _ _ _ _ Linked Exec (Nat.le_succ_diag_r t) Same One State)|].
  exists q,used. exact (conj Rep (rebook _ _ _ _ _ _ _ Paid (Idle t Range Quiet))).
Qed.

(* The semid loaded by the current caller need not be named by the root's
   frame.  Both descriptions refer to the unique live set on this step. *)
Lemma scanned_sid points program call run b sid conf records tasks start first pid actual batch (P : pool_predicate) :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start first ->
  scan_with run b sid conf tasks start first P -> batch_event run first pid actual batch Committed -> actual = sid.
Proof.
  intros Linked Exec Initial Client Scan (_ & v & _ & SetId & _).
  assert (Live : exists owner, live_mutex (host_of (at_state run first)) sid owner).
  { destruct Scan as [(a & d & xs & j & Steps & _)|(u & p & ac & a & d & xs & j & Open & _)].
    - destruct (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Client Steps)
        as (_ & _ & _ & _ & Live & _). now exists None.
    - exists (Some p). exact (proj2 (proj2 (opened_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Linked Exec Initial Client Open))). }
  destruct Live as (owner & (values & Eq & _) & _). rewrite Eq in SetId. now injection SetId.
Qed.

Definition accounted_interval program run b cfg sid conf records tasks start stop stock :=
  initial_pool conf records tasks (at_state run start) b sid /\ public_interval program b cfg tasks run start stop /\
  accounted_pool program b cfg tasks run conf records stock start 0%Z 0%Z nil 0%Z /\ idle_stock run start stop stock /\
  owner_preserves run b sid conf tasks start stop (accounted_pool program b cfg tasks run conf records stock).

Theorem accounted_acquisition points program call run b cfg sid conf records tasks start stop stock first pid actual batch :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  accounted_interval program run b cfg sid conf records tasks start stop stock -> start <= first < stop ->
  acquire_batch batch -> batch_event run first pid actual batch Committed ->
  actual = sid /\ public_interval program b cfg tasks run first stop /\
  exists na nb live i, history run b sid conf tasks start first na nb live i /\
    free_pool conf tasks (at_state run first) b actual na nb live i /\
    accounted_pool program b cfg tasks run conf records stock first na nb live i.
Proof.
  intros Linked Exec (Initial & Interval & Seed & Idle & Owners) Time Acquire Event.
  pose proof (proj1 (public_slice _ _ _ _ _ _ _ start first Interval ltac:(lia) ltac:(lia))) as Prefix.
  pose proof (scan_invariant _ _ _ _ _ _ _ _ _ _ _ first _ Linked Exec Initial (proj1 Interval) Seed
    (accounted_idle _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Interval Idle) Owners ltac:(lia)) as Scan.
  pose proof (scanned_sid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Scan Event) as Eq. subst actual.
  destruct (acquired_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial (proj1 Interval) Scan ltac:(lia) Acquire Event)
    as (a & d & xs & j & Steps & Account).
  destruct (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Steps) as (_ & _ & _ & Free).
  split; [reflexivity|]. split; [eapply public_slice; [exact Interval|lia|lia]|].
  exists a,d,xs,j. exact (conj Steps (conj Free Account)).
Qed.

Definition available (stock : nat -> list Charge) t cost := exists rest, Permutation (stock t) (cost ++ rest).

(* Reorder only the unspent private portion. The already charged rows and
   the obligations in the two physical queues remain untouched. *)
Theorem funded_acquisition points program call run b cfg sid conf records tasks start stop stock first pid actual batch cost :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  accounted_interval program run b cfg sid conf records tasks start stop stock -> start <= first < stop ->
  acquire_batch batch -> batch_event run first pid actual batch Committed -> available stock first cost ->
  public_interval program b cfg tasks run first stop /\
  exists na nb live i q used pending, free_pool conf tasks (at_state run first) b actual na nb live i /\
    public_at program b cfg tasks run first /\ represents conf tasks live q /\
    booked conf records i used (cost ++ pending) q.
Proof.
  intros Linked Exec Scan Time Acquire Event (pending & Move).
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Scan Time Acquire Event)
    as (_ & Interval & a & d & xs & j & _ & Free & State & q & used & Rep & Paid).
  split; [exact Interval|]. exists a,d,xs,j,q,used,pending.
  exact (conj Free (conj State (conj Rep (rebook _ _ _ _ _ _ _ Paid Move)))).
Qed.
