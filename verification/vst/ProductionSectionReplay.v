From SemFlow Require Import ProductionMutation ProductionMutationSpan ProductionChangeOrder ProductionQueueAgreement
  ProductionQueueIdentity ProductionReplaySpan ProductionSectionScan ProductionBalanceSection ProductionMutexInterval.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionBroadcast ProductionBufferAppend ProductionClosedPrefix ProductionCollectLoop ProductionDrain ProductionCritical ProductionEmitter ProductionEmptyCut ProductionExecution ProductionReplayFold
  ProductionFairCollection ProductionObservedTimeline ProductionPublicScan ProductionQueueReplay ProductionRound ProductionSections
  ProductionSemop ProductionTimeline ProductionTraceFields ProductionWorkerLog SysV.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Section Collection.
Context (points : ProcessSleep.TimedHost -> ProcessSleep.TimedEvent -> ProcessSleep.TimedHost -> list Observation.Point)
  (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive)
  (order : list positive) (final : list (option positive)) (last mark release : nat) (picked : nat -> Input.Task).
Let root := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let plan := fork_plan root ids actors records order picked.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Done : collected program call run conf records c start finish n sid actors tasks ids order final last mark release.
Hypothesis Owners : owner_path program run b cfg sid conf records tasks start last plan.
Hypothesis Scan : accounted_interval program run b cfg sid conf records tasks start last (balances run start plan).

Context (f : Samples).
Hypothesis Observed : observed_timeline program call run conf records c start actors tasks ids last f.
Hypothesis Valid : Input.valid_input (input_image call) conf records.

Let Client : client_interval program b run start last := proj1 (proj1 (proj2 Scan)).
Let One := one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed.

Definition faithful live q := represents conf tasks live q /\ exists i used pending, booked conf records i used pending q.

Lemma at_free_cut t na nb live i : t <= last -> history run b sid conf tasks start t na nb live i ->
  free_pool conf tasks (at_state run t) b sid na nb live i.
Proof.
  intros Limit H. exact (proj2 (proj2 (proj2 (history_pool points program call run b sid conf records tasks start t na nb live i Linked Exec
    (proj1 Scan) ltac:(intros j ev J; apply Client; lia) H)))).
Qed.

Section Held.
Context (first stop : nat) (pid : positive) (ac rel : list SemOp) (na nb : Z) (live : list Buffer.item) (i : Z).
Hypothesis Limit : stop < last.
Hypothesis Open : opened run b sid conf tasks start stop first pid ac na nb live i.
Hypothesis End : batch_event run stop pid sid rel Committed.
Let Free := at_free_cut first na nb live i (Nat.le_trans _ _ _ (Nat.lt_le_incl _ _ (proj1 (proj2 Open)))
  (Nat.lt_le_incl _ _ Limit)) (proj1 Open).

Lemma change_owner t e : first <= t < S stop -> In e (f t) -> changes (Observation.event e) ->
  Observation.who e = worker_key ids actors pid /\ mutation run pid b conf tasks records t (Observation.event e) first stop.
Proof.
  intros T Here Change. destruct (observed_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ Observed Here Change)
    as (peer & j & k & Early & _ & Who & Mutation).
  destruct (section_change points program call run b sid conf tasks records start last first stop pid ac rel na nb live i
    peer t _ j k Exec Client Limit Open Free End Early ltac:(lia) Mutation) as (-> & -> & -> & _). now split.
Qed.

Lemma unique_change t e u x : first <= t < S stop -> In e (f t) -> changes (Observation.event e) ->
  first <= u < S stop -> In x (f u) -> changes (Observation.event x) -> u = t.
Proof.
  intros T Here A U There B.
  destruct (change_owner t e T Here A) as (W & _). destruct (change_owner u x U There B) as (Y & _).
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Open))) as Lo.
  pose proof (held_excludes_commit points program call run b sid conf tasks start stop first pid ac na nb live i
    Exec ltac:(intros j ev J; apply Client; lia) Open Free) as Quiet.
  destruct (Nat.lt_trichotomy t u) as [Lt|[Eq|Gt]]; [|lia|]; exfalso.
  - destruct (changes_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Observed One Lt Here There (eq_trans W (eq_sym Y)) A B)
      as (j & peer & batch & J & Act). exact (Quiet j peer batch ltac:(lia) Act).
  - destruct (changes_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Observed One Gt There Here (eq_trans Y (eq_sym W)) B A)
      as (j & peer & batch & J & Act). exact (Quiet j peer batch ltac:(lia) Act).
Qed.

Theorem held_replay t e xa xb out index : first <= t < S stop -> In e (f t) -> changes (Observation.event e) ->
  faithful live (queue_at f start first) -> free_pool conf tasks (at_state run (S stop)) b sid xa xb out index ->
  faithful out (queue_at f start (S stop)) /\ checked_updates conf f start first (S stop).
Proof.
  intros T Here Change (Rep & ix & used & pending & Budget) Post.
  destruct (change_owner t e T Here Change) as (_ & Mutation).
  destruct (mutation_step _ _ _ _ _ _ _ e _ _ Mutation) as (actual & take & give & q & _ & _ & Begin & _ & _ &
    (a & d & items & j & paid & rest & Before & Image & Book) & Step &
    (a' & d' & items' & j' & paid' & rest' & After & Image' & Book')).
  assert (actual = sid).
  { destruct Begin as (_ & v & _ & V & _). pose proof Open as (_ & _ & _ & (_ & w & _ & W & _) & _). congruence. }
  subst actual. destruct (free_live_unique _ _ _ _ _ _ _ _ _ _ _ _ _ Before Free) as (_ & _ & ->).
  destruct (free_live_unique _ _ _ _ _ _ _ _ _ _ _ _ _ After Post) as (_ & _ & ->).
  pose proof (queue_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ Valid (unique_text _ _ _ _ _ _ _ _ _ _ _ _ _ Launch)
    Image Rep Book Budget) as Eq. subst q.
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Open))) as Lo.
  destruct (change_span conf f start first (S stop) t e Lo T One Here
    (fun u x => unique_change t e u x T Here Change) Step) as (-> & Check).
  split; [split; [exact Image'|now exists j',paid',rest']|exact Check].
Qed.
End Held.

(* A change of packed contents must have a witness in the sampled history. *)
Definition covers_sections := forall first stop pid na nb live i xa xb out index,
  stop < last -> history run b sid conf tasks start first na nb live i ->
  section run pid b sid conf tasks first stop na nb live i xa xb out index ->
  unchanged f first (S stop) -> live = out.

Theorem sections_replay : covers_sections -> forall t na nb live i, t <= last ->
  history run b sid conf tasks start t na nb live i ->
  faithful live (queue_at f start t) /\ checked_updates conf f start start t.
Proof.
  intros Cover t na nb live i Limit Steps. revert Limit.
  induction Steps as [|t u na nb live i Steps IH Range Quiet|
    first stop pid na nb live i xa xb out index Steps IH Round]; intro Limit.
  - unfold queue_at, interval. rewrite Nat.sub_diag. split.
    + split; [apply represents_empty|eexists _,_,_; exact (initial_booking _ _ _ Valid)].
    + intros j e T. lia.
  - destruct (IH ltac:(lia)) as (Rep & Before).
    pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
    pose proof (at_free_cut t na nb live i ltac:(lia) Steps) as Free.
    assert (Idle : unchanged f t u).
    { intros j e T Here Change. destruct (observed_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ Observed Here Change)
        as (pid & a & d & Early & _ & _ & Mutation).
      exact (idle_no_change points program call run b sid conf tasks records start t u last na nb live i pid j _ a d
        Exec Client Free Quiet Early T Limit Mutation). }
    destruct (skip_span conf f start t u ltac:(lia) Idle) as (-> & After).
    exact (conj Rep (checked_join _ _ _ _ _ _ Before After)).
  - pose proof (proj1 Round) as Lt. destruct (IH ltac:(lia)) as (Rep & Before).
    pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
    destruct (Classical_Prop.classic (exists t e, first <= t < S stop /\ In e (f t) /\ changes (Observation.event e)))
      as [(t & e & T & Here & Change)|NoneSeen].
    + pose proof (at_free_cut (S stop) xa xb out index Limit (sections_release _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps Round)) as Post.
      destruct Round as (_ & Locked & ac & rel & bytes & raw & m & after & next & base & mfinal & Begin & End & _ & _ & Edit & _).
      assert (Acquire : acquire_batch ac) by (destruct Edit; constructor).
      assert (Open : opened run b sid conf tasks start stop first pid ac na nb live i)
        by exact (conj Steps (conj Lt (conj Acquire (conj Begin Locked)))).
      destruct (held_replay first stop pid ac rel na nb live i ltac:(lia) Open End t e xa xb out index T Here Change Rep Post)
        as (Result & After). exact (conj Result (checked_join _ _ _ _ _ _ Before After)).
    + assert (Idle : unchanged f first (S stop)) by (intros t e T Here Change; apply NoneSeen; exists t,e; exact (conj T (conj Here Change))).
      pose proof (Cover first stop pid na nb live i xa xb out index ltac:(lia) Steps Round Idle) as Eq.
      destruct (skip_span conf f start first (S stop) ltac:(lia) Idle) as (-> & After).
      rewrite <- Eq. exact (conj Rep (checked_join _ _ _ _ _ _ Before After)).
Qed.
End Collection.
