From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import MainClosePublishCall MainReapTable ProcessCore ProcessSleep ProcessMutex ProductionActionSpan
  ProductionAllocation ProductionBalanceScan ProductionCollectCounts ProductionCollectDispatch ProductionCollectLoop
  ProductionCollectResume ProductionCommitSpan ProductionExecution ProductionFairClose ProductionFairReport
  ProductionParentHistory ProductionParentPrefix ProductionPermitInterval ProductionPrivateSteps ProductionReapSlots
  ProductionRootSpan ProductionSemop ProductionTraceFields SysV.
From SemFlow Require ConfigActors ConfigTask Input Protocol.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope nat_scope.

Lemma zero_excludes ids actors slots p bit : Zlength ids = Zlength actors -> NoDup ids -> tracks_forks ids slots ->
  live_count actors slots bit = 0%Z -> In p (outstanding slots) ->
  Input.role (worker_key ids actors p) = Input.Produces -> Input.kind (worker_key ids actors p) <> lane bit.
Proof.
  intros Size Distinct Tracked Zero Member Role Kind.
  apply outstanding_iff in Member. destruct (In_Znth _ _ Member) as (i & Range & Entry).
  rewrite (reaped_actor _ _ _ _ _ Size Distinct Tracked Range Entry) in Role, Kind.
  pose proof (live_count_clear actors slots i p bit (eq_trans (proj1 Tracked) Size) Range Entry) as Count.
  unfold WorkerActorResources.actor_is_producer, actor_bit in Count. rewrite Role, Kind in Count.
  pose proof (live_count_bounds actors (upd_Znth i slots None) bit).
  destruct bit; cbn [lane lane_bit andb Bool.eqb] in Count; lia.
Qed.

Lemma parent_publication run pid sid lo hi first last rel j typ amount :
  lo <= first < last -> last < hi -> private_span run pid lo first ->
  batch_event run first pid sid lock_batch Committed -> permit_interval run (Some pid) (S first) last ->
  batch_event run last pid sid rel Committed -> private_span run pid (S last) hi ->
  lo <= j < hi -> batch_event run j pid sid (publish_batch typ amount) Committed ->
  j = last /\ rel = publish_batch typ amount.
Proof.
  intros Time End Before Lock Held Release After Range [Act _].
  destruct (Nat.lt_trichotomy j first) as [Early|[->|Late]].
  - exfalso. exact (quiet_private _ _ _ _ Before j _ ltac:(lia) Act).
  - rewrite (proj1 Lock) in Act. discriminate Act.
  - destruct (Nat.lt_trichotomy j last) as [Inside|[->|Past]].
    + exfalso. exact (proj2 (permit_owner _ _ _ _ j Held ltac:(lia)) _ Act).
    + split; [reflexivity|pose proof (proj1 Release); congruence].
    + exfalso. exact (quiet_private _ _ _ _ After j _ ltac:(lia) Act).
Qed.

Section Collection.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (c : Collector) (sid : int)
  (conf : Input.Configuration) (records : list Input.InputRecord) (tasks : list ConfigTask.TaskEntry)
  (ids : list positive) (actors : list ConfigActors.ActorCell) (launch : Z -> positive -> nat -> Prop) (start finish : nat)
  (payload : list (option positive) -> mpred) (replay : Z -> positive -> nat -> nat -> Prop).
Let pid := root_pid call.
Let reported := reported_chain program call run c sid conf records tasks actors.
Let closed := closed_chain program call run c sid conf records tasks.
Let effect := fun table i child forked j t v =>
  call_history call run actors reported closed table i child forked j t v /\ replay i child forked j.

Theorem publication_after_wait slots n order final last k typ amount p :
  Zlength ids = Zlength actors -> NoDup ids ->
  collection call run c launch start finish payload effect slots n order final last ->
  tracks_forks ids slots -> n <= k < last -> batch_event run k pid sid (publish_batch typ amount) Committed ->
  In p (outstanding slots) -> Input.role (worker_key ids actors p) = Input.Produces ->
  Input.kind (worker_key ids actors p) = typ ->
  exists j, n <= j < k /\ action_at run j = Some (KernelEvent (ProcessAction pid (Reaped p Int.zero))).
Proof.
  intros Size Distinct Trace. induction Trace as [slots n Empty Head|slots n j u t v i child forked rest final last Range Entry
    Time Launch (Wait & Step & Reap & _) Gap Site Later [(s & Window & Row & Branch) _] Tail IH];
    intros Tracked Limit Publish Member Role Kind; [lia|].
  assert (After : t <= k).
  { destruct (Nat.lt_ge_cases k t); [|assumption]. exfalso. exact (proj1 Gap k _ ltac:(lia) (proj1 Publish)). }
  assert (Reported : s <= k).
  { destruct (Nat.lt_ge_cases k s); [|assumption]. exfalso.
    destruct Row as (_ & _ & e & state & index & na & nb & _ & _ & first & stop & Bounds & Before & Lock & Held & Release & End).
    destruct (parent_publication run pid sid t s first stop _ k _ _ ltac:(lia) ltac:(lia) Before Lock Held Release End ltac:(lia) Publish)
      as [_ Eq]. discriminate Eq. }
  pose proof (proj1 (cleared_slots _ _ _ _ Tracked Range Entry)) as Kept.
  apply (Permutation_in _ (remove_reported _ _ _ _ Tracked Range Entry)) in Member.
  destruct Member as [Same|Member].
  { subst p. exists j. split; [lia|exact Reap]. }
  destruct (Nat.lt_ge_cases k v) as [Now|Future].
  - exfalso. destruct Branch as [[_ Quiet]|[[_ Zero] (r & w & Bounds & End & Before & Close & AfterClose)]].
    + exact (deadline_local_quiet _ _ _ _ Quiet k _ ltac:(lia) (proj1 Publish)).
    + destruct (Nat.lt_ge_cases k r) as [Early|From].
      { exact (deadline_local_quiet _ _ _ _ Before k _ ltac:(lia) (proj1 Publish)). }
      destruct (Nat.lt_ge_cases k w) as [InCall|Late].
      2: { exact (deadline_local_quiet _ _ _ _ AfterClose k _ ltac:(lia) (proj1 Publish)). }
      destruct Close as (_ & _ & first & stop & Bounds' & End' & Lock & Held & Release & Pre & Post).
      destruct (parent_publication run pid sid r w first stop _ k _ _ ltac:(lia) End' Pre Lock Held Release Post ltac:(lia) Publish)
        as [_ Eq].
      apply (zero_excludes _ _ _ _ _ Size Distinct Kept Zero Member Role). rewrite Kind.
      destruct typ, (lane (actor_bit (Znth i actors))); first [reflexivity|discriminate Eq].
  - destruct (IH Kept ltac:(lia) Publish Member Role Kind) as (r & Bounds & Act). exists r. split; [lia|exact Act].
Qed.
End Collection.
