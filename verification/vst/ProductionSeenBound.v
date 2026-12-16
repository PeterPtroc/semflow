From SemFlow Require Import ProductionSectionReplay ProductionCountedInterval ProductionTransferCount ProductionResults
  ProductionConsumerLoop ProductionMutexSchedule ProductionMutation ProductionMutationSpan ProductionChangeOrder ProductionQueueAgreement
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

Local Lemma distinct_keys {A B : Type} (key : A -> B) ids x y : NoDup (map key ids) ->
  In x ids -> In y ids -> key x = key y -> x = y.
Proof.
  induction ids as [|p ids IH]; [intros _ H; contradiction|].
  intros Dist [<-|X] [Eq|Y] Same; inversion Dist as [|? ? Fresh Rest]; subst; try reflexivity.
  - exfalso. apply Fresh. rewrite Same. now apply in_map.
  - exfalso. apply Fresh. rewrite <- Same. now apply in_map.
  - exact (IH Rest X Y Same).
Qed.

Local Lemma one_seen f a t : length (f t) <= 1 -> seen f a t (S t) <> 0 ->
  exists e, In e (f t) /\ Input.actor_key_eqb (Observation.who e) a = true /\ changes (Observation.event e) /\
    seen f a t (S t) = 1.
Proof.
  unfold seen, interval. replace (S t - t) with 1 by lia. cbn [seq flat_map]. rewrite app_nil_r.
  intros One Nonzero. destruct (f t) as [|e [|p es]]; cbn [length] in One; [contradiction Nonzero; reflexivity| |lia].
  exists e. split; [now left|]. unfold queue_points,track in *. cbn [filter] in *.
  destruct (Input.actor_key_eqb (Observation.who e) a) eqn:Eq; [|contradiction Nonzero; reflexivity].
  split; [reflexivity|]. cbn [filter] in *. destruct (Observation.event e); first [split; [exact I|reflexivity]|contradiction Nonzero; reflexivity].
Qed.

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

Let key := worker_key ids actors.

(* A row cannot straddle a cut at which the pool is unlocked. Charge it
   to the actual release and skip all intervening scheduler steps. *)
Lemma charge_change child t hi na nb live i : In child ids -> t < hi <= last ->
  free_pool conf tasks (at_state run hi) b sid na nb live i -> seen f (key child) t (S t) <> 0 ->
  exists k, t < k < hi /\ seen f (key child) t (S t) = 1 /\ unchanged f (S t) (S k) /\
    transfers run child (S k) = transfers run child k + 1.
Proof.
  intros Member Time (_ & Live & _) Nonzero.
  destruct (one_seen _ _ _ (One t) Nonzero) as (e & Here & Match & Change & Count).
  destruct (observed_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ Observed Here Change)
    as (pid & j & k & Early & InIds & Who & Mutation).
  assert (pid = child).
  { assert (Names : NoDup (map (fun p => Input.actor_name (key p)) ids)).
    { rewrite <- map_map. unfold key. rewrite (assigned_actors _ _ _ _ _ _ _ _ _ _ _ _ _ Launch).
      exact (roster_names _ _ _ Valid). }
    apply (distinct_keys _ _ _ _ Names InIds Member). rewrite Who in Match. now apply String.eqb_eq. }
  subst pid.
  destruct Mutation as (actual & ac & rel & q & next & Span & Batches & Begin & Held & End & _).
  pose proof (batches_acquire _ _ _ Batches) as Acquire.
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ j _ _ _ Linked Exec Scan ltac:(lia) Acquire Begin)
    as (Eq & _ & a & d & items & index & Steps & (Attached & Free & _) & _). subst actual.
  assert (k < hi) as Limit.
  { destruct (Nat.lt_ge_cases k hi); [assumption|exfalso].
    destruct (critical_prefix _ _ _ _ j hi _ _ _ _ Exec ltac:(lia) Attached Free Acquire Begin
      ltac:(intros z ev Z; apply Client; lia) ltac:(intros z p ev Z; apply Held; lia)) as (_ & _ & _ & Locked).
    pose proof (proj2 (holds_iff _ _ _ child (proj1 Locked)) eq_refl) as Hold.
    pose proof (proj1 (holds_iff _ _ _ child (proj1 Live)) Hold) as Bad. discriminate Bad. }
  exists k. split; [lia|]. split; [exact Count|]. split.
  - assert (Open : opened run b sid conf tasks start k j child ac a d items index)
      by (split; [exact Steps|split; [lia|exact (conj Acquire (conj Begin Held))]]).
    intros u x U There Changed.
    pose proof (unique_change points program call run conf records c start finish n sid actors tasks ids order last picked
      Linked Exec Launch Scan f Observed j k child ac rel a d items index ltac:(lia) Open End t e u x ltac:(lia) Here Change
      ltac:(lia) There Changed). lia.
  - rewrite (transfer_commit _ _ _ _ _ End). destruct (Observation.event e); try contradiction;
      destruct Batches as [_ ->]; reflexivity.
Qed.

Theorem seen_bound child hi na nb live i : In child ids -> hi <= last ->
  free_pool conf tasks (at_state run hi) b sid na nb live i -> forall lo, lo <= hi ->
  transfers run child lo + seen f (key child) lo hi <= transfers run child hi.
Proof.
  intros Member Limit Free lo Le. remember (hi-lo) as d. revert lo Le Heqd.
  induction d as [d IH] using lt_wf_ind. intros lo Le D.
  destruct (Nat.eq_dec lo hi) as [->|Ne].
  { rewrite (seen_quiet f _ hi hi ltac:(intros t e T; lia)). lia. }
  rewrite (seen_split f _ lo (S lo) hi ltac:(lia)).
  destruct (Nat.eq_dec (seen f (key child) lo (S lo)) 0) as [Zero|SomeSeen].
  - pose proof (IH (hi-S lo) ltac:(lia) (S lo) ltac:(lia) eq_refl).
    pose proof (transfers_mono run child lo (S lo) ltac:(lia)). lia.
  - destruct (charge_change child lo hi na nb live i Member ltac:(lia) Free SomeSeen)
      as (k & Range & Count & Quiet & Fee).
    rewrite (seen_split f _ (S lo) (S k) hi ltac:(lia)), (seen_quiet _ _ _ _ Quiet).
    pose proof (IH (hi-S k) ltac:(lia) (S k) ltac:(lia) eq_refl).
    pose proof (transfers_mono run child lo k ltac:(lia)). lia.
Qed.
End Collection.
