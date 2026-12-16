From Coq Require Import Lia List ZArith.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProductionAttachedPool ProductionClientInduction ProductionCountGuard
  ProductionCountWord ProductionCritical ProductionDenseRows ProductionEmitter ProductionExecution ProductionExecutionTimeline
  ProductionMainReturn ProductionMutexInterval ProductionObservedTimeline ProductionPublicScan ProductionRowCount
  ProductionRowReceipt ProductionSections ProductionStoredRow ProductionTimeline ProductionTimedFrame.
From SemFlow Require Input Observation ProductionComposition ProductionDiagnostics ProgramLink SharedInit TraceRecordProof.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Lemma pool_meter run t conf tasks b sid na nb live i :
  free_pool conf tasks (at_state run t) b sid na nb live i -> (0 <= i <= TraceRecordProof.trace_cap)%Z ->
  log_meter run t = Z.to_nat i.
Proof.
  intros ((_ & (bytes & Map & Size) & _) & _ & data & raw & m & v & View & Sync & _ & Load & _) Range.
  rewrite Map in View. injection View as <-. unfold log_meter. rewrite Map.
  change (Z.of_nat (length bytes) = 18328%Z) in Size.
  eapply count_imported; [exact Sync|lia|exact Load|].
  unfold TraceRecordProof.trace_cap in Range. change (0 <= i <= 4294967295)%Z. lia.
Qed.

Lemma receipt_increment run b j last i : receipt run b j last i ->
  attached_backing (at_state run j) b SharedInit.shared_size ->
  attached_backing (at_state run (S j)) b SharedInit.shared_size ->
  log_meter run j = Z.to_nat i /\ log_meter run (S j) = S (Z.to_nat i).
Proof.
  intros (Range & (pid & jm & _ & _ & _ & (src & m & Map & _ & Sync & Load) & dst & View & _ & Direct & Reads) & _)
    (_ & (bytes & Before & Size) & _) (_ & (data & After & Len) & _).
  rewrite Before in Map. injection Map as <-. rewrite After in View. injection View as <-.
  change (Z.of_nat (length bytes) = 18328%Z) in Size. change (Z.of_nat (length data) = 18328%Z) in Len.
  unfold log_meter. rewrite Before, After. unfold TraceRecordProof.trace_cap in Range.
  assert (Bounds : (0 <= i < Int.max_unsigned)%Z) by (change (0 <= i < 4294967295)%Z; lia).
  split; [exact (count_imported _ _ _ _ _ Sync ltac:(lia) Load ltac:(lia))|].
  rewrite (count_imported _ _ _ _ (i+1) Direct ltac:(lia) (proj1 (Reads _ _ Direct)) ltac:(lia)). lia.
Qed.

(* The two endpoint counts leave no room for an unreported release. *)
Theorem log_sample points program call conf records run start last f :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  run_history program call conf records run start last f -> Observation.normal_timeline conf records (interval f start last) ->
  forall j, start <= j < last -> log_meter run (S j) = log_meter run j + measured logged (f j).
Proof.
  intros Linked Exec Valid Healthy (c & finish & n & sid & actors & tasks & ids & order & final & mark & release & st & picked &
    na & nb & live & i & Launch & Origin & Done & Alone & Labels & Balance & Owners & (Base & Public & _) & Steps & End &
    Account & Observed & Counts & Cuts) Normal.
  pose proof (initial_free_pool _ _ _ _ _ _ Base) as Initial.
  pose proof (proj1 Public) as Client.
  pose proof (collected_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Launch Observed
    Initial Client Steps Account Normal) as [Total _].
  pose proof (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as (_ & Lo & Hi).
  specialize (Hi ltac:(unfold TraceRecordProof.trace_cap; lia)).
  apply saturated_samples.
  2: { rewrite (pool_meter _ _ _ _ _ _ _ _ _ _ Initial ltac:(unfold TraceRecordProof.trace_cap; lia)),
         (pool_meter _ _ _ _ _ _ _ _ _ _ End ltac:(lia)), Total, Nat2Z.id. reflexivity. }
  intros j Range. pose proof (returning _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done) as Window.
  pose proof (window_monotone _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Origin last j Window Range Public) as Mono.
  pose proof (one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed j) as One.
  destruct (f j) as [|e [|x tail]] eqn:Sample; [unfold measured; cbn; lia| |cbn in One; lia].
  unfold measured. cbn [filter]. destruct (logged e) eqn:Log; [|cbn; lia].
  destruct (stored_exists _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Observed Initial Client Steps j e
    ltac:(rewrite Sample; now left) Log) as (r & Receipt).
  assert (Back : forall t, start <= t <= last -> attached_backing (at_state run t) (ProductionCollectLoop.shared_addr c) SharedInit.shared_size).
  { intros t T. eapply attached_interval_backing; [exact Exec| |exact (proj1 Initial)|]; [lia|].
    intros k event B A. destruct (Client k event ltac:(lia) A) as (op & -> & _). now exists op. }
  destruct (receipt_increment _ _ _ _ _ Receipt (Back j ltac:(lia)) (Back (S j) ltac:(lia))) as [Before After].
  cbn [length]. lia.
Qed.
