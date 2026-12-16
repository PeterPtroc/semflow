From Coq Require Import Bool Lia List PArith ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActorSample ProductionAllocation ProductionBalances
  ProductionChangeOrder ProductionCollectLoop ProductionCountWord ProductionDecodeSample ProductionEmitter
  ProductionExecution ProductionExecutionTimeline ProductionFairCollection ProductionLifeSamples ProductionLoggedRow
  ProductionLogSamples ProductionMainReturn ProductionMonitor ProductionObservedTimeline ProductionPublicImage
  ProductionMutexInterval ProductionRootKernel ProductionRowCount ProductionSleepSchedule ProductionTimeline ProductionTransferCount
  ProductionTransferSamples ProductionWorkerLog SysV.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Import ListNotations.
Local Open Scope nat_scope.

Section Collection.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int) (actors : list ConfigActors.ActorCell)
  (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat) (f : Samples) (st : Clight.state).
Let actor := worker_key ids actors.
Let world t := host_of (at_state run t).
Let sample := kernel_sample active_points run.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program linux call run.
Hypothesis Valid : ProductionComposition.valid_invocation call conf records.
Hypothesis Healthy : ProductionComposition.fault_free run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Public : public_interval program (shared_addr c) (config_addr c) tasks run start last.
Hypothesis Alone : root_alone call (collector_errno c) st (world last).
Hypothesis Observed : observed_timeline program call run conf records c start actors tasks ids last f.
Hypothesis Counts : counted_timeline call run start actors ids last f.
Hypothesis Normal : Observation.normal_timeline conf records (interval f start last).
Hypothesis Meter : forall j, start <= j < last -> log_meter run (S j) = log_meter run j + measured logged (f j).
Let Client := proj1 Public.
Let One := one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed.
Let Active := active_sample points _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Public.
Let Flag := worker_flag points _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Public.
Let Nonroot := member_nonroot _ _ _ _ _ _ _ _ _ _ _ _ _ Launch.

Local Lemma fork_match t p q : start <= t < last -> action_at run t = Some (KernelEvent (ProcessAction p (Forked q))) -> sample t = f t.
Proof.
  intros Time Act. destruct (fork_sample points _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Healthy Launch Client Observed t p q Time Act)
    as (_ & _ & Single). rewrite Single. unfold sample, kernel_sample. rewrite Act.
  exact (born_sample points _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Public t p q Time Act _ _).
Qed.
Local Lemma exit_match t child code : start <= t < last -> action_at run t = Some (KernelEvent (ProcessAction child (Exited code))) -> sample t = f t.
Proof.
  intros Time Act. destruct (exit_sample points _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Healthy Launch Client Observed t child code _ _ Alone Time Act)
    as (Member & -> & Single). rewrite Single. unfold sample,kernel_sample. rewrite Act.
  exact (proj2 (Active t child (Exited Int.zero) Time ltac:(intro E; discriminate E) (Nonroot child Member) Act) _ (Observation.Exit 0)).
Qed.
Local Lemma commit_match t child batch : start <= t < last ->
  action_at run t = Some (KernelEvent (ProcessAction child (SemopEnded batch Committed))) ->
  is_worker (world t) child = true -> transfer_cost batch = 1 -> sample t = f t.
Proof.
  intros Time Act Test Cost. pose proof (proj1 (Flag t child _ Time Act) Test) as Ne.
  destruct (Active t child (SemopEnded batch Committed) Time ltac:(intro E; discriminate E) Ne Act) as [Member Read].
  assert (Commit : committed_by run t child = Some batch).
  { unfold committed_by. rewrite Act. destruct (Pos.eq_dec child child); [reflexivity|contradiction]. }
  rewrite (transfer_sample points _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Healthy Launch Client Observed Counts child Member t batch Time Commit Cost).
  unfold sample,kernel_sample. rewrite Act. cbn [active_points]. unfold world,host_of in Test. rewrite Test, Cost. apply Read.
Qed.
Local Lemma row_match t e : start <= t < last -> In e (f t) -> logged e = true -> sample t = f t.
Proof.
  intros Time Here Logged. destruct (logged_sample points _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Valid Healthy Launch Public Observed Normal t e Here Logged)
    as (who & Act & Read).
  destruct (proj1 Observed t e Here) as (_ & _ & child & _ & _ & _ & cell & _ & _ & Ev).
  assert (Pos : (0 <= log_code (Observation.event e))%Z) by
    (unfold logged, Observation.csv_fields in Logged; destruct (Observation.event e); try discriminate Logged; cbn [log_code]; lia).
  pose proof (proj1 (occurrence_image _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Ev Pos)) as Filed.
  pose proof (filing_locked points _ _ _ _ _ _ _ _ _ _ _ Exec Client (proj2 Time) Filed) as Lock.
  pose proof (single_point f t e One Here) as Single. pose proof (Meter t Time) as Value.
  rewrite Single in Value |- *. unfold measured in Value. cbn [filter] in Value. rewrite Logged in Value.
  assert (Grow : (log_meter run t <? log_meter run (S t)) = true) by (apply Nat.ltb_lt; cbn [length] in Value; lia).
  unfold sample,kernel_sample. rewrite Act. cbn [active_points]. unfold log_meter,host_of in Grow. unfold host_of in Lock. rewrite Lock,Grow. exact Read.
Qed.

Local Lemma marked_match t e : start <= t < last -> In e (f t) -> sample t = f t.
Proof.
  intros Time Here. destruct (logged e) eqn:Logged; [exact (row_match t e Time Here Logged)|].
  destruct (proj1 Observed t e Here) as (_ & _ & child & InIds & _ & _ & cell & _ & _ & Ev).
  pose proof (ProductionLifeSamples.occurrence_life _ _ _ _ _ _ _ _ _ _ _ _ _ Ev) as Life.
  assert (Hand : handoff (Observation.event e) \/ sample t = f t).
  { unfold logged, Observation.csv_fields in Logged. destruct (Observation.event e); try discriminate Logged;
      try solve [left; exact I]; right; [exact (fork_match _ _ _ Time Life)|exact (exit_match _ _ _ Time Life)]. }
  destruct Hand as [Hand|Done]; [|exact Done].
  destruct (ProductionTransferSamples.occurrence_transfer _ _ _ _ _ _ _ _ _ _ _ _ _ Ev Hand) as (batch & Commit & Cost & _).
  unfold committed_by in Commit.
  destruct (action_at run t) as [[op| | |]|] eqn:Act; try discriminate Commit.
  destruct op as [|p event| |]; try discriminate Commit. destruct event; try discriminate Commit.
  destruct ret; try discriminate Commit. destruct (Pos.eq_dec p child) as [->|Ne]; [|discriminate Commit].
  injection Commit as ->. eapply commit_match; [exact Time|exact Act| |exact Cost].
  exact (proj2 (Flag t child _ Time Act) (Nonroot child InIds)).
Qed.
Local Lemma silent_match t : start <= t < last -> f t = [] -> sample t = f t.
Proof.
  intros Time Empty. destruct (action_at run t) as [[op| | |]|] eqn:Act;
    try solve [unfold sample,kernel_sample; rewrite Act,Empty; reflexivity].
  destruct op as [|p event| |]; try solve [unfold sample,kernel_sample; rewrite Act,Empty; reflexivity].
  destruct event; try solve [unfold sample,kernel_sample; rewrite Act,Empty; reflexivity].
  - pose proof (Meter t Time) as Value. rewrite Empty in Value. change (log_meter run (S t) = log_meter run t + 0) in Value.
    rewrite Nat.add_0_r in Value. unfold sample,kernel_sample. rewrite Act,Empty. cbn [active_points].
    unfold log_meter,host_of in Value. now rewrite Value,Nat.ltb_irrefl,andb_false_r.
  - exact (fork_match _ _ _ Time Act).
  - exact (exit_match _ _ _ Time Act).
  - destruct ret; try solve [unfold sample,kernel_sample; rewrite Act,Empty; reflexivity].
    destruct (is_worker (world t) p && Nat.eqb (transfer_cost batch) 1) eqn:Test.
    + apply andb_true_iff in Test as [Flagged Fee]. apply Nat.eqb_eq in Fee. exact (commit_match _ _ _ Time Act Flagged Fee).
    + unfold sample,kernel_sample. rewrite Act,Empty. cbn [active_points]. unfold world,host_of in Test. now rewrite Test.
Qed.
Lemma monitor_step t : start <= t < last -> sample t = f t.
Proof.
  intro Time. destruct (f t) as [|e es] eqn:At; rewrite <- At; [exact (silent_match t Time At)|].
  apply (marked_match t e Time). rewrite At. now left.
Qed.
End Collection.

Theorem monitor_interval program call conf records run start last f :
  ProgramLink.linked = Some program -> execution program linux call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  run_history program call conf records run start last f -> Observation.normal_timeline conf records (interval f start last) ->
  interval (kernel_sample points run) start last = interval f start last.
Proof.
  intros Linked Exec Valid Healthy History Normal.
  pose proof (log_sample points _ _ _ _ _ _ _ _ Linked Exec Valid Healthy History Normal) as Meter.
  destruct History as (c & finish & n & sid & actors & tasks & ids & order & final & mark & release & st & picked &
    na & nb & live & i & Launch & Origin & Done & Alone & Labels & Balance & Owners & (Base & Public & _) & Steps & End &
    Account & Observed & Counts & Cuts).
  apply ProductionTimeline.interval_same. intros t Time.
  assert (Live : ProductionMutexSchedule.live_mutex (host_of (at_state run start)) sid None).
  { split; [exact (proj1 (proj2 (proj2 (proj1 Origin))))|intros who E; discriminate E]. }
  destruct (interval_live_mutex points program call run start t (shared_addr c) sid None Exec ltac:(lia) Live
    ltac:(intros z ev Z; apply (proj1 Public); lia)) as (owner & ((sem & SetAt & _) & _) & _).
  transitivity (kernel_sample active_points run t).
  { unfold kernel_sample. destruct (action_at run t) as [[op| | |]|]; try reflexivity.
    unfold host_of in SetAt. destruct op; unfold points; now rewrite ?SetAt. }
  exact (monitor_step program call run conf records c start finish n sid actors tasks ids last f st Linked Exec Valid Healthy
    Launch Public Alone Observed Counts Normal Meter t Time).
Qed.
