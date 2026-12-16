From Coq Require Import Arith Bool Lia List ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProductionExecution ProductionSingleProcessSafety ProductionStartupLedger
  ProductionMainChildren ProductionFailureInput ProductionFailureMap ProductionFailureInitialize ProductionInitializeClosed
  ProductionCleanupDestroy ProductionCleanupStack ProductionRejection.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics ProductionRuntimeInvariant ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Lemma childless_prefix points program call run finish :
  execution program (linux points) call run -> no_children (acquired_resources (at_state run finish)) ->
  forall n, n <= finish -> only_root_process call (at_state run n).
Proof.
  intros Exec Empty n Le pid p Found. destruct (Pos.eq_dec pid (root_pid call)) as [Same|Other]; [exact Same|].
  exfalso. apply (Empty (Pos.to_nat pid)).
  destruct (linux_run_acquisition_suffix _ _ _ _ _ _ Exec Le) as (added & Ledger). rewrite Ledger. apply in_or_app. left.
  eapply ProductionRuntimeInvariant.linux_reachable_registers_live_ipc; [exact (execution_reaches_states _ _ _ _ Exec n)| |now left].
  unfold live_resources. apply in_or_app. left. unfold child_resources. apply in_map_iff. exists (pid,p).
  split; [reflexivity|]. apply filter_In. split; [now apply PTree.elements_correct|].
  cbn. apply negb_true_iff. now apply Pos.eqb_neq.
Qed.

Theorem childless_destroy_safe points program call conf records run n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> destroy_entry call conf records run n ->
  no_children (acquired_resources (at_state run n)) -> aliased_paths call = false ->
  failure_result program (linux points) call run.
Proof.
  intros Link Exec Fair Entry Empty Distinct.
  destruct (fair_failure_destroy _ _ _ _ _ _ _ Link Exec Fair Entry) as (j & _ & Stack & Acq).
  destruct (fair_failure_stack _ _ _ _ _ Link Exec Fair Stack) as (finish & _ & Acq' & Exit & Clean).
  eapply failed_return; [exact Exec| |exact Exit|exact Clean].
  eapply sole_return_safe with (finish := finish); [exact Exec|exact Distinct| |now exists Int.one].
  eapply childless_prefix; [exact Exec|]. rewrite Acq', Acq. exact Empty.
Qed.

Theorem initialization_failure_safe points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> initialization_cleanup call conf records run ->
  failure_result program (linux points) call run.
Proof.
  intros Link Exec Fair Cleanup.
  destruct (initialization_closed _ _ _ _ _ _ Link Exec Fair Cleanup) as (n & Entry & Empty & Distinct).
  exact (childless_destroy_safe _ _ _ _ _ _ _ Link Exec Fair Entry Empty Distinct).
Qed.

Theorem failures_after_children_entry points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    children_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intro Children. apply failures_after_initialization; [|exact Children].
  intros p call conf records run Link Exec Allowed _ Cleanup.
  exact (initialization_failure_safe _ _ _ _ _ _ Link Exec (proj1 Allowed) Cleanup).
Qed.
