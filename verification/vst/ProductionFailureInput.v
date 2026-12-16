From Coq Require Import Arith Lia List.
From compcert Require Import Integers.
From SemFlow Require Import ProductionExecution ProductionMainReject ProductionMainSignal ProductionRejection
  ProductionSingleProcessSafety.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The three conclusions are kept pointwise in the same execution. *)
Definition failure_result program ext call run :=
  ProductionComposition.safe_run program ext call run /\
  (forall n status, main_return call (at_state run n) status ->
    Observation.recoverable_failure_outcome (cleanup_available run) (outcome_of call (at_state run n) status)) /\
  (cleanup_available run -> exists n, returned call (at_state run n)).

Lemma failed_return program ext call run finish :
  execution program ext call run -> ProductionComposition.safe_run program ext call run ->
  main_return call (at_state run finish) Int.one ->
  (cleanup_available run -> live_resources call (at_state run finish) = []) ->
  failure_result program ext call run.
Proof.
  intros Exec Safe Exit Empty. assert (Done : returned call (at_state run finish)) by now exists Int.one.
  split; [exact Safe|]. split; [|intro; now exists finish].
  intros n status Ret. assert (Same : at_state run n = at_state run finish).
  { destruct (Nat.le_ge_cases n finish) as [Earlier|Later].
    - symmetry. eapply returned_state_persists; [exact Exec|reflexivity|now exists status|exact Earlier].
    - eapply returned_state_persists; [exact Exec|reflexivity|exact Done|exact Later]. }
  rewrite Same in Ret |- *. rewrite (returned_status_unique _ _ _ _ Ret Exit).
  unfold Observation.recoverable_failure_outcome, outcome_of. cbn.
  split; [vm_compute; discriminate|]. split; [symmetry; exact (proj1 (Safe finish))|exact Empty].
Qed.

Lemma rejected_read_safe points program call run :
  execution program (linux points) call run -> rejected_read call run ->
  failure_result program (linux points) call run.
Proof.
  intros Exec Read.
  destruct (linux_rejected_read points program call run Exec Read) as (Effects & Outcome & finish & Exit).
  eapply failed_return; [exact Exec| |exact Exit|intro; exact (proj2 (Outcome finish Int.one Exit))].
  intro n. eapply (linux_single_process_returning_run_safe points program call run finish);
    [exact Exec|now exists Int.one|].
  intro j. destruct (Effects j) as ([NoHandle NoWriter] & Input & Output & NoIPC).
  destruct (no_ipc_state_shape _ _ NoIPC) as (Only & Unmapped & _).
  exact (conj Only (conj Unmapped (conj NoWriter Input))).
Qed.

Theorem failures_after_input points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    signal_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intros Next program call run Link Exec Allowed Failed.
  destruct (fair_read_outcome points program call run Exec (proj1 Allowed)) as [Read|(conf & records & Valid & Entry)].
  - exact (rejected_read_safe _ _ _ _ Exec Read).
  - exact (Next program call conf records run Link Exec Allowed Failed Valid
      (startup_installs_sigchld _ _ _ _ _ _ Exec Allowed Entry)).
Qed.
