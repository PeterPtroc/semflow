From SemFlow Require Import ProductionExecution ProductionFirstFork ProductionFirstAbort ProductionAbortReturn
  ProductionFailureInput ProductionFailureChildren.
From SemFlow Require ProductionComposition ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

Theorem failures_after_first_fork points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    first_spawn program call conf records run -> failure_result program (linux points) call run) ->
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    empty_return call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intros Concurrent Empty. apply failures_after_children_entry.
  intros program call conf records run Link Exec Allowed Fault Valid Entry.
  destruct (first_fork_split _ _ _ _ _ _ Link Exec Allowed Valid Entry) as [Spawn | (err & Denied)].
  - exact (Concurrent _ _ _ _ _ Link Exec Allowed Fault Valid Spawn).
  - pose proof (first_denied_aborts _ _ _ _ _ _ _ Link Exec (proj1 Allowed) Denied) as Abort.
    exact (Empty _ _ _ _ _ Link Exec Allowed (empty_abort_returns _ _ _ _ _ _ Link Exec (proj1 Allowed) Abort)).
Qed.
