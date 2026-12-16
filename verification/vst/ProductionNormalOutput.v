From Coq Require Import Bool Lia List ZArith.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionExecutionTimeline
  ProductionFairCollection ProductionMainDestroy ProductionMainReturn ProductionMainTrace ProductionMonitor
  ProductionMonitorInterval ProductionQuiet ProductionTimeline.
From SemFlow Require Observation ProductionComposition ProductionResults ProgramLink.
Import ListNotations.
Local Open Scope nat_scope.

Theorem complete_timeline program call conf records run start last f u t :
  ProgramLink.linked = Some program -> execution program linux call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  start <= last -> u < t ->
  action_at run u = Some (KernelEvent (ProcessAction (root_pid call) SemaphoreRemoved)) ->
  cleanup_span points call run last u (at_state run t) ->
  run_history program call conf records run start last f ->
  Observation.normal_timeline conf records (interval f start last) ->
  timeline (at_state run t) = interval f start last.
Proof.
  intros Linked Exec Valid Healthy Time End Remove Clean History Normal.
  pose proof (monitor_interval _ _ _ _ _ _ _ _ Linked Exec Valid Healthy History Normal) as Mid.
  destruct History as (c & finish & n & sid & actors & tasks & ids & order & final & mark & release & st & picked &
    na & nb & live & i & Launch & _ & _ & _ & _ & _ & _ & _ & _ & Free & _).
  destruct (main_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as
    (le & regs & fd & _ & _ & _ & _ & _ & _ & _ & _ & _ & Startup & _).
  pose proof (startup_silent _ _ _ _ Exec Startup) as Before.
  assert (Idle : locked (host_of (at_state run last)) = false).
  { destruct Free as (_ & [(v & _ & _ & _ & Undo) _] & _). apply not_true_is_false. intro Lock.
    apply locked_spec in Lock as [pid Held]. unfold ProductionMutexSchedule.holds in Held.
    rewrite Undo in Held. discriminate Held. }
  rewrite (cleanup_silent _ _ _ _ _ _ Exec End Remove Clean Idle), (execution_timeline _ _ _ _ _ Exec),
    (interval_split _ 0 start last ltac:(lia)), <- (execution_timeline _ _ _ _ _ Exec), Before. exact Mid.
Qed.

Theorem normal_output program call conf records run :
  ProgramLink.linked = Some program -> execution program linux call run ->
  allowed_schedule program linux call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists t, main_return call (at_state run t) Int.zero /\ output_refines call conf records (at_state run t) /\
    live_resources call (at_state run t) = [].
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_main_success points _ _ _ _ _ Linked Exec Allowed Valid Healthy) as
    (start & last & f & u & j & h & t & Clean & Time & Early & Later & Remove & _ & _ & Return & Empty & In &
      (History & Shape) & Normal & Disk).
  pose proof (complete_timeline program call conf records run start last f u t Linked Exec Valid Healthy
    Time ltac:(lia) Remove Clean History Normal) as Timeline.
  exists t. split; [exact Return|]. split; [|exact Empty].
  apply ProductionResults.history_output; [exact Valid|now rewrite Timeline|exact In|now rewrite Timeline].
Qed.
