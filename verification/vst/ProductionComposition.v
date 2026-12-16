From Coq Require Import List Arith ZArith Sorting.Permutation.
From compcert Require Import Clight Integers.
From SemFlow Require Import ProductionExecution.
From SemFlow Require Fair Input Liveness Observation ProgramLink Progress Protocol Safety Workload.
Import ListNotations.

Definition valid_invocation call conf records := Input.valid_input (input_image call) conf records.
Definition invalid_invocation call := forall conf records, ~ valid_invocation call conf records.
Definition safe_run program ext call run := forall n, state_safe program ext call (at_state run n).
Definition fault_free run := ~ failure_seen run.

Definition no_ipc_acquisition call s :=
  forall r, In r (acquired_resources s ++ live_resources call s) -> ~ Observation.is_child_or_ipc r.

(* Specifications for the linked executable. The integration argument is
   explicit until the full Linux/libc transition system has been assembled. *)
Definition semflow_total_correctness ext : Prop :=
  forall program call conf records run,
    ProgramLink.linked = Some program -> valid_invocation call conf records ->
    execution program ext call run -> allowed_schedule program ext call run -> fault_free run ->
    safe_run program ext call run /\
    exists n, main_return call (at_state run n) Int.zero /\
      output_refines call conf records (at_state run n) /\ live_resources call (at_state run n) = [].

Definition invalid_input_safety_with_startup initial ext : Prop :=
  forall program call run,
    ProgramLink.linked = Some program -> invalid_invocation call ->
    execution_with initial program ext call run -> allowed_schedule program ext call run ->
    safe_run program ext call run /\
    (forall n, disk_output (at_state run n) = output_image call /\ no_ipc_acquisition call (at_state run n)) /\
    exists n status, main_return call (at_state run n) status /\
      Observation.invalid_input_outcome (outcome_of call (at_state run n) status).

Definition semflow_invalid_input_safety := invalid_input_safety_with_startup production_initial.

Definition recoverable_failure_safety_with_startup initial ext : Prop :=
  forall program call run,
    ProgramLink.linked = Some program -> execution_with initial program ext call run ->
    allowed_schedule program ext call run -> failure_seen run ->
    safe_run program ext call run /\
    (forall n status, main_return call (at_state run n) status ->
      Observation.recoverable_failure_outcome (cleanup_available run) (outcome_of call (at_state run n) status)) /\
    (cleanup_available run -> exists n, returned call (at_state run n)).

Definition semflow_recoverable_failure_safety := recoverable_failure_safety_with_startup production_initial.

Record InvariantObligations program ext call (I : ProductionState -> Prop) : Prop := {
  invariant_initial : forall s, production_initial program call s -> I s;
  invariant_step : forall s event s', I s -> ~ returned call s -> production_step program ext s event s' -> I s';
  invariant_safety : forall s, I s -> state_safe program ext call s
}.

Theorem reachable_invariant program ext call I :
  InvariantObligations program ext call I -> forall s, reachable program ext call s -> I s.
Proof.
  intros [Initial Preserve Safe] s Reach. induction Reach as [s Init | s event s' Reach IH Active Step].
  - now apply Initial.
  - exact (Preserve s event s' IH Active Step).
Qed.

Theorem run_invariant program ext call I run :
  InvariantObligations program ext call I -> execution program ext call run -> forall n, I (at_state run n).
Proof. intros Inv Exec n. eapply reachable_invariant; [exact Inv | now apply execution_reaches_states]. Qed.

Definition execution_obligations ext := forall program call,
  ProgramLink.linked = Some program -> exists I, InvariantObligations program ext call I.

Theorem execution_obligations_imply_safety ext :
  execution_obligations ext -> forall program call run,
  ProgramLink.linked = Some program -> execution program ext call run -> safe_run program ext call run.
Proof.
  intros Invariant program call run Linked Exec n.
  destruct (Invariant program call Linked) as [I Inv]. eapply invariant_safety; [exact Inv |].
  eapply run_invariant; eassumption.
Qed.

Definition AbstractState := @Protocol.State Input.Task.
Definition completion_history (s : AbstractState) := Protocol.done (Protocol.lane_a s) ++ Protocol.done (Protocol.lane_b s).

Definition timed_history_shape conf records timeline :=
  Observation.ordered_times timeline /\ Observation.replay conf timeline (Observation.queues [] []) /\
  (forall e, In e timeline -> Input.actor_exists conf (Observation.who e)) /\
  exists pid_for : Input.ActorKey -> Z,
    (forall a, Input.actor_exists conf a -> (0 < pid_for a)%Z /\
      Observation.actor_history records a (pid_for a) timeline) /\
    (forall a b, Input.actor_exists conf a -> Input.actor_exists conf b -> pid_for a = pid_for b -> a = b).

Theorem finished_lane_cannot_move (lane : @Protocol.Lane Input.Task) action next :
  Safety.finished_lane lane -> ~ Protocol.LocalStep lane action next.
Proof.
  intros F H. destruct H; destruct F as [Closed [Producers Consumers]];
    cbn [Protocol.closure Protocol.ps Protocol.cs] in *; try discriminate;
    match goal with
    | F : Forall _ (_ ++ _ :: _) |- _ =>
      apply Forall_app in F as [_ F]; inversion F; subst; contradiction
    end.
Qed.

Theorem terminal_projection_stable (run : nat -> AbstractState) n m :
  (forall j, run (S j) = run j \/ Liveness.successor (run (S j)) (run j)) ->
  Safety.terminal (run n) -> n <= m -> run m = run n.
Proof.
  intros Steps [A B] LE. induction LE as [|m LE IH]; [reflexivity |].
  destruct (Steps m) as [-> | [kind [action H]]]; [exact IH |].
  rewrite IH in H. inversion H as [s t a lane Local Lock Permits]; subst.
  destruct kind; cbn [Protocol.select] in Local; exfalso.
  - exact (finished_lane_cannot_move _ _ _ A Local).
  - exact (finished_lane_cannot_move _ _ _ B Local).
Qed.

Section NormalObligations.
Context (program : Clight.program) (ext : RuntimeIntegration) (call : Invocation).
Context (conf : Input.Configuration) (records : list Input.InputRecord).
Context (project : ProductionState -> AbstractState).

Record NormalObligations : Prop := {
  normal_initial : forall s, production_initial program call s -> project s = Input.input_initial conf records;
  normal_step : forall s event s', reachable program ext call s -> ~ returned call s ->
    production_step program ext s event s' -> ~ fault_event event ->
    project s' = project s \/ Liveness.successor (project s') (project s);
  normal_progress : forall run, execution program ext call run -> allowed_schedule program ext call run ->
    fault_free run -> Fair.weak_progress (fun n => project (at_state run n));
  normal_drain : forall run n, execution program ext call run -> allowed_schedule program ext call run ->
    fault_free run -> Safety.terminal (project (at_state run n)) ->
    exists m, n <= m /\ returned call (at_state run m);
  normal_final_state : forall run n status, execution program ext call run -> fault_free run ->
    main_return call (at_state run n) status -> Safety.terminal (project (at_state run n)) ->
    status = Int.zero /\ live_resources call (at_state run n) = [];
  normal_history : forall run n status, execution program ext call run -> fault_free run ->
    main_return call (at_state run n) status -> Safety.terminal (project (at_state run n)) ->
    timed_history_shape conf records (timeline (at_state run n)) /\
    Permutation (Observation.results (timeline (at_state run n))) (completion_history (project (at_state run n)));
  normal_csv : forall run n status, execution program ext call run -> fault_free run ->
    main_return call (at_state run n) status -> Safety.terminal (project (at_state run n)) ->
    disk_output (at_state run n) = Some (csv_bytes (Observation.csv_rows 1 (timeline (at_state run n))))
}.

Theorem projected_execution run :
  NormalObligations -> execution program ext call run -> fault_free run ->
  Fair.execution (Input.input_initial conf records) (fun n => project (at_state run n)).
Proof.
  intros Obs Exec Healthy. destruct Exec as [Init Steps]. split.
  - now apply (normal_initial Obs).
  - intro n. specialize (Steps n) as Step.
    destruct (action_at run n) as [event |] eqn:Action.
    + destruct Step as [Active Step]. apply (normal_step Obs _ event _); try assumption.
      * eapply execution_reaches_states. now split.
      * intro Fault. apply Healthy. now exists n, event.
    + destruct Step as [-> _]. now left.
Qed.

End NormalObligations.

Definition normal_obligations ext := forall program call conf records,
  ProgramLink.linked = Some program -> valid_invocation call conf records ->
  exists project, NormalObligations program ext call conf records project.

Theorem semflow_total_correctness_from_obligations ext :
  execution_obligations ext -> normal_obligations ext -> semflow_total_correctness ext.
Proof.
  intros Invariant Normal program call conf records run Linked Valid Exec Schedule Healthy.
  pose proof (execution_obligations_imply_safety _ Invariant _ _ _ Linked Exec) as Safe.
  split; [exact Safe |].
  destruct (Normal program call conf records Linked Valid) as [project Ops].
  pose proof (projected_execution _ _ _ _ _ _ _ Ops Exec Healthy) as Projected.
  destruct (Workload.valid_input_abstract_completes _ _ _ _ Valid Projected
      (normal_progress _ _ _ _ _ _ Ops _ Exec Schedule Healthy)) as [n [Terminal Complete]].
  destruct (normal_drain _ _ _ _ _ _ Ops _ _ Exec Schedule Healthy Terminal) as [m [LE [status Ret]]].
  pose proof (terminal_projection_stable _ _ _ (proj2 Projected) Terminal LE) as Stable.
  cbn in Stable. rewrite <- Stable in Terminal, Complete.
  destruct (normal_final_state _ _ _ _ _ _ Ops _ _ _ Exec Healthy Ret Terminal) as [-> Released].
  destruct (normal_history _ _ _ _ _ _ Ops _ _ _ Exec Healthy Ret Terminal) as [[Times [Replay [Actors IDs]]] Results].
  exists m. split; [exact Ret |]. split; [|exact Released].
  split; [exact (proj1 (Safe m)) |].
  exists (Observation.csv_rows 1 (timeline (at_state run m))). split.
  - exact (normal_csv _ _ _ _ _ _ Ops _ _ _ Exec Healthy Ret Terminal).
  - unfold Observation.correct_csv, Observation.normal_timeline.
    split; [|split; reflexivity].
    split; [exact Times |]. split; [exact Replay |]. split; [|now split].
    eapply Permutation_trans; [exact Results | now apply Permutation_sym].
Qed.

Record InvalidObligations program ext call : Prop := {
  invalid_effects : forall s, reachable program ext call s ->
    disk_output s = output_image call /\ no_ipc_acquisition call s;
  invalid_terminates : forall run, execution program ext call run -> allowed_schedule program ext call run ->
    exists n, returned call (at_state run n);
  invalid_return_status : forall s status, reachable program ext call s -> main_return call s status ->
    Int.signed status <> 0%Z;
  invalid_final_resources : forall s, reachable program ext call s -> returned call s -> live_resources call s = []
}.

Definition invalid_obligations ext := forall program call,
  ProgramLink.linked = Some program -> invalid_invocation call -> InvalidObligations program ext call.

Theorem semflow_invalid_input_safety_from_obligations ext :
  execution_obligations ext -> invalid_obligations ext -> semflow_invalid_input_safety ext.
Proof.
  intros Invariant Invalid program call run Linked NotValid Exec Schedule.
  pose proof (execution_obligations_imply_safety _ Invariant _ _ _ Linked Exec) as Safe.
  destruct (Invalid program call Linked NotValid) as [Effects Terminates Status Released].
  split; [exact Safe |].
  assert (Reach : forall n, reachable program ext call (at_state run n))
    by (now apply execution_reaches_states).
  split; [intro n; apply Effects, Reach |].
  destruct (Terminates _ Exec Schedule) as [n [status Ret]]. exists n, status. split; [exact Ret |].
  destruct (Effects _ (Reach n)) as [Output NoIPC].
  unfold Observation.invalid_input_outcome, outcome_of; cbn.
  split; [exact (Status _ _ (Reach n) Ret) |]. split; [symmetry; exact (proj1 (Safe n)) |].
  split; [symmetry; exact Output |]. split.
  - intros r Acquired. apply NoIPC. apply in_or_app. now left.
  - apply (Released (at_state run n)); [apply Reach | now exists status].
Qed.

Record FailureObligations program ext call : Prop := {
  failure_exit_code : forall run n status, execution program ext call run -> failure_seen run ->
    main_return call (at_state run n) status -> Int.signed status <> 0%Z;
  failure_final_resources : forall run n, execution program ext call run -> failure_seen run ->
    cleanup_available run -> returned call (at_state run n) -> live_resources call (at_state run n) = [];
  failure_drains : forall run, execution program ext call run -> allowed_schedule program ext call run ->
    failure_seen run -> cleanup_available run -> exists n, returned call (at_state run n)
}.

Definition failure_obligations ext := forall program call,
  ProgramLink.linked = Some program -> FailureObligations program ext call.

Theorem semflow_recoverable_failure_safety_from_obligations ext :
  execution_obligations ext -> failure_obligations ext -> semflow_recoverable_failure_safety ext.
Proof.
  intros Invariant Failure program call run Linked Exec Schedule Failed.
  pose proof (execution_obligations_imply_safety _ Invariant _ _ _ Linked Exec) as Safe.
  destruct (Failure program call Linked) as [Status Released Drains]. split; [exact Safe |].
  split; [|intro Cleanup; now apply Drains].
  intros n status Ret. unfold Observation.recoverable_failure_outcome, outcome_of; cbn.
  split; [eapply Status; eassumption |]. split; [symmetry; exact (proj1 (Safe n)) |].
  intro Cleanup. apply Released; try assumption. now exists status.
Qed.
