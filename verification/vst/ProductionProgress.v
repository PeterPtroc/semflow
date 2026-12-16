From Coq Require Import Arith Classical_Prop Lia ZArith.
From SemFlow Require Import ProductionExecution ProcessSleep.
From SemFlow Require Liveness Fair Progress Protocol.

Theorem running_state_can_tick program ext s :
  exists after, production_step program ext s (KernelEvent Tick) after.
Proof.
  destruct (runtime s) as [process_state now requests] eqn:Runtime.
  destruct (kernel_projection_complete program ext s Tick (timed_host process_state (now + 1)%Z requests))
    as [after [Ticked _]].
  - cbn [runtime_for timed_actor uses_shared_view]. rewrite Runtime. apply TickTime. lia.
  - now exists after.
Qed.

Theorem execution_has_action_until_return program ext call run n :
  execution program ext call run -> ~ returned call (at_state run n) ->
  exists event, action_at run n = Some event.
Proof.
  intros [_ Steps] Active. specialize (Steps n).
  destruct (action_at run n) as [event |] eqn:Action; [now exists event |].
  destruct Steps as [_ [Returned | Stuck]]; [now apply Active in Returned |].
  destruct (running_state_can_tick program ext (at_state run n)) as [after Tick].
  exfalso. exact (Stuck _ _ Tick).
Qed.

Theorem execution_clock_monotone program ext call run n m :
  execution program ext call run -> (n <= m)%nat ->
  (monotonic_now (runtime (at_state run n)) <= monotonic_now (runtime (at_state run m)))%Z.
Proof.
  intros [_ Steps] Later. induction Later as [|m Later IH]; [reflexivity |].
  specialize (Steps m). destruct (action_at run m) as [event |].
  - destruct Steps as [_ Step]. eapply Z.le_trans; [exact IH | eapply step_clock_monotone; exact Step].
  - now destruct Steps as [-> _].
Qed.

Theorem return_or_after_interruptions_and_deadline program ext call run n deadline :
  execution program ext call run -> allowed_schedule program ext call run ->
  exists m, (n <= m)%nat /\
    (returned call (at_state run m) \/
     (forall j, (m <= j)%nat ->
       (deadline <= monotonic_now (runtime (at_state run j)))%Z /\
       forall event, action_at run j = Some event -> ~ interruption_event event)).
Proof.
  intros Exec [_ [Clock [h NoInterruptions]]].
  destruct (Clock (Nat.max n h) deadline) as [[m [Later Returned]] | [m [Later Time]]].
  - exists m. split; [lia | now left].
  - exists m. split; [lia |]. right. intros j After. split.
    + eapply Z.le_trans; [exact Time | eapply execution_clock_monotone; eassumption].
    + intros event Taken. apply (NoInterruptions j event); [lia | exact Taken].
Qed.

(* Await one action of a continuously enabled process. The same phase
   predicate supplies enabledness and survives every other process's step. *)
Theorem fair_phase_selects_or_returns program ext call run n pid (phase : ProductionState -> Prop) :
  execution program ext call run -> fairly_scheduled program ext call run -> phase (at_state run n) ->
  (forall s, phase s -> pid_enabled program ext pid s) ->
  (forall s event s', phase s -> production_step program ext s event s' ->
    event_process event <> Some pid -> phase s') ->
  (exists j, (n <= j)%nat /\ phase (at_state run j) /\ returned call (at_state run j)) \/
  exists j event, (n <= j)%nat /\ phase (at_state run j) /\ action_at run j = Some event /\
    event_process event = Some pid /\ production_step program ext (at_state run j) event (at_state run (S j)).
Proof.
  intros [_ Steps] Fair Initial Running Stutter. apply NNPP. intro NoAction.
  assert (Always : forall j, (n <= j)%nat -> phase (at_state run j)).
  { intros j Later. induction Later as [|j Later Current]; [exact Initial|].
    specialize (Steps j).
    destruct (action_at run j) as [event|] eqn:Action.
    - destruct Steps as [_ Step]. destruct (classic (event_process event = Some pid)) as [Selected|Other].
      + exfalso. apply NoAction. right. exists j, event. exact (conj Later (conj Current (conj Action (conj Selected Step)))).
      + exact (Stutter _ _ _ Current Step Other).
    - now rewrite (proj1 Steps). }
  destruct (Fair pid n) as [(j & Later & Done) | (j & event & Later & Action & Selected)].
  - intros j Later _. exact (Running _ (Always j Later)).
  - apply NoAction. left. exists j. exact (conj Later (conj (Always j Later) Done)).
  - pose proof (Steps j) as Step. rewrite Action in Step.
    apply NoAction. right. exists j, event. exact (conj Later (conj (Always j Later) (conj Action (conj Selected (proj2 Step))))).
Qed.

Theorem fair_phase_selects_process program ext call run n pid (phase : ProductionState -> Prop) :
  execution program ext call run -> fairly_scheduled program ext call run -> phase (at_state run n) ->
  (forall s, phase s -> ~ returned call s /\ pid_enabled program ext pid s) ->
  (forall s event s', phase s -> production_step program ext s event s' ->
    event_process event <> Some pid -> phase s') ->
  exists j event, (n <= j)%nat /\ phase (at_state run j) /\ action_at run j = Some event /\
    event_process event = Some pid /\ production_step program ext (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec Fair Start Active Peers.
  destruct (fair_phase_selects_or_returns _ _ _ _ _ _ phase Exec Fair Start (fun s H => proj2 (Active s H)) Peers)
    as [(j & _ & Here & Done)|Selected]; [exfalso; exact (proj1 (Active _ Here) Done)|exact Selected].
Qed.

(* The application supplies a finite local budget for one continuously
   enabled process across other processes' steps. The budget counts only
   steps that can occur while the target remains unmet. *)
Definition scheduled_budget program ext call run n target pid (budget : nat -> nat) :=
  (forall j, (n <= j)%nat -> returned call (at_state run j) -> target j) /\
  (forall j, (n <= j)%nat -> ~ target j -> pid_enabled program ext pid (at_state run j)) /\
  (forall j, (n <= j)%nat -> ~ target j -> (budget (S j) <= budget j)%nat) /\
  (forall j event, (n <= j)%nat -> ~ target j ->
    action_at run j = Some event -> event_process event = Some pid -> (budget (S j) < budget j)%nat).

Theorem eventually_from_scheduled_budget program ext call run n target pid budget :
  fairly_scheduled program ext call run -> scheduled_budget program ext call run n target pid budget ->
  exists m, (n <= m)%nat /\ target m.
Proof.
  intros Schedule [Return [Enabled [NoIncrease Decrease]]].
  apply NNPP. intro NoTarget.
  assert (Miss : forall j, (n <= j)%nat -> ~ target j) by (intros j Later Goal; apply NoTarget; now exists j).
  assert (Monotone : forall j k, (n <= j <= k)%nat -> (budget k <= budget j)%nat).
  { intros j k [Start Later]. induction Later as [|k Later IH]; [reflexivity |].
    apply Nat.le_trans with (m := budget k); [apply NoIncrease; [lia | apply Miss; lia] | exact IH]. }
  assert (Impossible : forall fuel j, (n <= j)%nat -> budget j = fuel -> False).
  { induction fuel as [fuel IH] using lt_wf_ind. intros j Start Rank.
    destruct (Schedule pid j) as [[k [Later End]] | [k [event [Later [Action Selected]]]]].
    - intros k Later NotReturned. apply Enabled; [lia | apply Miss; lia].
    - exact (Miss k ltac:(lia) (Return k ltac:(lia) End)).
    - specialize (Decrease k event ltac:(lia) (Miss k ltac:(lia)) Action Selected).
      specialize (Monotone j k ltac:(lia)). exact (IH (budget (S k)) ltac:(lia) (S k) ltac:(lia) eq_refl). }
  exact (Impossible (budget n) n (Nat.le_refl n) eq_refl).
Qed.

Definition protocol_progress_by_budget {Job} program ext call run (project : ProductionState -> @Protocol.State Job) :=
  forall n, Progress.enabled (project (at_state run n)) ->
    exists pid budget, scheduled_budget program ext call run n
      (fun m => exists j, (n <= j <= m)%nat /\
        Liveness.successor (project (at_state run (S j))) (project (at_state run j))) pid budget.

Theorem scheduled_budgets_give_abstract_weak_progress {Job} program ext call run project :
  fairly_scheduled program ext call run -> protocol_progress_by_budget (Job := Job) program ext call run project ->
  Fair.weak_progress (fun n => project (at_state run n)).
Proof.
  intros Schedule Progress n Enabled. destruct (Progress n Enabled) as [pid [budget Local]].
  destruct (eventually_from_scheduled_budget _ _ _ _ _ _ _ _ Schedule Local) as [m [_ [j [[Start _] Move]]]].
  now exists j.
Qed.
