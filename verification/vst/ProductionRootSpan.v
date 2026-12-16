From SemFlow Require Export ProductionCFrame.
From Coq Require Import Arith Lia.
From compcert Require Import Clight.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionActionSpan ProductionControl
  ProductionExecution ProductionOrdinary ProductionProgress.
From SemFlow Require ClightLocal ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

(* Fairness supplies a finite horizon. Prefix selection then exposes the
   first action, including every intervening peer step and idle tick. *)
Theorem first_fair_selection program ext call run n pid (P : ProductionState -> Prop) :
  execution program ext call run -> fairly_scheduled program ext call run -> P (at_state run n) ->
  (forall s, P s -> ~ returned call s /\ pid_enabled program ext pid s) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  exists j event, n <= j /\ not_selected run pid n j /\ P (at_state run j) /\ action_at run j = Some event /\
    event_process event = Some pid /\ production_step program ext (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec Fair Start Ready Peer.
  destruct (fair_phase_selects_process _ _ _ _ _ _ P Exec Fair Start Ready Peer) as (k & ev & Le & _ & Act & Sel & _).
  destruct (prefix_selection _ _ _ _ n (S k) pid P Exec ltac:(lia) Start Peer)
    as [(Wait & _)|(j & e & Time & Result)].
  - exfalso. exact (Wait k ev ltac:(lia) Act Sel).
  - exists j,e. split; [lia|exact Result].
Qed.

(* A local path gives the entire root projection, including the absence
   of forks and waits, while leaving every peer event unconstrained. *)
Definition local_actions run pid n u := forall j event, n <= j < u ->
  action_at run j = Some event -> event_process event = Some pid ->
  event = KernelEvent (ProcessAction pid CStep) /\ c_ticket (at_state run j) pid.

Lemma deadline_local_join run pid n t u : local_actions run pid n t -> local_actions run pid t u -> local_actions run pid n u.
Proof.
  intros Before After j e Range. destruct (Nat.lt_ge_cases j t); [apply Before|apply After]; lia.
Qed.

Lemma deadline_local_quiet run pid n t : local_actions run pid n t -> no_commit run pid n t.
Proof. intros Local j batch Range Act. pose proof (proj1 (Local j _ Range Act eq_refl)) as Bad. discriminate Bad. Qed.

Lemma linux_root_immune points program call run : execution program (linux points) call run ->
  forall j, action_at run j <> Some (SigkillDelivered (root_pid call)).
Proof.
  intros Exec j Killed.
  pose proof (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _
    (execution_reaches_states _ _ _ _ Exec j))) as Launch.
  pose proof (proj2 Exec j) as Move. rewrite Killed in Move.
  destruct Move as [_ Step]. inversion Step; subst. congruence.
Qed.

Theorem deadline_ordinary_contract program ext call run n P Q F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  (forall j, action_at run j <> Some (SigkillDelivered pid)) ->
   local_frame program ext pid F -> F (at_state run n) -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  source_frame program pid P -> local_step_contract program ext pid P Q ->
  exists j, n <= j /\ local_actions run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run (S j)) /\ Q (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy Stable Frame Start Peers Cert Contract.
  set (phase := fun s => F s /\ P s).
  assert (Ready : forall s, phase s -> ~ returned call s /\ pid_enabled program ext pid s).
  { intros s [_ Here]. destruct (Contract _ Here) as (pr & source & next & view & Found & Live & Idle & Move & _).
    split.
    - intros (status & p & m & At & _ & End). unfold pid in Found. assert (pr = p) as -> by congruence.
      assert (source = Returnstate (Values.Vint status) Kstop m) as -> by congruence.
      inversion Move; subst. match goal with H : ClightLocal.ordinary_step _ _ _ |- _ => inversion H end.
    - eexists _, _. split; [|exact (ordinary_view_enables_production _ ext _ _ _ _ _ _ Linked Found Live Idle Move)].
      reflexivity. }
  destruct (first_fair_selection _ _ _ _ _ _ phase Exec Fair (conj Frame Start) Ready
    (fun s event s' H Step Other => conj (Stable s event s' (proj1 H) Step (or_introl Other))
      (Peers s event s' (proj2 H) Step Other))) as (j & event & Time & Wait & [Inv Here] & Act & Sel & Step).
  destruct (Contract _ Here) as (p & source & next & view & Found & Live & Idle & Move & Post).
  assert (Clean : event <> SigkillDelivered pid) by (intro Bad; subst event; exact (Healthy j Act)).
  destruct (ordinary_unless_killed _ _ _ _ _ _ _ _ _ _ Linked Found Live Idle Move Step Sel Clean) as (-> & After).
  exists j. refine (conj Time (conj _ (conj Act (conj _ _)))).
  - intros i e Range At Self. destruct (Nat.eq_dec i j) as [->|Other].
    { split; [congruence|exact (contract_ticket _ _ _ _ _ _ Linked Cert Contract Here)]. }
    exfalso. exact (Wait i e ltac:(lia) At Self).
  - exact (Stable _ _ _ Inv Step (or_intror eq_refl)).
  - now rewrite After.
Qed.

Theorem deadline_local_contract program ext call run n P Q F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ProductionComposition.fault_free run -> local_frame program ext pid F -> F (at_state run n) -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  source_frame program pid P -> local_step_contract program ext pid P Q ->
  exists j, n <= j /\ local_actions run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run (S j)) /\ Q (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy. apply (deadline_ordinary_contract program ext call run n P Q F Linked Exec Fair).
  intros j Killed. apply Healthy. exists j,(SigkillDelivered pid). exact (conj Killed I).
Qed.


Theorem deadline_local_guarded_path points program call run n ep b base c d P F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  local_frame program (linux points) pid F -> F (at_state run n) -> refresh_guard b base P ->
  guarded_path (globalenv program) P c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, n <= j /\ local_actions run pid n j /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Stable Frame Guard Path. revert n Frame.
  induction Path as [c|c mid d Step Tail IH]; intros n Frame Start.
  - exists n. split; [lia|]. split; [intros j event Time; lia|auto].
  - destruct (deadline_ordinary_contract program _ call run n _ _ _ Linked Exec Fair (linux_root_immune _ _ _ _ Exec) Stable Frame Start
      (at_control_peer points program pid None ep b base c)
      (guarded_source _ _ _ _ _ _ _ _ P Guard Step)
      (guarded_step_contract program (linux points) pid None ep b base c mid P Guard Step))
      as (j & Later & Quiet & Action & Kept & Next).
    destruct (IH (S j) Kept Next) as (k & K & Rest & End). exists k. split; [lia|].
    exact (conj (deadline_local_join _ _ _ _ _ Quiet Rest) End).
Qed.

Theorem deadline_local_control_path points program call run n ep b base c d F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  local_frame program (linux points) pid F -> F (at_state run n) ->
  control_path (globalenv program) c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, n <= j /\ local_actions run pid n j /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Stable Frame Path Start.
  exact (deadline_local_guarded_path _ _ _ _ _ _ _ _ _ _ (fun _ => True) _ Linked Exec Fair Stable Frame
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Path) Start).
Qed.

Theorem quiet_root_contract program ext call run n P Q F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ProductionComposition.fault_free run -> local_frame program ext pid F -> F (at_state run n) -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  source_frame program pid P -> local_step_contract program ext pid P Q ->
  exists j, n <= j /\ no_commit run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    F (at_state run (S j)) /\ Q (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy Stable Frame Start Peers Cert Contract.
  destruct (deadline_local_contract program ext call run n P Q F Linked Exec Fair Healthy Stable Frame Start Peers Cert Contract)
    as (j & Time & Local & Post). exists j. exact (conj Time (conj (deadline_local_quiet _ _ _ _ Local) Post)).
Qed.

Theorem quiet_root_guarded_path points program call run n ep b base c d P F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) -> refresh_guard b base P ->
  guarded_path (globalenv program) P c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, n <= j /\ no_commit run pid n j /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Healthy Stable Frame Guard Path Start.
  destruct (deadline_local_guarded_path points program call run n ep b base c d P F Linked Exec Fair Stable Frame Guard Path Start)
    as (j & Time & Local & Post). exists j. exact (conj Time (conj (deadline_local_quiet _ _ _ _ Local) Post)).
Qed.

Theorem quiet_root_control_path points program call run n ep b base c d F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) ->
  control_path (globalenv program) c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, n <= j /\ no_commit run pid n j /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Healthy Stable Frame Path Start.
  destruct (deadline_local_control_path points program call run n ep b base c d F Linked Exec Fair Stable Frame Path Start)
    as (j & Time & Local & Post). exists j. exact (conj Time (conj (deadline_local_quiet _ _ _ _ Local) Post)).
Qed.
