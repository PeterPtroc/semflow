From SemFlow Require Export ProductionActionSpan.
From Coq Require Import Arith Lia.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionExecution ProductionOrdinary ProductionPrivateSteps
  ProductionWorkerBase SysV.
From SemFlow Require ProductionComposition ProgramLink.

Lemma quiet_private run pid n u : private_span run pid n u -> no_commit run pid n u.
Proof.
  intros Span j batch B Act. destruct (Span j _ B Act eq_refl) as ([[Eq _]|(other & Eq & _)] & _); discriminate Eq.
Qed.

Theorem deadline_quiet_contract program ext call run n stop pid P Q :
  ProgramLink.linked = Some program -> execution program ext call run -> ProductionComposition.fault_free run ->
  n <= stop -> private_deadline run pid stop -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  source_frame program pid P -> local_step_contract program ext pid P Q ->
  exists j, n <= j < stop /\ no_commit run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    Q (at_state run (S j)).
Proof.
  intros Linked Exec Healthy Time End Start Peers Cert Contract.
  assert (Running : forall s, P s -> running_at pid s).
  { intros s H. destruct (Contract _ H) as (p & st & next & view & Found & Live & _).
    exists p,st. exact (conj Found Live). }
  destruct (deadline_selection _ _ _ _ _ _ _ _ Exec Time End Start Peers Running)
    as (j & event & Bounds & Wait & Here & Action & Selected & Step & Limit).
  destruct (Contract _ Here) as (p & source & next & view & Found & Live & Idle & Move & Post).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j,event; now split).
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found Live Idle Move Step Selected Clean) as (-> & After).
  assert (Later : n <= j < stop) by (split; [lia|exact (Limit (contract_ticket _ _ _ _ _ _ Linked Cert Contract Here))]).
  exists j. refine (conj Later (conj (quiet_selected _ _ _ _ _ Wait Action _) (conj Action _))).
  - intros batch Eq. discriminate Eq.
  - now rewrite After.
Qed.

Theorem bounded_quiet_contract program ext call run n stop pid P Q :
  ProgramLink.linked = Some program -> execution program ext call run -> ProductionComposition.fault_free run ->
  n <= stop -> ~ running_at pid (at_state run stop) -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  source_frame program pid P -> local_step_contract program ext pid P Q ->
  exists j, n <= j < stop /\ no_commit run pid n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    Q (at_state run (S j)).
Proof. intros L E H T D. exact (deadline_quiet_contract _ _ _ _ _ _ _ _ _ L E H T (or_introl D)). Qed.
