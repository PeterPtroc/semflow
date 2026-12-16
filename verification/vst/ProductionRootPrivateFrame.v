From Coq Require Import Lia Relation_Operators.
From compcert Require Import Clight Events Maps.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionOrdinary ProductionParent ProductionPrivateSteps.
From SemFlow Require ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

(* Only the selected process must preserve its view. Other actions are
   handled separately, so a client can use the singleton process table. *)
Definition private_frame program ext pid (F : ProductionState -> Prop) :=
  (forall s event s', F s -> production_step program ext s event s' -> event_process event <> Some pid -> F s') /\
  (forall s p next, F s -> current_process s pid = Some p ->
    F (project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next (visible_mapping s (Some pid))))).

Theorem private_root_contract program ext call run n P Q F L :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ProductionComposition.fault_free run -> local_frame program ext pid L -> L (at_state run n) ->
  private_frame program ext pid F -> F (at_state run n) -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  private_step program ext pid P Q ->
  exists j, n <= j /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    L (at_state run (S j)) /\ F (at_state run (S j)) /\ Q (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy Stable Ledger [Peers Resume] Frame Start Other Contract.
  eapply fair_root_contract with (P := fun s => F s /\ P s) (Q := fun s => F s /\ Q s);
    [exact Linked|exact Exec|exact Fair|exact Healthy|exact Stable|exact Ledger|now split| |].
  - intros s event s' [Inv At] Step Diff. exact (conj (Peers _ _ _ Inv Step Diff) (Other _ _ _ At Step Diff)).
  - apply private_step_local. intros s [Inv At].
    destruct (Contract s At) as (p & st & next & Found & Live & Idle & Move & Post).
    exists p,st,next. exact (conj Found (conj Live (conj Idle (conj Move (conj (Resume _ _ _ Inv Found) Post))))).
Qed.

Theorem private_root_path points program call run n ep b base c d F L :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid L -> L (at_state run n) ->
  private_frame program (linux points) pid F -> F (at_state run n) ->
  control_path (globalenv program) c d -> at_control pid None ep b base c (at_state run n) ->
  exists j, n <= j /\ L (at_state run j) /\ F (at_state run j) /\ at_control pid None ep b base d (at_state run j).
Proof.
  intros pid Linked Exec Fair Healthy Stable Ledger Preserve Frame Steps.
  pose proof (control_path_guard _ (fun _ => True) _ _ Steps) as Path. clear Steps. revert n Ledger Frame.
  induction Path as [c|c mid d Step Tail IH]; intros n Ledger Frame Start.
  - exists n. auto.
  - destruct (private_root_contract program _ call run n _ _ _ _ Linked Exec Fair Healthy Stable Ledger Preserve Frame Start
      (at_control_peer points program pid None ep b base c)
      (guarded_private_step program (linux points) pid None ep b base c mid (fun _ => True) (fun _ _ _ => I) Step))
      as (j & Later & Action & Kept & After & Next).
    destruct (IH (S j) Kept After Next) as (k & K & End). exists k. split; [lia|exact End].
Qed.
