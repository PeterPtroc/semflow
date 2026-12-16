From Coq Require Import Arith Lia PArith.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionOrdinary ProductionParent ProductionPrivateSteps ProductionWorkerBase.
From SemFlow Require ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Cut a private computation at an arbitrary observation, without assuming
   that a future scheduling choice or a return exists. *)
Definition enabled_span program ext run pid n u := private_span run pid n u /\
  forall i, n <= i < u -> pid_enabled program ext pid (at_state run i).

Definition private_cut program ext run pid n stop (Q : ProductionState -> Prop) :=
  exists t, n <= t <= stop /\ enabled_span program ext run pid n t /\
    (Q (at_state run t) \/
     (running_at pid (at_state run t) /\ pid_enabled program ext pid (at_state run t) /\
       (t = stop \/ action_at run t = Some (SigkillDelivered pid)))).

Lemma cut_bind program ext run pid n stop P Q :
  private_cut program ext run pid n stop P ->
  (forall t, n <= t <= stop -> P (at_state run t) -> private_cut program ext run pid t stop Q) ->
  private_cut program ext run pid n stop Q.
Proof.
  intros (t & Time & [Span Enabled] & [Here|Early]) Next.
  - destruct (Next t Time Here) as (u & End & [After Safe] & Result).
    exists u. split; [lia|]. split; [|exact Result]. split; [exact (span_join _ _ _ _ _ Span After)|].
    intros i Range. destruct (Nat.lt_ge_cases i t); [apply Enabled|apply Safe]; lia.
  - exists t. exact (conj Time (conj (conj Span Enabled) (or_intror Early))).
Qed.

Lemma prefix_enabled program ext call run n j pid (P : ProductionState -> Prop) :
  execution program ext call run -> P (at_state run n) -> not_selected run pid n j ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  (forall s, P s -> pid_enabled program ext pid s) ->
  forall i, n <= i <= j -> pid_enabled program ext pid (at_state run i).
Proof.
  intros Exec Start Wait Peer Ready i Range.
  destruct (prefix_selection _ _ _ _ n i pid P Exec (proj1 Range) Start Peer)
    as [[_ Here]|(t & e & Interval & _ & _ & Act & Sel & _)].
  - exact (Ready _ Here).
  - exfalso. exact (Wait t e ltac:(lia) Act Sel).
Qed.

Theorem interruptible_step points program call run n stop pid parent ep b base c Q :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> n <= stop ->
  at_control pid parent ep b base c (at_state run n) -> source_frame program pid (at_control pid parent ep b base c) ->
  private_step program (linux points) pid (at_control pid parent ep b base c) Q ->
  private_cut program (linux points) run pid n stop Q.
Proof.
  intros Link Exec Time Start Cert Contract.
  pose proof (at_control_peer points program pid parent ep b base c) as Peer.
  assert (Ready : forall s, at_control pid parent ep b base c s -> pid_enabled program (linux points) pid s).
  { intros s Here. destruct (Contract _ Here) as (p & source & next & Found & Life & Idle & Move & _).
    eexists _,_. split; [|exact (ordinary_view_enables_production _ _ _ _ _ _ _ _ Link Found Life Idle Move)]. reflexivity. }
  destruct (prefix_selection _ _ _ _ _ _ pid _ Exec Time Start Peer) as [(Wait & Here)|
    (j & event & Bounds & Wait & Here & Action & Selected & Move)].
  - exists stop. split; [lia|]. split.
    + split; [exact (span_wait _ _ _ _ Wait)|]. intros i Range.
      exact (prefix_enabled _ _ _ _ _ _ _ _ Exec Start Wait Peer Ready i ltac:(lia)).
    + right. exact (conj (control_running _ _ _ _ _ _ _ Here) (conj (Ready _ Here) (or_introl eq_refl))).
  - pose proof (prefix_enabled _ _ _ _ _ _ _ _ Exec Start Wait Peer Ready) as Enabled.
    destruct (Classical_Prop.classic (event = SigkillDelivered pid)) as [->|Clean].
    + exists j. split; [lia|]. split.
      * split; [exact (span_wait _ _ _ _ Wait)|]. intros i Range. apply Enabled. lia.
      * right. exact (conj (control_running _ _ _ _ _ _ _ Here) (conj (Ready _ Here) (or_intror Action))).
    + destruct (Contract _ Here) as (p & source & next & Found & Live & Idle & Step & Post).
      destruct (ordinary_unless_killed _ _ _ _ _ _ _ _ _ _ Link Found Live Idle Step Move Selected Clean) as (-> & After).
      exists (S j). split; [lia|]. split; [|left;now rewrite After]. split; [|intros i Range; apply Enabled; lia].
      apply span_tick; [exact Wait|exact Action|exact (contract_ticket _ _ _ _ _ _ Link Cert (private_step_local _ _ _ _ _ Contract) Here)|].
      destruct Here as (old & bytes & archived & _ & _ & View & _). rewrite After, View.
      apply resumed_visible. unfold visible_mapping in View. destruct uses_shared_view; [reflexivity|discriminate View].
Qed.

Theorem interruptible_path points program call run n stop pid parent ep b base c d G :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> n <= stop ->
  refresh_guard b base G -> guarded_path (globalenv program) G c d -> at_control pid parent ep b base c (at_state run n) ->
  private_cut program (linux points) run pid n stop (at_control pid parent ep b base d).
Proof.
  intros Link Exec Time Guard Path. revert n Time.
  induction Path as [c|c mid d Step Tail IH]; intros n Time Start.
  - exists n. split; [lia|]. split; [split; [intros j e B|intros i B];lia|now left].
  - eapply cut_bind; [exact (interruptible_step _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time Start
      (guarded_source _ _ _ _ _ _ _ _ G Guard Step) (guarded_private_step _ _ _ _ _ _ _ _ _ G Guard Step))|].
    intros t Range. apply IH. lia.
Qed.
