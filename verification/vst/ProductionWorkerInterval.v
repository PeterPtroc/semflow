From Coq Require Import Arith Lia PArith.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionCommitSpan ProductionInterruptible
  ProductionWorkerBase ProductionPrivateSteps SysV.
From SemFlow Require ProductionDiagnostics.

(* During a blocking operation the precise kernel witness replaces ordinary
   enabledness. The end of an interval may be the observation itself. *)
Definition worker_progress program ext pid s := pid_enabled program ext pid s \/
  exists p st, current_process s pid = Some p /\ life p = Running st /\ kernel_waiting s pid p st.
(* Retain the source certificate of each selected instruction. This
   permits a later frame argument over a whole interval, including sleep. *)
Definition worker_action s e next :=
  match e with
  | ExternalEvent pid reply => ProductionDiagnostics.scheduled_diagnostic pid reply s next
  | KernelEvent (ProcessAction _ (SemopEnded _ Rejected)) | SigkillDelivered _ => True
  | _ => worker_local s e
  end.
Definition worker_actions run pid n t := forall i e, n <= i < t -> action_at run i = Some e ->
  event_process e = Some pid -> worker_action (at_state run i) e (at_state run (S i)).
Definition worker_interval program ext run pid n t := no_commit run pid n t /\ worker_actions run pid n t /\
  forall i, n <= i < t -> worker_progress program ext pid (at_state run i).
Definition worker_cut program ext run pid n stop (Q : nat -> Prop) :=
  exists t, n <= t <= stop /\ worker_interval program ext run pid n t /\
    (Q t \/ (running_at pid (at_state run t) /\ worker_progress program ext pid (at_state run t) /\
      (t = stop \/ action_at run t = Some (SigkillDelivered pid)))).

Lemma worker_now program ext run pid n stop (Q : nat -> Prop) : n <= stop -> Q n -> worker_cut program ext run pid n stop Q.
Proof. intros Time At. exists n. split; [lia|]. split; [|now left]. split; [intros j batch B;lia|]. split; [intros j e B|intros j B];lia. Qed.

Lemma worker_bind program ext run pid n stop P Q :
  worker_cut program ext run pid n stop P ->
  (forall t, n <= t <= stop -> P t -> worker_cut program ext run pid t stop Q) ->
  worker_cut program ext run pid n stop Q.
Proof.
  intros (t & Time & (Quiet & First & Progress) & [Here|Early]) Next.
  - destruct (Next t Time Here) as (u & End & (After & Second & Safe) & Result).
    exists u. split; [lia|]. split; [|exact Result]. split; [exact (quiet_join _ _ _ _ _ Quiet After)|].
    split; [intros i e B; destruct (Nat.lt_ge_cases i t); [apply First|apply Second];lia|].
    intros i Range. destruct (Nat.lt_ge_cases i t); [apply Progress|apply Safe]; lia.
  - exists t. exact (conj Time (conj (conj Quiet (conj First Progress)) (or_intror Early))).
Qed.

Lemma worker_private program ext run pid n stop P :
  private_cut program ext run pid n stop P -> worker_cut program ext run pid n stop (fun t => P (at_state run t)).
Proof.
  intros (t & Time & [Span Enabled] & Result). exists t. split; [exact Time|]. split.
  - split; [exact (quiet_private _ _ _ _ Span)|]. split; [|intros i Range;left;exact (Enabled i Range)].
    intros i e B Act Sel. destruct (Span i e B Act Sel) as [[(-> & Ticket)|(batch & -> & Ticket)] _];exact Ticket.
  - destruct Result as [Here|(Live & Ready & End)]; [now left|right; exact (conj Live (conj (or_introl Ready) End))].
Qed.

Theorem worker_selection program ext call run pid n stop (P : ProductionState -> Prop) (Q : nat -> Prop) :
  execution program ext call run -> n <= stop -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  (forall i, n <= i <= stop -> P (at_state run i) -> running_at pid (at_state run i) /\ worker_progress program ext pid (at_state run i)) ->
  (forall j event, n <= j < stop -> P (at_state run j) -> action_at run j = Some event -> event_process event = Some pid ->
    production_step program ext (at_state run j) event (at_state run (S j)) -> event <> SigkillDelivered pid ->
    (forall batch, event <> KernelEvent (ProcessAction pid (SemopEnded batch Committed))) /\
    worker_action (at_state run j) event (at_state run (S j)) /\ Q (S j)) ->
  worker_cut program ext run pid n stop Q.
Proof.
  intros Exec Time Start Peer Progress Selected.
  assert (Safe : forall j, n <= j <= stop -> not_selected run pid n j -> forall i, n <= i <= j ->
      worker_progress program ext pid (at_state run i)).
  { intros j Range Wait i Bounds.
    destruct (prefix_selection _ _ _ _ n i pid P Exec (proj1 Bounds) Start Peer)
      as [[_ Here]|(t & e & Interval & _ & _ & Act & Sel & _)].
    - exact (proj2 (Progress i ltac:(lia) Here)).
    - exfalso. exact (Wait t e ltac:(lia) Act Sel). }
  assert (Early : forall t, n <= t <= stop -> not_selected run pid n t -> P (at_state run t) ->
      (t = stop \/ action_at run t = Some (SigkillDelivered pid)) -> worker_cut program ext run pid n stop Q).
  { intros t Range Wait Here End. exists t. split; [exact Range|]. split.
    - split; [intros i batch B A; exact (Wait _ _ B A eq_refl)|].
      split; [intros i e B A Sel; exact (False_rect _ (Wait i e B A Sel))|intros i B; exact (Safe t Range Wait i ltac:(lia))].
    - destruct (Progress t Range Here) as [Live Ready]. right. exact (conj Live (conj Ready End)). }
  destruct (prefix_selection _ _ _ _ n stop pid P Exec Time Start Peer) as [[Wait Here]|
    (j & event & Bounds & Wait & Here & Act & Sel & Step)].
  - apply (Early stop ltac:(lia) Wait Here). now left.
  - destruct (Classical_Prop.classic (event = SigkillDelivered pid)) as [->|Other].
    + exact (Early j ltac:(lia) Wait Here (or_intror Act)).
    + destruct (Selected j event Bounds Here Act Sel Step Other) as (Quiet & Witness & Result).
      exists (S j). split; [lia|]. split; [|now left]. split; [exact (quiet_selected _ _ _ _ _ Wait Act Quiet)|].
      split; [|intros i Range;exact (Safe j ltac:(lia) Wait i ltac:(lia))].
      intros i e B A Select. destruct (Nat.eq_dec i j) as [->|Ne].
      * assert (e = event) as -> by congruence. exact Witness.
      * exfalso. exact (Wait i e ltac:(lia) A Select).
Qed.
