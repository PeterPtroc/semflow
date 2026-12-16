From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl MainClight MainForkEntry ProcessCore ProcessSleep ProductionControl
  ProductionExecution ProductionOrdinary ProductionSpawn ProductionWorkerEntry.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainChildEntry MainIpcReturn
  ProductionComposition ProductionDiagnostics ProductionMainRead ProgramLink WorkerSpawnResources.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
#[local] Existing Instance ConfigActors.actor_cell_default.

Definition running_at pid s := exists p st, current_process s pid = Some p /\ life p = Running st.

Lemma control_running pid parent ep b base c s : at_control pid parent ep b base c s -> running_at pid s.
Proof. intros (old & current & m & Found & _). eexists _, _. exact (conj Found eq_refl). Qed.

Local Lemma timed_reap_zombie transition rt parent child raw rt' :
  timed_step transition rt (ProcessAction parent (Reaped child raw)) rt' ->
  exists c, PTree.get child (processes (timed_process_host rt)) = Some c /\ life c = Zombie raw.
Proof.
  intro Step. inversion Step; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (program & _ & Schedule) end.
  inversion Schedule as [w w' pid p orig fresh op l region Found Live Import Reduction Export]; subst.
  inversion Reduction; subst.
  cbn [timed_process_host]. eauto.
Qed.

Theorem reaped_requires_zombie program ext call run j parent child raw :
  execution program ext call run -> action_at run j = Some (KernelEvent (ProcessAction parent (Reaped child raw))) ->
  ~ running_at child (at_state run j).
Proof.
  intros Exec Event (p & st & At & Live). pose proof (proj2 Exec j) as Step. rewrite Event in Step.
  destruct Step as [_ Step]. inversion Step; subst.
  match goal with H : timed_step _ _ _ _ |- _ =>
    destruct (timed_reap_zombie _ _ _ _ _ _ H) as (c & Found & Dead) end.
  assert (Current : current_process (at_state run j) child = Some c).
  { unfold runtime_for in Found. destruct uses_shared_view in Found; exact Found. }
  congruence.
Qed.

(* A phase stable under other processes cannot disappear before the next
   local action. The upper bound need not be a fairness witness. *)
Theorem bounded_phase_selects program ext call run n stop pid (P : ProductionState -> Prop) :
  execution program ext call run -> (n <= stop)%nat -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  ~ P (at_state run stop) ->
  exists j event, (n <= j < stop)%nat /\ P (at_state run j) /\ action_at run j = Some event /\
    event_process event = Some pid /\ production_step program ext (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec Time Start Peers.
  assert (Choice : P (at_state run stop) \/
    exists j event, (n <= j < stop)%nat /\ P (at_state run j) /\ action_at run j = Some event /\
      event_process event = Some pid /\ production_step program ext (at_state run j) event (at_state run (S j))).
  { induction Time as [|t Time IH]; [now left|].
    destruct IH as [Here|(j & event & Bounds & Rest)]; [|right; exists j, event; split; [lia|exact Rest]].
    pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
    - assert (Dec : {event_process event = Some pid} + {event_process event <> Some pid}) by (decide equality; apply Pos.eq_dec).
      destruct Dec as [Self|Other].
      + right. exists t, event. split; [lia|exact (conj Here (conj Action (conj Self (proj2 Step))))].
      + left. exact (Peers _ _ _ Here (proj2 Step) Other).
    - left. now rewrite (proj1 Step). }
  intro End. destruct Choice; [contradiction|assumption].
Qed.

Theorem bounded_local_contract program ext call run n stop pid P Q :
  ProgramLink.linked = Some program -> execution program ext call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  local_step_contract program ext pid P Q ->
  exists j, (n <= j < stop)%nat /\ P (at_state run j) /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    Q (at_state run (S j)).
Proof.
  intros Linked Exec Healthy Time End Start Peers Contract.
  assert (Absent : ~ P (at_state run stop)).
  { intro H. apply End. destruct (Contract _ H) as (p & st & next & view & Found & Live & _).
    exists p, st. exact (conj Found Live). }
  destruct (bounded_phase_selects _ _ _ _ _ _ _ _ Exec Time Start Peers Absent)
    as (j & event & Later & Here & Action & Selected & Step).
  destruct (Contract _ Here) as (p & source & next & view & Found & Live & Idle & Move & Post).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found Live Idle Move Step Selected Clean) as (-> & After).
  exists j. rewrite After. exact (conj Later (conj Here (conj Action Post))).
Qed.

Theorem bounded_guarded_path points program call run n stop pid parent ep b base c d P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> refresh_guard b base P ->
  guarded_path (globalenv program) P c d -> at_control pid parent ep b base c (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ at_control pid parent ep b base d (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Guard Path. revert n Time.
  induction Path as [c|c mid d Step Tail IH]; intros n Time Start.
  - exists n. split; [|exact Start]. assert (n <> stop) by (intro Eq; subst n; apply End; eapply control_running; exact Start). lia.
  - destruct (bounded_local_contract _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start
      (at_control_peer points program pid parent ep b base c)
      (guarded_step_contract program (linux points) pid parent ep b base c mid P Guard Step))
      as (j & Later & _ & Action & Next).
    destruct (IH (S j) (proj2 Later) Next) as (k & K & Final). exists k. split; [lia|exact Final].
Qed.
