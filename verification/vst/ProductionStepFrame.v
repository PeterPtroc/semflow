From Coq Require Import Lia List ZArith.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev ProductionExecution ProductionPoolFrame
  ProductionRuntimeInvariant ProductionSourceFrame.
From SemFlow Require ProductionDiagnostics.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).

Lemma caller_pool_frame j b n w after pid p st changed :
  PTree.get pid (processes w) = Some p -> life p = Running st ->
  processes after = PTree.set pid changed (processes w) ->
  selected_frame (j pid) b n w pid after -> pool_frame j b n w after.
Proof.
  intros Found Live Table Frame who q next At Run. destruct (Pos.eq_dec who pid) as [->|Other].
  - exists pid, p, st. exact (conj Found (conj Live (conj eq_refl (Frame _ _ _ _ Found Live At Run)))).
  - rewrite Table, PTree.gso in At by exact Other. exists who, q, next. auto using snapshot_refl.
Qed.

Definition action_frame (j : positive -> meminj) b n w event after :=
  forall pid, event_process event = Some pid -> selected_frame (j pid) b n w pid after.

Lemma timer_pool_frame transition j b bytes rt op rt' :
  let w := timed_process_host rt in let after := timed_process_host rt' in
  timed_step transition rt op rt' -> mapping w = Some (shared_view b bytes) ->
  (forall pid child, op = ProcessAction pid (Forked child) -> j pid = j child) ->
  action_frame j b (Z.of_nat (length bytes)) w (KernelEvent op) after ->
  pool_frame j b (Z.of_nat (length bytes)) w after.
Proof.
  cbn zeta. intros Step. destruct Step as [m now requests future Later
    |m now requests prod pid next Idle (program & Linked & Schedule)
    |m now requests pid p s memory req Idle Lookup Active Import Enter
    |m now requests pid p s memory req wake next region Waiting Lookup Active Import Wake Export];
    cbn [timed_process_host]; intros Map Copy Frame; try apply pool_frame_refl.
  - eapply scheduled_pool_frame; [exact Schedule|exact Map|intros; eapply Copy; congruence|exact (Frame pid eq_refl)].
  - eapply caller_pool_frame; [exact Lookup|exact Active|reflexivity|exact (Frame pid eq_refl)].
Qed.

Theorem linux_pool_frame points program j b n s event s' :
  production_step program (linux points) s event s' ->
  (forall op, event = KernelEvent op -> exists bytes, visible_mapping s (timed_actor op) = Some (shared_view b bytes) /\
    Z.of_nat (length bytes) = n) ->
  (forall pid child, event = KernelEvent (ProcessAction pid (Forked child)) -> j pid = j child) ->
  action_frame j b n (host_of s) event (host_of s') -> pool_frame j b n (host_of s) (host_of s').
Proof.
  destruct 1 as [s op next Step | s output next output' result Open Step |
    s s' pid code pr ef args ret cc operands k m Found Live Idle Clock External |
    s pid pr state Queued Child Found Parent Live]; intros Map Copy Frame.
  - destruct (Map op eq_refl) as (bytes & View & <-). unfold visible_mapping in View. unfold runtime_for in Step.
    destruct (uses_shared_view s (timed_actor op)); [|discriminate].
    exact (timer_pool_frame _ _ _ _ _ _ _ Step View (fun pid child E => Copy pid child (f_equal KernelEvent E)) Frame).
  - assert (Table : processes (timed_process_host (runtime_for s (Some (file_owner output)))) = processes (host_of s))
      by (unfold runtime_for; destruct uses_shared_view; reflexivity).
    inversion Step; subst. match goal with Eq : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- Eq in Table end.
    cbn [timed_process_host] in Table. match goal with At : PTree.get (file_owner _) (processes _) = Some _ |- _ =>
      rewrite Table in At; eapply caller_pool_frame; [exact At|eassumption| |exact (Frame _ eq_refl)] end.
    cbn [host_of project_output runtime merge_runtime timed_process_host host_mapping update_life replace_processes processes].
    now rewrite Table.
  - destruct (linux_external_updates_only_caller _ _ _ _ _ _ External) as (p & st & _ & Table & _).
    eapply caller_pool_frame; [exact Found|exact Live|exact Table|exact (Frame _ eq_refl)].
  - eapply caller_pool_frame; [exact Found|exact Live|reflexivity|exact (Frame _ eq_refl)].
Qed.

(* The scheduler can stop at a returned state. Such suffixes contribute
   the identity frame and require no fabricated action. *)
Theorem execution_pool_frame points program call run start stop j b n :
  execution program (linux points) call run -> (start <= stop)%nat ->
  (forall t op, (start <= t < stop)%nat -> action_at run t = Some (KernelEvent op) ->
    exists bytes, visible_mapping (at_state run t) (timed_actor op) = Some (shared_view b bytes) /\ Z.of_nat (length bytes) = n) ->
  (forall t pid child, (start <= t < stop)%nat -> action_at run t = Some (KernelEvent (ProcessAction pid (Forked child))) ->
    j pid = j child) ->
  (forall t event, (start <= t < stop)%nat -> action_at run t = Some event ->
    action_frame j b n (host run t) event (host run (S t))) ->
  pool_frame j b n (host run start) (host run stop).
Proof.
  intros Exec Bound Map Copy Frame. eapply pool_frame_interval; [exact Bound|]. intros t Range.
  pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
  - destruct Step as (_ & Move).
    eapply linux_pool_frame; [exact Move| | |exact (Frame _ _ Range Action)].
    + intros op ->. exact (Map t op Range Action).
    + intros pid child ->. exact (Copy t pid child Range Action).
  - destruct Step as (Same & _). rewrite Same. apply pool_frame_refl.
Qed.
