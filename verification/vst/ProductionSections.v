From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ProductionAdmission ProductionCritical ProductionExecution ProductionInitialPool
  ProductionMutexInterval ProductionPermitInterval ProductionQueuePool ProductionRound.
From SemFlow Require Buffer BufferPut Input ProductionDiagnostics ProgramLink TraceRecordProof.

Import ListNotations.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Boundaries are execution times, including the state immediately following
   a release. Idle intervals may include interrupted calls and peer exits. *)
Inductive sections run b sid conf tasks start a d queue count :
    nat -> Z -> Z -> list Buffer.item -> Z -> Prop :=
| sections_start : sections run b sid conf tasks start a d queue count start a d queue count
| sections_idle t u na nb live i : sections run b sid conf tasks start a d queue count t na nb live i ->
    (t <= u)%nat -> permit_interval run None t u ->
    sections run b sid conf tasks start a d queue count u na nb live i
| sections_release first last pid na nb live i xa xb out index :
    sections run b sid conf tasks start a d queue count first na nb live i ->
    section run pid b sid conf tasks first last na nb live i xa xb out index ->
    sections run b sid conf tasks start a d queue count (S last) xa xb out index.

Definition history run b sid conf tasks start := sections run b sid conf tasks start 0 0 [] 0.

Lemma suffix_bounds b m i final index : row_suffix b m i final index ->
  i <= index /\ (i <= TraceRecordProof.trace_cap -> index <= TraceRecordProof.trace_cap).
Proof. induction 1; lia. Qed.

Lemma sections_bounds run b sid conf tasks start a d queue count stop na nb live i :
  sections run b sid conf tasks start a d queue count stop na nb live i ->
  (start <= stop)%nat /\ count <= i /\ (count <= TraceRecordProof.trace_cap -> i <= TraceRecordProof.trace_cap).
Proof.
  induction 1 as [|t u na nb live i H IH Le Quiet|first last pid na nb live i xa xb out index H IH Round];
    [lia|lia|].
  destruct Round as (Lt & _ & ac & rel & bytes & raw & m & after & next & base & final & _ & _ & _ & _ & _ & Rows & _).
  pose proof (suffix_bounds _ _ _ _ _ Rows). lia.
Qed.

Theorem sections_join run b sid conf tasks start a d queue count mid na nb live i stop xa xb out index :
  sections run b sid conf tasks start a d queue count mid na nb live i ->
  sections run b sid conf tasks mid na nb live i stop xa xb out index ->
  sections run b sid conf tasks start a d queue count stop xa xb out index.
Proof. intros Left Right. induction Right; [exact Left|eapply sections_idle|eapply sections_release]; eassumption. Qed.

Theorem sections_free points program call run b sid conf tasks start a d queue count stop na nb live i :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run start) b sid a d queue count ->
  sections run b sid conf tasks start a d queue count stop na nb live i ->
  client_interval program b run start stop -> free_pool conf tasks (at_state run stop) b sid na nb live i.
Proof.
  intros Linked Exec Initial Steps. induction Steps as [|t u na nb live i Steps IH Le Quiet|
    first last pid na nb live i xa xb out index Steps IH Round]; intros Client; [exact Initial| |].
  - eapply free_interval; [exact Linked|exact Exec|exact Le|apply IH| |exact Quiet];
      pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)); intros j e Range; apply Client; lia.
  - pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
    pose proof (proj1 Round) as Lt.
    assert (Prefix : client_interval program b run start first) by (intros j e Range; apply Client; lia).
    assert (Locked : client_interval program b run (S first) last) by (intros j e Range; apply Client; lia).
    exact (proj1 (section_free_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Locked (IH Prefix) Round)).
Qed.

Theorem history_pool points program call run b sid conf records tasks start stop na nb live i :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  history run b sid conf tasks start stop na nb live i ->
  (start <= stop)%nat /\ 0 <= i <= TraceRecordProof.trace_cap /\ Zlength live = na + nb /\
  free_pool conf tasks (at_state run stop) b sid na nb live i.
Proof.
  intros Linked Exec Initial Client Steps.
  pose proof (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec
    (initial_free_pool _ _ _ _ _ _ Initial) Steps Client) as Free.
  destruct (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps) as (Order & Lo & Hi).
  split; [exact Order|]. split; [split; [exact Lo|apply Hi; unfold TraceRecordProof.trace_cap; lia]|].
  split; [|exact Free]. destruct Free as (_ & _ & bytes & raw & m & v & _ & _ & (base & synced & _ & Ok & _) & _).
  eapply BufferPut.counts_sum; exact Ok.
Qed.
