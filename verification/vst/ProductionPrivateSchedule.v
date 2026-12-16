From Coq Require Import List ZArith.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProcessSleep ProductionExecution ProductionPrivateReply.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

Definition private_request ge b w pid op := forall p st synced,
  PTree.get pid (processes w) = Some p -> life p = Running st ->
  import_shared (mapping w) (state_mem st) = Some synced ->
  forall next reduced, reduce MmapGuard.linux_step ge pid p w (with_mem st synced) op (Running next) reduced ->
  mapping w <> None -> keeps_block b synced (state_mem next).

Lemma private_schedule ge b bytes w pid op after :
  schedule MmapGuard.linux_step ge w pid op after -> mapping w = Some (shared_view b bytes) ->
  private_request ge b w pid op -> mapping after = mapping w.
Proof.
  destruct 1 as [w reduced self proc st synced op result region Here Live Import Reduce Export].
  intros Map Permit.
  assert (Same : mapping reduced = Some (shared_view b bytes)) by (destruct Reduce; congruence || exact Map).
  change (region = mapping w). destruct result as [next|code]; cbn [reconcile] in Export; rewrite Same in Export.
  - pose proof (Permit proc st synced Here Live Import next reduced Reduce ltac:(congruence)) as Frame.
    rewrite Map in Import.
    rewrite (private_export _ _ _ _ _ Import Frame) in Export. congruence.
  - congruence.
Qed.

Definition private_timer program b rt op :=
  let w := timed_process_host rt in
  match op with
  | ProcessAction pid action => private_request (globalenv program) b w pid action
  | LeftSleep pid _ => forall req p, PTree.get pid (pending_sleeps rt) = Some req ->
      PTree.get pid (processes w) = Some p -> away b (errno_cell p) /\ away b (timespec_address req)
  | _ => True
  end.

Lemma private_timed_step program b bytes rt op rt' :
  ProgramLink.linked = Some program -> timed_step MmapGuard.linux_step rt op rt' ->
  mapping (timed_process_host rt) = Some (shared_view b bytes) -> private_timer program b rt op ->
  mapping (timed_process_host rt') = mapping (timed_process_host rt).
Proof.
  intros Linked Step. destruct Step as [m now requests future Later
    |m now requests prod pid next Idle (prog & Link & Schedule)
    |m now requests pid p s memory req Idle Lookup Active Import Enter
    |m now requests pid p s memory req wake next region Waiting Lookup Active Import Wake Export];
    cbn [timed_process_host]; intros Map Permit; try reflexivity.
  - assert (prog = program) as -> by congruence. eapply private_schedule; eassumption.
  - destruct (Permit req p Waiting Lookup) as (Err & Addr).
    rewrite Map in Import, Export. rewrite (private_export _ _ _ _ _ Import (private_wake _ _ _ _ _ _ _ Wake Err Addr)) in Export.
    change (region = mapping m). congruence.
Qed.

Theorem private_kernel_view points program b bytes s op after peer :
  ProgramLink.linked = Some program -> production_step program (linux points) s (KernelEvent op) after ->
  root_mapping_detached s = false -> mapping (host_of s) = Some (shared_view b bytes) ->
  private_timer program b (runtime s) op -> visible_mapping after (Some peer) = visible_mapping s (Some peer).
Proof.
  intros Linked Move Attached Map Permit. inversion Move as [before event next Step| | |]; subst.
  assert (Visible : uses_shared_view s (timed_actor op) = true)
    by (unfold uses_shared_view; destruct timed_actor; now rewrite ?Attached).
  unfold runtime_for in Step. rewrite Visible in Step.
  pose proof (private_timed_step _ _ _ _ _ _ Linked Step Map Permit) as Same.
  unfold visible_mapping, uses_shared_view.
  cbn [host_of project_kernel runtime merge_runtime timed_process_host host_mapping mapping root_mapping_detached launch].
  rewrite Attached. exact Same.
Qed.
