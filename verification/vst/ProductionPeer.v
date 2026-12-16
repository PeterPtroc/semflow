From Coq Require Import Bool List PArith ZArith.
From compcert Require Import Clight Maps Memory.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution.
From SemFlow Require ProcessLinuxFile ProcessWritev ProductionDiagnostics ProductionFileOpen
  ProductionInput ProductionKill ProductionLibc ProductionOutputFile ProductionRuntimeInvariant
  ProductionSignalSetup ProductionUnmap.

Local Notation linux := ProductionDiagnostics.linux_integration.

Local Lemma local_runtime s actor :
  processes (timed_process_host (runtime_for s actor)) = processes (host_of s) /\
  pending_sleeps (runtime_for s actor) = pending_sleeps (runtime s) /\
  mapping (timed_process_host (runtime_for s actor)) = visible_mapping s actor.
Proof. unfold runtime_for, visible_mapping. destruct uses_shared_view; repeat split. Qed.

Local Lemma timed_peer transition before event after peer p st :
  timed_step transition before event after -> timed_actor event <> Some peer ->
  PTree.get peer (processes (timed_process_host before)) = Some p -> life p = Running st ->
  PTree.get peer (processes (timed_process_host after)) = Some p /\
  PTree.get peer (pending_sleeps after) = PTree.get peer (pending_sleeps before).
Proof.
  destruct 1; cbn [timed_actor timed_process_host pending_sleeps]; intros Other Found Live.
  - auto.
  - destruct H0 as (prog & Link & Step). split; [|reflexivity].
    eapply schedule_preserves_running_peer; [exact Step|congruence|exact Found|exact Live].
  - split; [exact Found|apply PTree.gso; congruence].
  - cbn [update_life replace_processes processes]. now rewrite PTree.gso, PTree.gro by congruence.
Qed.

Theorem linux_step_frames_running_peer points program s event s' peer p st :
  production_step program (linux points) s event s' -> event_process event <> Some peer ->
  current_process s peer = Some p -> life p = Running st ->
  current_process s' peer = Some p /\
  PTree.get peer (pending_sleeps (runtime s')) = PTree.get peer (pending_sleeps (runtime s)).
Proof.
  destruct 1 as [s op next Step | s output next output' result Open Step |
    s s' pid code pr ef args ret cc operands k m Found Running Idle Clock External |
    s pid pr state Queued Child Found Parent Running]; cbn [event_process]; intros Other Present Live.
  - destruct (local_runtime s (timed_actor op)) as (Table & Sleeps & _).
    rewrite <- Sleeps. eapply (timed_peer _ _ _ next _ _ _ Step Other); [now rewrite Table|exact Live].
  - destruct (local_runtime s (Some (ProcessWritev.file_owner output))) as (Table & Sleeps & _).
    inversion Step; subst; match goal with Eq : timed_host _ _ _ = runtime_for _ _ |- _ =>
      rewrite <- Eq in Table, Sleeps end.
    cbn [timed_process_host pending_sleeps] in Table, Sleeps. unfold current_process.
    cbn [project_output write_output_bytes runtime merge_runtime host_of timed_process_host host_mapping
      update_life replace_processes processes pending_sleeps]. now rewrite PTree.gso, Table, Sleeps by congruence.
  - destruct (ProductionRuntimeInvariant.linux_external_updates_only_caller _ _ _ _ _ _ External)
      as (caller & result & _ & Table & Sleeps & _).
    unfold current_process. now rewrite Table, Sleeps, PTree.gso by congruence.
  - unfold current_process. cbn [deliver_sigkill host_of runtime merge_runtime timed_process_host host_mapping
      processes update_life exit_semantics replace_processes pending_sleeps].
    now rewrite PTree.gso, PTree.gro by congruence.
Qed.

(* Publication can replace every byte, but not the inherited address range. *)
Definition backing_frame (before after : option SharedView) := forall b old,
  before = Some (shared_view b old) -> exists bytes, after = Some (shared_view b bytes) /\ length old = length bytes.

Local Lemma backing_refl r : backing_frame r r.
Proof. intros b old ->. now exists old. Qed.

Local Lemma export_frame r m r' : export_shared r m = Some r' -> backing_frame r r'.
Proof.
  intros Export b old ->. cbn [export_shared shared_block shared_bytes] in Export.
  destruct (Mem.loadbytes _ _ _ _) as [bytes|] eqn:Read; [|discriminate]. injection Export as <-.
  exists bytes. split; [reflexivity|]. now rewrite (Mem.loadbytes_length _ _ _ _ _ Read), Nat2Z.id.
Qed.

Local Lemma scheduled_frame transition ge before pid op after :
  schedule transition ge before pid op after -> backing_frame (mapping before) (mapping after).
Proof.
  destruct 1 as [w w' who pr st m action next region At Life Import Reduced Export].
  intros b old Map. assert (Same : mapping w' = Some (shared_view b old)) by (destruct Reduced; congruence || exact Map).
  destruct next; cbn [reconcile] in Export.
  - exact (export_frame _ _ _ Export b old Same).
  - injection Export as <-. now exists old.
Qed.

Local Lemma timed_frame transition before event after :
  timed_step transition before event after ->
  backing_frame (mapping (timed_process_host before)) (mapping (timed_process_host after)).
Proof.
  destruct 1; try apply backing_refl.
  - destruct H0 as (prog & Link & Step). eapply scheduled_frame; exact Step.
  - eapply export_frame; eassumption.
Qed.

Local Lemma merge_frame s actor next peer p st :
  backing_frame (visible_mapping s actor) (mapping (timed_process_host next)) ->
  PTree.get peer (processes (timed_process_host next)) = Some p -> life p = Running st ->
  backing_frame (visible_mapping s (Some peer))
    (if uses_shared_view s (Some peer) then mapping (timed_process_host (merge_runtime s actor next)) else None).
Proof.
  unfold visible_mapping. intros Frame Found Live. destruct (uses_shared_view s (Some peer)) eqn:Uses;
    [|apply backing_refl]. unfold merge_runtime. cbn [timed_process_host host_mapping mapping].
  destruct (root_mapping_detached s) eqn:Detached.
  - assert (Retain : has_running_child (launch s) (timed_process_host next) = true).
    { apply ProductionUnmap.running_child_characterizes_mapping_retention. exists peer, p, st.
      split; [|now split]. intro Eq. unfold uses_shared_view in Uses.
      rewrite Detached, Eq, Pos.eqb_refl in Uses. discriminate. }
    unfold retain_child_mapping. rewrite Retain. destruct (uses_shared_view s actor); [exact Frame|apply backing_refl].
  - assert (Active : uses_shared_view s actor = true) by (destruct actor; unfold uses_shared_view; now rewrite ?Detached).
    now rewrite Active in Frame.
Qed.

Local Lemma merged_visible s s' actor next peer p st :
  runtime s' = merge_runtime s actor next -> launch s' = launch s ->
  root_mapping_detached s' = root_mapping_detached s ->
  backing_frame (visible_mapping s actor) (mapping (timed_process_host next)) ->
  current_process s' peer = Some p -> life p = Running st ->
  backing_frame (visible_mapping s (Some peer)) (visible_mapping s' (Some peer)).
Proof.
  intros Runtime Launch Detached Frame Found Live.
  assert (Uses : uses_shared_view s' (Some peer) = uses_shared_view s (Some peer))
    by (unfold uses_shared_view; now rewrite Launch, Detached).
  unfold current_process, host_of in Found. rewrite Runtime in Found.
  unfold visible_mapping at 2. unfold host_of. rewrite Uses, Runtime. exact (merge_frame s actor next peer p st Frame Found Live).
Qed.

Local Lemma external_frame points program s s' pid code peer p st :
  external_call (linux points) program pid code s s' -> pid <> peer ->
  current_process s peer = Some p -> current_process s' peer = Some p -> life p = Running st ->
  backing_frame (visible_mapping s (Some peer)) (visible_mapping s' (Some peer)).
Proof.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]]
    Other Before After Live.
  all: try solve [first [destruct Print|destruct Kill|destruct Signal|destruct Libc|destruct Output];
    eapply merged_visible; [reflexivity|reflexivity|reflexivity|eapply export_frame; eassumption|exact After|exact Live]].
  - destruct code; try solve [inversion Unmap; subst; unfold visible_mapping, uses_shared_view;
      match goal with D : root_mapping_detached _ = false |- _ => rewrite D end; apply backing_refl].
    rewrite (proj2 (ProductionUnmap.successful_munmap_retains_live_child_view _ _ _ Unmap) peer p st
      ltac:(congruence) Before Live). unfold visible_mapping. destruct uses_shared_view; [apply backing_refl|discriminate].
  - destruct Input; apply backing_refl.
  - pose proof (proj1 (ProductionInput.reader_external_frames_kernel _ _ _ _ _ Reader)) as Same.
    unfold visible_mapping. rewrite Same. destruct Reader as [before session event next who reply Active Step Class Visible].
    destruct next; apply backing_refl.
  - contradiction.
Qed.

Theorem linux_step_frames_peer_backing points program s event s' peer p st :
  production_step program (linux points) s event s' -> event_process event <> Some peer ->
  current_process s peer = Some p -> life p = Running st ->
  backing_frame (visible_mapping s (Some peer)) (visible_mapping s' (Some peer)).
Proof.
  intros Move Other Before Live.
  pose proof (proj1 (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Move Other Before Live)) as After.
  destruct Move as [s op next Step | s output next output' result Open Step |
    s s' pid code pr ef args ret cc operands k m Found Running Idle Clock External |
    s pid pr state Queued Child Found Parent Running].
  - eapply merged_visible; [reflexivity|reflexivity|reflexivity| |exact After|exact Live].
    rewrite <- (proj2 (proj2 (local_runtime s (timed_actor op)))). exact (timed_frame _ _ _ _ Step).
  - eapply merged_visible; [reflexivity|reflexivity|reflexivity| |exact After|exact Live].
    pose proof (proj2 (proj2 (local_runtime s (Some (ProcessWritev.file_owner output))))) as View.
    inversion Step; subst; match goal with Eq : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- Eq in View end.
    cbn [ProcessWritev.file_owner]. rewrite <- View. eapply export_frame; eassumption.
  - eapply external_frame; [exact External|cbn [event_process] in Other; congruence|exact Before|exact After|exact Live].
  - eapply merged_visible; [reflexivity|reflexivity|reflexivity| |exact After|exact Live].
    unfold visible_mapping. destruct uses_shared_view; [apply backing_refl|discriminate].
Qed.
