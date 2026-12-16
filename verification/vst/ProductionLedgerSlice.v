From Coq Require Import Arith Lia List PArith ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRuntimeInvariant ProductionRejection.
From SemFlow Require Observation ProcessWritev ProductionDiagnostics.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

(* Rebase the IPC accounting after all children and semaphores are gone.
   Older, released acquisitions cannot justify new live resources. *)
Definition no_new event := match event with
  | KernelEvent op => kernel_acquisitions op = []
  | _ => True end.

Lemma stable_ledger_slice points program call run lo hi :
  execution program (linux points) call run ->
  acquired_resources (at_state run hi) = acquired_resources (at_state run lo) ->
  forall i event, lo <= i < hi -> action_at run i = Some event -> no_new event.
Proof.
  intros Exec Same i [op| | |] Time Act; try exact I.
  destruct (linux_run_acquisition_suffix _ _ _ _ lo i Exec ltac:(lia)) as [xs X].
  destruct (linux_run_acquisition_suffix _ _ _ _ (S i) hi Exec ltac:(lia)) as [ys Y].
  pose proof (proj2 Exec i) as Step. rewrite Act in Step.
  assert (Eq : acquired_resources (at_state run (S i)) = acquired_resources (at_state run i) ++ kernel_acquisitions op)
    by (destruct Step as [_ Move]; inversion Move; reflexivity).
  rewrite Y, Eq, X in Same. apply (f_equal (@length _)) in Same. rewrite !app_length in Same.
  apply length_zero_iff_nil. lia.
Qed.

Lemma registered_slice_step points program root ledger s event s' :
  production_step program (linux points) s event s' -> no_new event ->
  ipc_registered root ledger (host_of s) -> ipc_registered root ledger (host_of s').
Proof.
  destruct 1 as [s timed next Step | s output next output' result Open Step |
                  s s' pid code p ef args ret cc operands k m Found Running Idle Clock External |
                  s pid p st Queued Child Found Parent Running]; intros Quiet Registered.
  - apply ProductionRuntimeInvariant.ipc_registered_merge; [exact Registered|].
    pose proof (ProductionRuntimeInvariant.ipc_registered_timed _ _ _ _ _ _ Step
      (ProductionRuntimeInvariant.ipc_registered_runtime_for _ _ _ _ Registered)) as Kept.
    cbn [no_new] in Quiet. now rewrite Quiet,app_nil_r in Kept.
  - unfold project_output, write_output_bytes. cbn zeta.
    apply ProductionRuntimeInvariant.ipc_registered_merge; [exact Registered|].
    pose proof (ProductionRuntimeInvariant.ipc_registered_runtime_for root _ s (Some (ProcessWritev.file_owner output)) Registered) as LocalRegistered.
    inversion Step; subst;
      match goal with Eq : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- Eq in LocalRegistered end.
    cbn [timed_process_host] in LocalRegistered |- *.
    eapply ProductionRuntimeInvariant.ipc_registered_update_life; [eassumption|].
    eapply ProductionRuntimeInvariant.ipc_registered_change_view; [exact LocalRegistered|].
    eapply ProductionRuntimeInvariant.exported_view_block; eassumption.
  - eapply ProductionRuntimeInvariant.linux_external_preserves_ipc_registered; eassumption.
  - apply ProductionRuntimeInvariant.ipc_registered_merge; [exact Registered|]. cbn [timed_process_host].
    apply ProductionRuntimeInvariant.ipc_registered_update_life; [exact Found|].
    now apply ProductionRuntimeInvariant.ipc_registered_exit.
Qed.

Theorem no_new_children_or_set points program call run lo hi :
  execution program (linux points) call run ->
  (forall i event, lo <= i < hi -> action_at run i = Some event -> no_new event) ->
  (forall pid p, current_process (at_state run lo) pid = Some p -> pid = root_pid call) ->
  semaphore_set (host_of (at_state run lo)) = None ->
  forall i, lo <= i <= hi ->
    (forall pid p, current_process (at_state run i) pid = Some p -> pid = root_pid call) /\
    semaphore_set (host_of (at_state run i)) = None.
Proof.
  intros Exec Stable Only Empty i [First End].
  set (ledger := match mapping (host_of (at_state run lo)) with
    | Some v => [Observation.resource Observation.SharedMapping (Pos.to_nat (shared_block v))]
    | None => [] end).
  assert (Frame : ipc_registered (root_pid call) ledger (host_of (at_state run i))).
  { induction First as [|i First IH].
    - constructor.
      + intros pid p Ne At. contradiction (Ne (Only _ _ At)).
      + intros sid sem SetAt. congruence.
      + intros v At. unfold ledger. rewrite At. now left.
    - specialize (IH ltac:(lia)). pose proof (proj2 Exec i) as Step.
      destruct (action_at run i) as [event|] eqn:Act.
      + exact (registered_slice_step _ _ _ _ _ _ _ (proj2 Step) (Stable i event ltac:(lia) Act) IH).
      + now rewrite (proj1 Step). }
  destruct Frame as [Children Sets _]. split.
  - intros pid p At. destruct (Pos.eq_dec pid (root_pid call)) as [E|Ne]; [exact E|].
    specialize (Children _ _ Ne At). unfold ledger in Children. destruct (mapping _) in Children; simpl in Children; intuition discriminate.
  - destruct (semaphore_set (host_of (at_state run i))) as [[sid sem]|] eqn:At; [|reflexivity].
    specialize (Sets _ _ eq_refl). unfold ledger in Sets. destruct (mapping _) in Sets; simpl in Sets; intuition discriminate.
Qed.
