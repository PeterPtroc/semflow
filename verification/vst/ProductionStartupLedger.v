From Coq Require Import Arith Lia List ZArith.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel ProductionUnmap.
From SemFlow Require Observation ProductionDiagnostics ProductionMainOutput ProcessProjectionLifecycle ProductionPeer SharedInit.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Definition no_children ledger := forall pid, ~ In (Observation.resource Observation.ChildProcess pid) ledger.
Definition setup_kernel op := match op with
  | Tick | ProcessAction _ CStep | ProcessAction _ (SemaphoreCreated _) | ProcessAction _ (SemaphoreConfigured _) => True
  | _ => False end.
Definition setup_span run i j := forall t, i <= t < j -> exists op,
  action_at run t = Some (KernelEvent op) /\ setup_kernel op.

Lemma moves_setup call run i j : root_moves call run i j -> setup_span run i j.
Proof. intros Moves t Time. destruct (Moves _ Time) as [E|E]; eexists; exact (conj E I). Qed.

Local Lemma projected_mapping points program s p b after :
  production_step program (linux points) s (KernelEvent (ProcessAction p (Mapped b SharedInit.shared_size))) after ->
  root_mapping_detached after = false ->
  exists v, mapping (host_of after) = Some v /\ mapped_length v = SharedInit.shared_size.
Proof.
  intro Step. inversion Step as [before event next Timed| | |]; subst. intro Attached.
  change (root_mapping_detached s = false) in Attached.
  inversion Timed as [|w now requests op who final Idle Move| |]; subst.
  assert (Stock : clight_production_fragment w p (Mapped b SharedInit.shared_size) final).
  { destruct Move as (prog & Link & Scheduled). exists prog. split; [exact Link|].
    inversion Scheduled as [before reduced pid proc st synced ev result region Found Live Import Reduce Export]; subst.
    econstructor; [exact Found|exact Live|exact Import| |exact Export].
    inversion Reduce; subst; econstructor; eassumption. }
  destruct (ProcessProjectionLifecycle.production_mapping_transition _ _ _ _ _ Stock)
    as (_ & proc & st & alloc & ready & k & _ & _ & _ & _ & ->).
  cbn [project_kernel merge_runtime host_of runtime timed_process_host host_mapping mapping]. rewrite Attached.
  eexists. split; [reflexivity|]. unfold mapped_length. cbn [shared_bytes].
  rewrite repeat_length,Z2Nat.id; [reflexivity|change (0 <= 18328)%Z; lia].
Qed.

Definition startup_shape s := no_children (acquired_resources s) /\
  (exists v, mapping (host_of s) = Some v /\ mapped_length v = SharedInit.shared_size).
Theorem startup_frame points program call run i j b :
  execution program (linux points) call run ->
  ProductionMainOutput.output_phase_ledger (acquired_resources (at_state run i)) ->
  action_at run i = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) ->
  S i <= j -> setup_span run (S i) j -> root_mapping_detached (at_state run j) = false ->
  startup_shape (at_state run j).
Proof.
  intros Exec Ledger Mapped Le. induction Le as [|t Le IH]; intros Range Attached.
  - pose proof (proj2 Exec i) as Move. rewrite Mapped in Move. split.
    + destruct Move as [_ Step]. inversion Step as [before event next Timed| | |]; subst.
      intros pid Listed. apply in_app_or in Listed as [Old|New].
      * exact (Ledger _ Old (or_introl eq_refl)).
      * destruct New as [Bad|Bad]; [discriminate Bad|contradiction].
    + exact (projected_mapping _ _ _ _ _ _ (proj2 Move) Attached).
  - destruct (Range t ltac:(lia)) as (op & Event & Kind).
    pose proof (proj2 Exec t) as Move. rewrite Event in Move.
    destruct Move as [_ Step]. inversion Step as [before e next Timed| | |]; subst.
    rewrite <- H1 in Attached.
    change (root_mapping_detached (at_state run t) = false) in Attached.
    destruct (IH ltac:(intros z Bound; apply Range; lia) Attached) as (Empty & [a bytes] & Map & Len).
    split.
    + intros pid Listed. apply in_app_or in Listed as [Old|New]; [exact (Empty _ Old)|].
      destruct op as [|who act| |]; try contradiction. destruct act; try contradiction.
      destruct New as [Bad|Bad]; [discriminate Bad|contradiction].
    + assert (Visible : uses_shared_view (at_state run t) (timed_actor op) = true)
        by (unfold uses_shared_view; destruct timed_actor; now rewrite ?Attached).
      unfold runtime_for in Timed. rewrite Visible in Timed.
      destruct (ProductionPeer.timed_frame _ _ _ _ Timed _ _ Map) as (fresh & View & Equal).
      cbn [host_of project_kernel runtime merge_runtime timed_process_host host_mapping mapping].
      rewrite Attached. eexists. split; [exact View|]. unfold mapped_length. cbn [shared_bytes]. rewrite <- Equal. exact Len.
Qed.
