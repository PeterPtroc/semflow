From Coq Require Import Lia List PArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionCollectLoop ProductionCollectStart ProductionCollectFinish
  ProductionCollectResume ProductionExecution ProductionFairCollection ProductionRootKernel ProductionRuntimeInvariant
  ProductionSoloFrame ProductionRootPrivateFrame ProductionOrdinary ProductionTimedFrame ProductionBackingStep ProductionControl.
From SemFlow Require ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma collection_final call run c launch start finish payload effect slots n order final last :
  collection call run c launch start finish payload effect slots n order final last ->
  collect_boundary call run c final (payload final) last.
Proof. induction 1; assumption. Qed.

Lemma solo_awake points program call run n ep st :
  execution program (linux points) call run -> root_alone call ep st (host_of (at_state run n)) ->
  PTree.get (root_pid call) (pending_sleeps (runtime (at_state run n))) = None ->
  pending_sleeps (runtime (at_state run n)) = PTree.empty _.
Proof.
  intros Exec Alone Idle. pose proof (linux_reachable_sleepers_live _ _ _ _ (execution_reaches_states _ _ _ _ Exec n)) as Live.
  apply PTree.extensionality. intro pid. rewrite PTree.gempty.
  destruct (PTree.get pid (pending_sleeps (runtime (at_state run n)))) as [ticket|] eqn:Found; [|reflexivity].
  destruct (Live _ _ Found) as (_ & p & source & At & _).
  destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone At) as [-> _]. congruence.
Qed.

Local Lemma solo_backing program ext call ep b n :
  local_frame program ext (root_pid call) (fun s =>
    (exists st, root_alone call ep st (host_of s)) /\ attached_backing s b n).
Proof.
  intros s event after [(st & Alone) [Active Pool]] Step [Other| ->].
  - destruct (solo_peer _ _ _ _ _ _ _ _ Active Alone Step Other) as (future & _ & ->).
    exact (conj (ex_intro _ st Alone) (conj Active Pool)).
  - inversion Step as [before event next Timed| | |]; subst.
    unfold runtime_for, uses_shared_view in Timed. cbn [timed_actor] in Timed. rewrite Active in Timed. change (timed_step MmapGuard.linux_step (runtime s) (ProcessAction (root_pid call) CStep) next) in Timed.
    pose proof (timed_backing _ _ _ _ _ Timed Pool) as Next.
    unfold attached_backing, host_of, project_kernel, merge_runtime. rewrite Active.
    cbn [runtime timed_process_host root_mapping_detached].
    assert (Same : forall w, host_mapping w (mapping w) = w) by (intros []; reflexivity).
    rewrite Same. split; [|exact (conj eq_refl Next)].
    inversion Timed; subst.
    match goal with F : production_fragment_step _ _ _ CStep _ |- _ =>
      destruct F as (prog & Link & Schedule);
      eapply ProductionRootKernel.cstep_preserves_root_process; [|exact Schedule]
    end.
    unfold host_of in Alone. match goal with E : _ = runtime s |- _ => rewrite <- E in Alone end. exact Alone.
Qed.

Definition respects_view (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point) :=
  forall before pid after, mapping (timed_process_host after) = mapping (timed_process_host before) ->
    points before (ProcessAction pid CStep) after = nil.

Definition returning_frame points call ep base s := solo_frame call ep base s /\
  (respects_view points -> timeline s = timeline base).

Local Lemma return_private points program call ep base :
  private_frame program (linux points) (root_pid call) (returning_frame points call ep base).
Proof.
  destruct (solo_private program (linux points) call ep base) as [Peer Local]. split.
  - intros s event after [Frame Quiet] Step Other. split; [exact (Peer _ _ _ Frame Step Other)|].
    destruct (proj1 Frame) as [st Alone].
    destruct (solo_peer _ _ _ _ _ _ _ _ (proj1 (proj2 Frame)) Alone Step Other) as (future & _ & ->). exact Quiet.
  - intros s p next [Frame Quiet] Found. split; [exact (Local _ _ _ Frame Found)|].
    intro Observer. unfold project_kernel. cbn [timeline ProductionDiagnostics.linux_integration
      ProductionDiagnostics.integrate_diagnostics kernel_points].
    change (timeline s ++ points (runtime s) (ProcessAction (root_pid call) CStep)
      (merge_runtime s (Some (root_pid call)) (ordinary_resume s (root_pid call) p next
        (visible_mapping s (Some (root_pid call))))) = timeline base).
    rewrite Observer; [rewrite app_nil_r; exact (Quiet Observer)|].
    unfold merge_runtime, ordinary_resume, visible_mapping, uses_shared_view, runtime_for.
    rewrite (proj1 (proj2 Frame)). reflexivity.
Qed.

Theorem collected_return points program call run conf records c start finish n sid actors tasks ids order final last mark release st :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  launched program call run conf records c start finish n sid actors tasks ids ->
  collected program call run conf records c start finish n sid actors tasks ids order final last mark release ->
  root_alone call (collector_errno c) st (host_of (at_state run last)) ->
  attached_backing (at_state run last) (shared_addr c) SharedInit.shared_size ->
  exists u v, (respects_view points -> timeline (at_state run (S v)) = timeline (at_state run last)) /\
    last <= u < v /\ action_at run u = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
    action_at run v = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
    solo_frame call (collector_errno c) (at_state run last) (at_state run (S v)) /\
    attached_backing (at_state run (S v)) (shared_addr c) SharedInit.shared_size /\
    launch (at_state run (S v)) = call /\ pending_sleeps (runtime (at_state run (S v))) = PTree.empty _ /\
    children_returned call run c sid conf actors tasks (S v).
Proof.
  intros Linked Exec Fair Healthy Launch Done Alone Backing. pose proof (proj1 Backing) as Attached.
  destruct Launch as [(le & regs & fd & Caller & _) _ Private [Run [Prod Flag]] Text _ _ _ Size _ _ _ _ _].
  destruct Done as [Trace _ [Final Empty] _ _ _ _ _].
  pose proof (collection_final _ _ _ _ _ _ _ _ _ _ _ _ _ Trace) as Boundary.
  assert (Call : is_call_cont (caller c)) by (rewrite Caller; exact I).
  destruct (framed_collect_finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Call Private Run Prod Flag Text
    (eq_trans (proj1 Final) Size) Empty Boundary (return_private points program call (collector_errno c) (at_state run last))
    (conj (solo_initial _ _ _ _ Alone Attached) (fun _ => eq_refl))
    (solo_backing _ _ _ _ _ _) (conj (ex_intro _ st Alone) Backing))
    as (u & v & Times & Mark & Release & [Frame Quiet] & [_ End] & Return).
  exists u,v. split; [exact Quiet|]. refine (conj Times (conj Mark (conj Release (conj Frame (conj End (conj _ (conj _ Return))))))).
  - exact (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _
      (execution_reaches_states _ _ _ _ Exec (S v)))).
  - destruct (proj1 Frame) as [state Only]. destruct Return as (_ & jm & (_ & _ & _ & _ & Idle & _) & _).
    exact (solo_awake _ _ _ _ _ _ _ Exec Only Idle).
Qed.
