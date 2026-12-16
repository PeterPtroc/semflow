From VST.floyd Require Import proofauto.
From VST.msl Require predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution.
From SemFlow Require ProcessSequential ProductionOrdinary ProgramLink WorkerGet.

Definition consume_get_ready call pid k ve te jm s :=
  ~ returned call s /\ PTree.get pid (pending_sleeps (runtime s)) = None /\
  exists p archived, current_process s pid = Some p /\ life p = Running (WorkerGet.at_get k ve te archived) /\
    import_shared (visible_mapping s (Some pid)) archived = Some (m_dry jm).

Local Lemma consume_get_ready_view program call s pid k ve te jm shared dst lane cap na nb live spare old F :
  let rho := construct_rho (filter_genv (globalenv program)) ve te in
  let target := WorkerGet.get_entry k ve te (m_dry jm) shared dst lane in
  ProgramLink.linked = Some program -> PTree.get WorkerClight._buffer_get ve = None ->
  typecheck_environ WorkerGet.get_tycontext rho ->
  predicates_hered.app_pred (WorkerGet.consume_pre shared dst lane cap na nb live spare old F rho) (m_phi jm) ->
  consume_get_ready call pid k ve te jm s ->
  ~ returned call s /\ exists p source,
    current_process s pid = Some p /\ life p = Running source /\
    PTree.get pid (pending_sleeps (runtime s)) = None /\
    ProcessSequential.ordinary_view_step (globalenv program) (source, visible_mapping s (Some pid)) E0
      (target, visible_mapping s (Some pid)).
Proof.
  cbv zeta. intros Linked Local Typed Owned (Active & Idle & p & archived & Found & Live & Imported).
  destruct (WorkerGet.linked_consume_calls_buffer_get _ k _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Local Typed Owned)
    as [_ Call].
  split; [exact Active|]. exists p, (WorkerGet.at_get k ve te archived).
  refine (conj Found (conj Live (conj Idle _))).
  eapply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm).
  - exact Imported.
  - exact Call.
  - apply (shared_snapshot_round_trip _ _ _ Imported).
Qed.

(* The same call evidence supplies the enabled case of state_safe and
   the exact successor for a nonfaulting step of this process. *)
Theorem consumer_get_enabled_and_forced program ext call s pid k ve te jm shared dst lane cap na nb live spare old F :
  let rho := construct_rho (filter_genv (globalenv program)) ve te in
  let target := WorkerGet.get_entry k ve te (m_dry jm) shared dst lane in
  let kind := ProcessAction pid CStep in
  ProgramLink.linked = Some program -> PTree.get WorkerClight._buffer_get ve = None ->
  typecheck_environ WorkerGet.get_tycontext rho ->
  predicates_hered.app_pred (WorkerGet.consume_pre shared dst lane cap na nb live spare old F rho) (m_phi jm) ->
  consume_get_ready call pid k ve te jm s ->
  exists p, current_process s pid = Some p /\
    let after := project_kernel ext s kind (ProductionOrdinary.ordinary_resume s pid p target (visible_mapping s (Some pid))) in
    production_step program ext s (KernelEvent kind) after /\
    (forall event actual, production_step program ext s event actual -> event_process event = Some pid ->
      ~ fault_event event -> event = KernelEvent kind /\ actual = after).
Proof.
  cbv zeta. intros Linked Local Typed Owned Start.
  destruct (consume_get_ready_view program call s pid k ve te jm shared dst lane cap na nb live spare old F
    Linked Local Typed Owned Start)
    as (_ & p & source & Found & Live & Idle & Move).
  exists p. split; [exact Found|]. split.
  - eapply ProductionOrdinary.ordinary_view_enables_production; eassumption.
  - intros event actual Step Selected Healthy.
    eapply ProductionOrdinary.selected_ordinary_view_step; eassumption.
Qed.

(* The worker invariant must preserve the protected snapshot across peer
   actions. The ordinary call rule is reused on the imported memory. *)
Theorem fair_consumer_calls_buffer_get program ext call run n pid k ve te jm shared dst lane cap na nb live spare old F :
  let rho := construct_rho (filter_genv (globalenv program)) ve te in
  let phase := consume_get_ready call pid k ve te jm in
  let target := WorkerGet.get_entry k ve te (m_dry jm) shared dst lane in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  ~ failure_seen run -> PTree.get WorkerClight._buffer_get ve = None ->
  typecheck_environ WorkerGet.get_tycontext rho ->
  predicates_hered.app_pred (WorkerGet.consume_pre shared dst lane cap na nb live spare old F rho) (m_phi jm) ->
  phase (at_state run n) ->
  (forall s event s', phase s -> production_step program ext s event s' ->
    event_process event <> Some pid -> phase s') ->
  exists j p, (n <= j)%nat /\ phase (at_state run j) /\ current_process (at_state run j) pid = Some p /\
    action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    current_process (at_state run (S j)) pid = Some (process (parent_pid p) (errno_cell p) (Running target)).
Proof.
  cbv zeta. intros Linked Exec [Fair _] Healthy Local Typed Owned Start Peers.
  set (phase := consume_get_ready call pid k ve te jm).
  set (target := WorkerGet.get_entry k ve te (m_dry jm) shared dst lane) in *.
  set (successor := fun s => (target, visible_mapping s (Some pid))).
  assert (SelectedHealthy : forall j event, action_at run j = Some event -> event_process event = Some pid -> ~ fault_event event).
  { intros j event Action _ Fault. apply Healthy. exists j, event. exact (conj Action Fault). }
  assert (Ready : forall s, phase s -> ~ returned call s /\ exists p source,
    current_process s pid = Some p /\ life p = Running source /\ PTree.get pid (pending_sleeps (runtime s)) = None /\
    ProcessSequential.ordinary_view_step (globalenv program) (source, visible_mapping s (Some pid)) E0 (successor s)).
  { intros s Here. eapply consume_get_ready_view; eassumption. }
  destruct (ProductionOrdinary.fair_selected_ordinary_view_step _ _ _ _ _ _ phase successor
    Linked Exec Fair SelectedHealthy Start Ready Peers) as (j & p & source & Later & Here & Found & _ & _ & Event & After).
  exists j, p. refine (conj Later (conj Here (conj Found (conj Event _)))).
  rewrite After. apply ProductionOrdinary.ordinary_resume_process.
Qed.
