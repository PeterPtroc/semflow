From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionDelay ProductionDelayStack
  ProductionExecution ProductionParent ProductionReap ProductionSleepSchedule ProductionSpawn ProductionStartupFrame
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerRole.
From SemFlow Require ConfigActors ConfigReadPrefix ConfigTask Input MainForkReturn ProductionComposition
  ProductionDiagnostics ProgramLink WorkerActorResources WorkerDelay WritevMemory.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.

Lemma expose_errno children cells cfg count eb eo (R : mpred) :
  spawn_frame children cells cfg count (errno_bytes eb eo * R)%logic =
    (errno_bytes eb eo * spawn_frame children cells cfg count R)%logic.
Proof.
  unfold spawn_frame, table_frame.
  rewrite <- (VST.msl.seplog.sepcon_assoc (MainChildEntry.pid_table _ _) (ConfigActors.actor_count _ _) _).
  rewrite <- VST.msl.seplog.sepcon_assoc,
    (VST.msl.seplog.sepcon_comm (_ * _)%logic (errno_bytes eb eo)), !VST.msl.seplog.sepcon_assoc. reflexivity.
Qed.

Theorem worker_snapshot_fields ep b rb cfg actors tasks jm i :
  worker_snapshot ep b rb cfg actors tasks jm -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= start (Znth i actors) <= 3000 -> worker_fields cfg i (Znth i actors) (m_dry jm).
Proof.
  intros [_ (eb & eo & sid & conf & producers & status & children & cells & _ & _ & _ & _ & _ & _ & Owned)]
    Range Count Delay.
  assert (Inputs : (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm)).
  { assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned].
    unfold spawn_frame, table_frame, spawn_private, parent_payload, ConfigActors.actor_table.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (WorkerActorResources.selected_worker_owns_entry_fields jm rb cfg actors i _ Range Count Delay Inputs)
    as (rest & OK & Split & Fields). exact (worker_field_loads jm rb cfg actors i _ OK Fields).
Qed.

Theorem deadline_snapshot_delay points program call run n stop pid parent ep b rb cfg actors tasks jm k ms :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> 0 <= ms <= 3000 ->
  worker_snapshot ep b rb cfg actors tasks jm ->
  at_control pid parent ep b (m_dry jm) (delay_call k ms) (at_state run n) ->
  exists j after, (n < j <= stop)%nat /\ no_commit run pid n j /\ WorkerDelay.ns_ms ms <= run_time run j - run_time run n /\
    worker_snapshot ep b rb cfg actors tasks after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Range [Valid (eb & eo & sid & conf & producers & status & children & cells &
    -> & Errno & Align & Table & Cfg & Private & Owned)] At.
  pose proof (spawn_frame_outside children cells cfg (Zlength actors) b _ Table Cfg Private) as Outside.
  unfold spawn_private in Owned, Outside. rewrite expose_errno in Owned, Outside.
  destruct (deadline_delay_ms _ _ _ _ _ _ _ _ _ _ _ _ k ms _ Linked Exec Healthy Time End Valid Range Errno Outside Owned At)
    as (j & after & Bounds & Quiet & Budget & Live & Frame & Return).
  exists j, after. split; [lia|]. refine (conj Quiet (conj Budget (conj (conj Live _) Return))).
  exists eb, eo, sid, conf, producers, status, children, cells.
  rewrite <- expose_errno in Frame. exact (conj eq_refl (conj Errno (conj Align (conj Table (conj Cfg (conj Private Frame)))))).
Qed.

Theorem worker_snapshot_delay points program call run n stop pid parent ep b rb cfg actors tasks jm k ms :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> 0 <= ms <= 3000 ->
  worker_snapshot ep b rb cfg actors tasks jm ->
  at_control pid parent ep b (m_dry jm) (delay_call k ms) (at_state run n) ->
  exists j after, (n < j < stop)%nat /\ no_commit run pid n j /\ WorkerDelay.ns_ms ms <= run_time run j - run_time run n /\
    worker_snapshot ep b rb cfg actors tasks after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) (at_state run j).
Proof.
  intros L E H T D R F A.
  destruct (deadline_snapshot_delay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k ms L E H T (or_introl D) R F A)
    as (j & after & B & Quiet & Budget & Live & Call).
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact Call).
  exists j,after. split; [lia|exact (conj Quiet (conj Budget (conj Live Call)))].
Qed.

Definition worker_role_request call run ep b k ve rb cfg reaped actors tasks i child forked stop :=
  exists te before after request done identity dispatch,
    let parent := Some (root_pid call) in let a := Znth i actors in let cont := MainForkReturn.worker_cont k ve te in
    (forked < request < done)%nat /\ (done <= identity < dispatch)%nat /\ (dispatch < stop)%nat /\
    spawn_registers te rb cfg reaped i /\ worker_snapshot ep b rb cfg actors tasks before /\
    at_control child parent ep b (m_dry before) (at_startup_delay cont rb cfg i (start a)) (at_state run request) /\
    WorkerDelay.ns_ms (start a) <= run_time run done - run_time run request /\
    worker_snapshot ep b rb cfg actors tasks after /\ worker_fields cfg i a (m_dry after) /\
    at_control child parent ep b (m_dry after) (Returnstate (Vint Int.zero) (startup_cont cont rb cfg i (start a))) (at_state run done) /\
    no_commit run child (S forked) dispatch /\ action_at run identity = Some (KernelEvent (ProcessAction child CStep)) /\
    at_control child parent ep b (m_dry after) (at_role_call cont rb cfg i (start a) child (role a)) (at_state run dispatch).

Theorem reaped_worker_calls_role points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 -> bounded_delay (ConfigActors.actor_delay (Znth i actors)) ->
  startup_request call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  worker_role_request call run ep b k ve rb cfg reaped actors tasks i child forked stop.
Proof.
  intros Linked Exec Healthy Cfg Range Count [Delay Work]
    (te & jm & body & request & Times & Limit & Regs & Snapshot & _ & _ & _ & Early & Request) Reap.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  set (cont := MainForkReturn.worker_cont k ve te).
  set (ms := start (Znth i actors)).
  destruct (worker_snapshot_delay _ _ _ _ request stop _ _ _ _ _ _ _ _ _ (startup_cont cont rb cfg i ms) ms
    Linked Exec Healthy ltac:(lia) End Delay Snapshot Request) as (done & after & Order & Quiet & Budget & Saved & Return).
  pose proof (worker_snapshot_fields _ _ _ _ _ _ _ i Saved Range Count Delay) as Fields.
  destruct (bounded_worker_dispatch _ _ _ _ done stop _ _ _ _ _ cont rb cfg i (Znth i actors)
    Linked Exec Healthy ltac:(lia) End Cfg Fields Return) as (j & t & Later & Bound & Action & Late & Call).
  pose proof (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Early) (quiet_join _ _ _ _ _ Quiet (quiet_private _ _ _ _ Late))) as Span.
  exists te, jm, after, request, done, j, t. cbn zeta.
  refine (conj _ (conj Later (conj Bound (conj Regs (conj Snapshot (conj Request (conj Budget
    (conj Saved (conj Fields (conj Return (conj Span (conj Action Call)))))))))))). lia.
Qed.

Theorem fair_valid_input_worker_role points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists forked stop ep b k ve rb cfg reaped actors tasks ids i child,
    let index := Z.of_nat i in
    nth_error ids i = Some child /\ Zlength ids = Zlength actors /\ NoDup ids /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ 0 <= index < Zlength actors /\ 4 <= Zlength actors <= 32 /\
    bounded_delay (ConfigActors.actor_delay (Znth index actors)) /\
    worker_launch call run ep b k ve rb cfg reaped actors tasks index child forked /\
    worker_role_request call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_worker_delay _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (forked & stop & ep & b & k & ve & rb & cfg & reaped & actors & tasks & ids & i & child & At & Size &
        Distinct & Prefix & Cfg & Index & Bounds & Delay & Launch & Request & Reap).
  exists forked, stop, ep, b, k, ve, rb, cfg, reaped, actors, tasks, ids, i, child. cbn zeta.
  refine (conj At (conj Size (conj Distinct (conj Prefix (conj Cfg (conj Index (conj Bounds _))))))).
  refine (conj Delay (conj Launch (conj _ Reap))).
  eapply reaped_worker_calls_role; [exact Linked|exact Exec|exact Healthy|exact Cfg|exact Index|exact (proj2 Bounds)|
    exact Delay|exact Request|exact Reap].
Qed.
