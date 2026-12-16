From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionExecution ProductionParent
  ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSpawn ProductionTraceAcquire ProductionTraceCall
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerStartup SysV.
From SemFlow Require ConfigActors ConfigReadPrefix Input IpcMutexEntry MainForkReturn ProductionComposition
  ProductionDiagnostics ProductionWorkerEntry ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation role := WorkerActorResources.actor_is_producer.

Definition request_guard k rb cfg i a pid x sid b := logged_guard (request_cont k rb cfg i a pid x)
  rb (Int.repr 2) (actor_at cfg i) (Int.repr (Z.pos pid)) nullval Int.zero sid b.

Definition request_acquired run n stop pid parent ep b k rb cfg i a x actors tasks :=
  exists sid j u t after index, (n < j < u)%nat /\ (u < t < stop)%nat /\
    batch_event run j pid sid (IpcMutexEntry.mutex_batch false) Committed /\ count_read run u pid b (m_dry after) index /\
    role_snapshot ep b rb cfg actors tasks (Some x) after /\
    at_control pid parent ep b (m_dry after) (request_guard k rb cfg i a pid x sid b index) (at_state run t).

Theorem bounded_consumer_request points program call run n stop pid parent ep b base k rb cfg i a x actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg i a pid x) (at_state run n) ->
  request_acquired run n stop pid parent ep b k rb cfg i a x actors tasks.
Proof.
  intros Linked Exec Healthy Time End Slot Snapshot At.
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ false Snapshot (conj eq_refl Slot))
    as (eb & eo & sid & P & -> & Err & Frame & Own & Back).
  destruct (bounded_trace_guard _ _ _ _ n stop pid parent eb eo b base (request_cont k rb cfg i a pid x)
    rb (Int.repr 2) (actor_at cfg i) (Int.repr (Z.pos pid)) nullval Int.zero sid P
    Linked Exec Healthy Time End (proj1 Snapshot) Err I eq_refl Frame Own At)
    as (j & u & t & after & index & J & U & Event & Load & Live & Updated & Guard).
  exists sid, j, u, t, after, index. exact (conj J (conj U (conj Event (conj Load (conj (Back after Live Updated) Guard))))).
Qed.

Definition worker_first_request call run ep b k ve rb cfg reaped actors tasks i child forked stop :=
  exists te stack slot n,
    let parent := Some (root_pid call) in let a := Znth i actors in let cont := MainForkReturn.worker_cont k ve te in
    (forked < n < stop)%nat /\ spawn_registers te rb cfg reaped i /\ role_slot b (role a) slot /\
    role_snapshot ep b rb cfg actors tasks slot stack /\ role_fields cfg i a (m_dry stack) /\
    at_control child parent ep b (m_dry stack) (role_head cont rb cfg i a child slot) (at_state run n) /\
    match slot with
    | Some x => request_acquired run n stop child parent ep b cont rb cfg i a x actors tasks
    | None => True
    end.

Theorem reaped_worker_first_request points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  reached_role_head call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  worker_first_request call run ep b k ve rb cfg reaped actors tasks i child forked stop.
Proof.
  intros Linked Exec Healthy (te & stack & slot & j & n & Order & Limit & Regs & Kind & _ & Snapshot & Fields & _ & At) Reap.
  exists te, stack, slot, n. cbn zeta. split; [lia|].
  refine (conj Regs (conj Kind (conj Snapshot (conj Fields (conj At _))))).
  destruct slot as [x|]; [|exact I].
  exact (bounded_consumer_request _ _ _ _ n stop _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia)
    (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) (proj2 Kind) Snapshot At).
Qed.

Theorem fair_valid_input_first_request points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists forked stop ep b k ve rb cfg reaped actors tasks ids i child,
    let index := Z.of_nat i in
    nth_error ids i = Some child /\ Zlength ids = Zlength actors /\ NoDup ids /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ 0 <= index < Zlength actors /\ 4 <= Zlength actors <= 32 /\
    ProductionWorkerEntry.bounded_delay (ConfigActors.actor_delay (Znth index actors)) /\
    worker_launch call run ep b k ve rb cfg reaped actors tasks index child forked /\
    worker_role_request call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    worker_first_request call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_role_head _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (forked & stop & ep & b & k & ve & rb & cfg & reaped & actors & tasks & ids & i & child & At & Size &
        Distinct & Prefix & Cfg & Index & Bounds & Delay & Launch & Request & Head & Reap).
  exists forked, stop, ep, b, k, ve, rb, cfg, reaped, actors, tasks, ids, i, child. cbn zeta.
  refine (conj At (conj Size (conj Distinct (conj Prefix (conj Cfg (conj Index (conj Bounds _))))))).
  refine (conj Delay (conj Launch (conj Request (conj _ Reap)))).
  eapply reaped_worker_first_request; eassumption.
Qed.
