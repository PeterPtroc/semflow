From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionExecution ProductionProducerBegin ProductionProducerBuffer
  ProductionProducerHistory ProductionProducerLoop ProductionProducerPlan ProductionProducerPublish ProductionProducerRequest
  ProductionProducerScan ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSpawn ProductionTaskLoads
  ProductionTraceAcquire ProductionTraceCall ProductionTraceUnlock ProductionWorkerBound ProductionWorkerDispatch
  ProductionWorkerRole SysV WorkerClight.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask ConfigTaskRefinement Input IpcMutexEntry
  MainForkReturn Observation ProductionComposition ProductionDiagnostics ProgramLink TraceCall TraceLockedEntry WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero) (only parsing).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)) (only parsing).
Local Notation start := WorkerActorResources.actor_start.

(* Both records execute the same trace_locked function. The caller owns
   the mutex through the lock batch for REQ_PUT and the reservation for PUT. *)
Definition producer_record run stop pid parent ep b rb cfg i actors tasks conf records
    (row : nat -> Observation.Milestone -> Prop) :=
  forall t base j job k sid index lock read (put : bool),
    0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    job = Znth j (Input.tasks records) -> assigned_index (Input.pa_count conf) job = i ->
    lane (Znth i actors) = Input.task_kind job -> is_call_cont k ->
    (lock < read < t)%nat -> (t < stop)%nat ->
    batch_event run lock pid sid (if put then begin_put_batch (Input.task_kind job) else lock_batch) Committed ->
    count_read run read pid b (m_dry base) index -> role_snapshot ep b rb cfg actors tasks None base ->
    TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_guard k (ptr rb)
      (Vint (if put then Int.one else Int.zero)) (actor_at cfg i) (pid_result pid) (task_pointer cfg j) (Vint Int.zero) b index)
      (at_state run t) ->
    exists event u after, (t <= event < u)%nat /\ (u < stop)%nat /\
      (if put then exists na nb, row event (Observation.Enqueue job na nb) else row event (Observation.RequestPut job)) /\
      role_snapshot ep b rb cfg actors tasks None after /\ TraceCall.semid_load rb sid (m_dry after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run u).

Definition producer_buffer run stop pid parent ep b rb cfg i actors tasks conf records :=
  forall t base j job k te sid begin,
    0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    job = Znth j (Input.tasks records) -> assigned_index (Input.pa_count conf) job = i ->
    lane (Znth i actors) = Input.task_kind job -> (begin < t < stop)%nat ->
    batch_event run begin pid sid (begin_put_batch (Input.task_kind job)) Committed ->
    role_snapshot ep b rb cfg actors tasks None base -> TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg j) (at_state run t) ->
    exists u after, (t < u < stop)%nat /\ role_snapshot ep b rb cfg actors tasks None after /\
      TraceCall.semid_load rb sid (m_dry after) /\
      at_control pid parent ep b (m_dry after) (Returnstate Vundef (buffer_cont k te)) (at_state run u).

Theorem shared_calls_put_segment points program call run stop pid parent ep b k rb cfg i actors tasks accepted conf records row :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  producer_record run stop pid parent ep b rb cfg i actors tasks conf records row ->
  producer_buffer run stop pid parent ep b rb cfg i actors tasks conf records ->
  put_segment run stop pid parent ep b k rb cfg i actors tasks conf records row.
Proof.
  intros Linked Exec Healthy End Cfg Index Size Prefix Record Buffer.
  apply (put_segment_after_log _ _ _ _ _ _ _ _ _ k _ _ _ _ _ _ _ _ _ Linked Exec Healthy End Cfg Index Size Prefix).
  intros t base j job te prev sid index lock read J Match Job Owner Lane Regs Task Times Limit Lock Read Snapshot Load At.
  set (who := Int.repr (Z.pos pid)).
  destruct (Record t base j job (locked_cont (put_cont k te) rb Int.zero (actor_at cfg i) who (task_pointer cfg j) Int.zero sid)
    sid index lock read false J Match Job Owner Lane I Times Limit Lock Read Snapshot Load At)
    as (request & u & recorded & R & U & Req & Held & Semid & Logged).
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ true Held eq_refl)
    as (eb & eo & saved & F & -> & Err & Frame & Own & Back).
  assert (saved = sid) as -> by (pose proof (proj2 (proj2 Frame recorded Own)); unfold TraceCall.semid_load in *; congruence).
  destruct (bounded_trace_unlock _ _ _ _ u stop pid parent eb eo b recorded (put_cont k te) rb (Vint Int.zero)
    (actor_at cfg i) (Vint who) (task_pointer cfg j) (Vint Int.zero) sid F Linked Exec Healthy ltac:(lia) End
    (proj1 Held) I Err Frame Own Logged) as (unlock & v & released & Unlock & V & _ & _ & _ & Valid & Res & Returned).
  destruct (bounded_producer_begin _ _ _ _ v stop pid parent _ b released k te rb cfg i j prev actors tasks sid
    Linked Exec Healthy ltac:(lia) End Cfg Index Size Regs Task (Back released Valid Res) (proj2 (proj2 Frame released Res)) Returned)
    as (begin & w & tmp & ready & Begin & W & Reserved & _ & _ & Cursor & Pointer & Fresh & Sid & Begun).
  rewrite Lane in Reserved.
  destruct (bounded_buffer_call _ _ _ _ w stop pid parent _ b ready k tmp rb cfg i j prev actors tasks
    Linked Exec Healthy ltac:(lia) End Fresh Cursor Pointer Begun) as (x & out & X & _ & Saved & Ptr & Enter).
  destruct (Buffer x ready j job k out sid begin J Match Job Owner Lane ltac:(lia) Reserved Fresh Sid Enter)
    as (y & filled & Y & Next & Keep & Copied).
  destruct (bounded_put_count _ _ _ _ y stop pid parent _ b filled k out rb cfg i j prev actors tasks
    Linked Exec Healthy ltac:(lia) End Next Saved Ptr Copied) as (load & z & idx & Order & Z & Loaded & Guard).
  destruct (Record z filled j job (put_logged_cont k out) sid idx begin load true J Match Job Owner Lane I
    ltac:(lia) Z Reserved Loaded Next Keep Guard) as (put & finish & after & Put & Limit' & (na & nb & Row) & Last & Id & Return).
  exists request, begin, put, na, nb, finish, out, after. split; [lia|]. split; [lia|].
  exact (conj Limit' (conj Req (conj Reserved (conj Row (conj Saved (conj Last (conj Id Return))))))).
Qed.

Theorem shared_calls_producer_history points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records row :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> WorkerActorResources.actor_is_producer (Znth i actors) = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  (plan_for records (Znth i actors) <> [] ->
    producer_record run stop child (Some (root_pid call)) ep b rb cfg i actors tasks conf records row /\
    producer_buffer run stop child (Some (root_pid call)) ep b rb cfg i actors tasks conf records) ->
  finished_producer call run ep records (Znth i actors) child forked stop row.
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Producer Launch Before Reap Shared.
  eapply launched_producer_history; [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|exact Cfg|
    exact Text|exact Index|exact Size|exact Producer|exact Launch|exact Before|exact Reap|].
  intros Nonempty te Regs. destruct (Shared Nonempty) as (Record & Buffer).
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  eapply shared_calls_put_segment; eassumption.
Qed.
