From Coq Require Import Relation_Operators.
From Coq Require Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import IpcMutexEntry IpcMutexComposition KernelCalls KernelOracle ProcessCore ProcessSleep ProcessWritev SysV.
From SemFlow Require Ipc IpcApply KernelCallComposition MmapGuard ProcessLinuxFile ProgramLink TraceCall TraceEvent TraceMutex WaitOracle WritevMemory.

Local Open Scope logic.

Local Definition process_host f := timed_process_host (file_timed_host f).

Local Lemma file_process_step start pid event finish :
  ProcessLinuxFile.linux_file_step start (FileTimedEvent (ProcessAction pid event)) finish ->
  production_fragment_step MmapGuard.linux_step (process_host start) pid event (process_host finish).
Proof.
  inversion 1 as [before after out op Timed |]; subst.
  inversion Timed; subst. eassumption.
Qed.

Local Lemma c_path_preserves_trace_mutex {Job} start pid finish sid held (state : @Protocol.State Job) :
  ProcessLinuxFile.linux_file_c_steps pid start finish ->
  TraceMutex.trace_mutex_refines sid held (process_host start) state ->
  TraceMutex.trace_mutex_refines sid held (process_host finish) state.
Proof.
  induction 1 as [w | w next w' Step Tail IH]; intro Refines; [exact Refines |].
  apply IH. eapply TraceMutex.trace_mutex_c_step; [exact Refines | exact (file_process_step _ _ _ _ Step)].
Qed.

Theorem scheduled_trace_event_reaches_lock_request program w now sleeps out self p k jm view run ev actor pid task code sid F :
  let ptr := Vptr run Ptrofs.zero in
  let klock := TraceCall.trace_lock_cont k ptr ev actor pid task code sid in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (Callstate (Internal TraceCall.trace_fn) [ptr; ev; actor; pid; task; code] k (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (TraceEvent.semid_cell sid ptr * F)%logic (m_phi jm) ->
  exists b final,
    let te := IpcApply.apply_temps sid (Vptr b Ptrofs.zero) 1 in
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w self p (Running (mutex_request klock false sid b te (m_dry final)))) now sleeps) out) /\
    IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 1 /\
    b <> shared_block view /\ import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (Ipc.batch_at Tsh lock_batch (Vptr b Ptrofs.zero) * (TraceEvent.semid_cell sid ptr * F))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Found At Map Live Sync Frame.
  pose proof (TraceCall.scheduled_trace_event_calls_ipc_lock program w self p k jm run ev actor pid task code sid F
    now sleeps out Linked Idle Found At ltac:(now rewrite Map) Frame) as Prefix.
  set (klock := TraceCall.trace_lock_cont k (Vptr run Ptrofs.zero) ev actor pid task code sid) in *.
  set (at_lock := at_mutex klock false sid (m_dry jm)).
  set (proc := process (parent_pid p) (errno_cell p) (Running at_lock)).
  set (mid := update_life w self p (Running at_lock)).
  change (ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
    (file_host (timed_host mid now sleeps) out)) in Prefix.
  destruct (scheduled_mutex_reaches_semop program mid now sleeps out self proc klock false sid jm view _
    Linked Idle (PTree.gss _ _ _) eq_refl Map Live Sync Frame) as (b & final & Path & Params & Private & Current & Ghost & Own).
  exists b, final. split; [|exact (conj Params (conj Private (conj Current (conj Ghost Own))))].
  unfold mid, proc, update_life, replace_processes in Path. cbn in Path. rewrite PTree.set2 in Path.
  apply Operators_Properties.clos_rt_rt1n. eapply rt_trans;
    apply Operators_Properties.clos_rt1n_rt; eassumption.
Qed.

(* The same successful semop step supplies the abstract mutex transition
   and the C return. Follow it through the wrapper's private stack release
   and branch to trace_locked. No record has been published at this point. *)
Theorem scheduled_trace_lock_commits {Job} program w now sleeps out self p k run ev actor pid task code
    sid b te archived jm view e waits semops F after (state : @Protocol.State Job) :
  let klock := TraceCall.trace_lock_cont k run (Vint ev) actor (Vint pid) task (Vint code) sid in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p -> life p = Running (mutex_request klock false sid b te archived) ->
  IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 1 ->
  isptr run -> isptr actor -> is_pointer_or_null task ->
  mapping w = Some view -> b <> shared_block view -> import_shared (Some view) archived = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) *
    KernelCallComposition.semop_cells Tsh lock_batch (Vptr b Ptrofs.zero) (errno_cell p) e F)%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid None w state -> Protocol.mutex (Protocol.permits state) <= 1 ->
  Protocol.mutex (adjustment w self) = 0 ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self (SemopEnded lock_batch Committed))) after ->
  exists values adj final,
    let hist := kernel_history waits (attempt sid lock_batch 0 e :: semops) in
    let next := TraceCall.after_trace_lock k run (Vint ev) actor (Vint pid) task (Vint code) sid true (m_dry final) in
    let endpoint := update_life (after_semop w self sid values adj) self p (Running next) in
    ProcessLinuxFile.linux_file_c_steps self after (file_host (timed_host endpoint now sleeps) out) /\
    TraceMutex.trace_mutex_refines sid (Some self) endpoint state /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final hist /\
    app_pred (has_ext hist * (Ipc.errno_at (errno_cell p) e * F))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Found At Params Run Actor Task Map Private Synced ErrnoPrivate Oracle Own Refines Upper Adj Step.
  set (klock := TraceCall.trace_lock_cont k run (Vint ev) actor (Vint pid) task (Vint code) sid) in *.
  destruct (scheduled_mutex_attempt program w now sleeps out self p klock te false sid b archived jm view e waits semops F
    _ after Linked Idle I Found At Params Map Private Synced ErrnoPrivate Oracle Own Step)
    as (result & before & values & undo & raw & final & next & Event & Sid & Effect & Path & Route & Current & Hist & Resources).
  injection Event as <-. cbn [mutex_attempt_outcome] in Route. destruct Route as (-> & _).
  set (base := after_semop w self sid values undo).
  set (from := Returnstate (Vint Int.zero) klock (m_dry final)) in *.
  set (dst := TraceCall.after_trace_lock k run (Vint ev) actor (Vint pid) task (Vint code) sid true (m_dry final)).
  set (proc := process (parent_pid p) (errno_cell p) (Running from)).
  pose proof (TraceCall.linked_trace_lock_routes program k run ev actor pid task code sid true (m_dry final)
    Linked (fun _ => conj Run (conj Actor Task))) as Choice.
  change (ProcessLinuxFile.unchanged_c_steps (globalenv program) from dst) in Choice.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Choice Current) as ViewPath.
  pose proof (schedule_in_view program self (update_life base self p (Running from)) proc from dst view now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl Map ViewPath) as Enter.
  unfold proc, update_life, replace_processes in Enter. cbn in Enter. rewrite PTree.set2 in Enter.
  exists values, undo, final. fold dst base.
  assert (Schedule : ProcessLinuxFile.linux_file_c_steps self after
    (file_host (timed_host (update_life base self p (Running dst)) now sleeps) out)).
  { apply Operators_Properties.clos_rt_rt1n. eapply rt_trans;
      apply Operators_Properties.clos_rt1n_rt; [exact Path | exact Enter]. }
  split; [exact Schedule |]. split.
  - eapply (c_path_preserves_trace_mutex _ _ _ _ _ _ Schedule).
    eapply TraceMutex.trace_mutex_acquire; [exact Refines | exact Upper | exact Adj | exact (file_process_step _ _ _ _ Step)].
  - split; [exact Current |]. split; [exact Hist |].
    eapply WritevMemory.use_derives; [|exact Resources]. cbn [mutex_stack_after mutex_batch SemopOracle.semop_code SemopOracle.semop_error]. cancel.
Qed.
