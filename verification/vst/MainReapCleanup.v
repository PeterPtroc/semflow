From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainCleanupEntry MainCleanupTrace MainIpcReturn MainReapFinish ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require IpcMutexComposition MainChildCounts MainChildEntry MainClose MainWait ProcessLinuxFile ProgramLink
  TraceEvent TraceLockedEntry WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition reaped_main_frame run b sid (F : mpred) :=
  (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) *
    (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b * F))%logic.

Theorem scheduled_main_reap_finish_enters_trace_write program w now sleeps out pid p k le te run reaped b cap sid fd
    children producers status child_regs ids counts code old jm view values F :
  let caller := children_cont k le te b cap sid in
  let keep := reaped_main_frame run b sid F in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_reap_finish caller children producers status child_regs (m_dry jm)) ->
  child_regs ! _all_reaped = Some (Vptr reaped Ptrofs.zero) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _all_reaped = Some (reaped, tbool) ->
  le ! MainCleanupEntry.remove_symbol = None -> le ! MainCleanupTrace.trace_write_symbol = None ->
  (cleanup_regs k le te b cap sid) ! _output_fd = Some (Vint fd) -> sid <> Int.mone ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  children <> shared_block view -> producers <> shared_block view -> status <> shared_block view -> reaped <> shared_block view ->
  semaphore_set w = Some (sid, values) ->
  app_pred (reaped_flag reaped old * (MainChildEntry.pid_table children ids *
    (MainChildCounts.producers_at producers counts * (data_at Tsh tint code (Vptr status Ptrofs.zero) * keep))))%logic (m_phi jm) ->
  exists request reply final,
    let next := at_main_trace_write k le te b cap sid fd (m_dry final) in
    let endpoint := update_life (replace_set w None) pid p (Running next) in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out) request /\
    ProcessLinuxFile.linux_file_step request (FileTimedEvent (ProcessAction pid SemaphoreRemoved)) reply /\
    ProcessLinuxFile.linux_file_c_steps pid reply (file_host (timed_host endpoint now sleeps) out) /\
    mapping endpoint = Some view /\ semaphore_set endpoint = None /\ adjustments endpoint = PTree.empty Protocol.Semaphores /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\ Mem.nextblock (m_dry final) = Mem.nextblock (m_dry jm) /\
    app_pred (reaped_flag reaped true * keep)%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Found At Loaded Run Reaped RemoveGlobal TraceGlobal Descriptor ValidSid Mapped Current
    PrivateChildren PrivateProducers PrivateStatus PrivateFlag SetAt Own.
  set (caller := children_cont k le te b cap sid) in *.
  set (keep := reaped_main_frame run b sid F) in *.
  destruct (scheduled_run_children_returns_success program w now sleeps out pid p caller children producers status reaped child_regs
    jm view ids counts code old keep Linked Idle I Found At Loaded Mapped PrivateChildren PrivateProducers PrivateStatus PrivateFlag
    Current Own) as (final & ChildPath & Synced & Ghost & Blocks & ReturnedOwn).
  set (ret := Returnstate (Vint Int.zero) caller (m_dry final)).
  set (w_return := update_life w pid p (Running ret)).
  set (p_return := process (parent_pid p) (errno_cell p) (Running ret)).
  assert (RemoveOwn : app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) *
    (reaped_flag reaped true * (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b * F)))%logic (m_phi final)).
  { eapply WritevMemory.use_derives; [|exact ReturnedOwn]. unfold keep, reaped_main_frame. cancel. }
  destruct (scheduled_main_removes_semaphores_after_children program w_return now sleeps out pid p_return k le te run b cap sid
    final view _ values Linked Idle Run RemoveGlobal ValidSid (PTree.gss _ _ _) eq_refl Mapped Synced RemoveOwn SetAt)
    as (request & reply & Prepare & Remove & Body & Gone & Undo).
  set (middle := main_after_remove k le te b cap sid (m_dry final)) in *.
  set (base := replace_set w None) in *.
  set (w_middle := update_life base pid p (Running middle)).
  set (p_middle := process (parent_pid p) (errno_cell p) (Running middle)).
  assert (Simplify : update_life (replace_set w_return None) pid p_return (Running middle) = w_middle).
  { unfold w_middle, base, w_return, p_return, update_life, replace_set, replace_processes. cbn. now rewrite PTree.set2. }
  cbn zeta in Body. fold middle in Body. rewrite Simplify in Body.
  assert (TraceOwn : app_pred (reaped_flag reaped true * (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b *
    (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F)))%logic (m_phi final)).
  { eapply WritevMemory.use_derives; [|exact ReturnedOwn]. unfold keep, reaped_main_frame. cancel. }
  pose proof (linked_main_writes_trace_after_reaping program k le te run reaped b cap sid fd final _
    Linked Run Reaped TraceGlobal Descriptor TraceOwn) as Trace.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Trace Synced) as TraceView.
  pose proof (IpcMutexComposition.schedule_in_view program pid w_middle p_middle _ _ view now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped TraceView) as Tail.
  unfold w_middle, p_middle, update_life, replace_processes in Tail. cbn in Tail. rewrite PTree.set2 in Tail.
  exists request, reply, final. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact ChildPath | exact Prepare].
  - split; [exact Remove |]. split.
    + apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Body | exact Tail].
    + exact (conj Mapped (conj eq_refl (conj eq_refl (conj Synced (conj Ghost (conj Blocks ReturnedOwn)))))).
Qed.
