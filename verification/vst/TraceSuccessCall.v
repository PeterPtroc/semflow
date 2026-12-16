From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import KernelCalls KernelOracle ProcessCore ProcessSleep ProcessWritev SysV TraceRecordProof.
From SemFlow Require Ipc IpcApply IpcMutexComposition KernelCallComposition ProcessLinuxFile ProgramLink
  ScalarStore SemopMemory TraceAtomic TraceCall TraceClight TraceEvent TraceLockedEntry TraceLockComposition TraceLockedSuccess
  TraceMutex TraceRecordWrite WaitOracle WritevMemory.

Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

(* The caller can take the successful lock reply when the protocol mutex
   is idle. The scheduler reads the actual private sembuf. *)
Theorem scheduled_trace_lock_commit_enabled {Job} program w now sleeps out self p caller sid b te jm view F
    (state : @Protocol.State Job) :
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (IpcMutexComposition.mutex_request caller false sid b te (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (Ipc.batch_at Tsh lock_batch (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid None w state -> Protocol.mutex (Protocol.permits state) = 1 ->
  exists after,
    ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
      (FileTimedEvent (ProcessAction self (SemopEnded lock_batch Committed))) after.
Proof.
  intros Linked Idle Found At Mapped Current Owned [Live _] Available.
  pose proof (SemopMemory.production_semop_batches_fit Protocol.A 1 ltac:(lia)) as Bounds.
  rewrite Forall_forall in Bounds.
  destruct (Bounds lock_batch ltac:(simpl; auto)) as (_ & Deltas).
  pose proof (SemopMemory.read_owned_semop_batch jm Tsh lock_batch b Ptrofs.zero F
    readable_share_top Deltas Owned) as Read.
  cbn [TraceMutex.trace_permits] in Live.
  set (before := Protocol.permits state) in *.
  set (after := sem_set before Mutex 0).
  assert (Commit : semop_finish lock_batch before (adjustment w self) Committed after
    (undo_batch lock_batch (adjustment w self))).
  { apply BatchCommit. unfold after. destruct before. cbn in Available. subst. reflexivity. }
  assert (Import : import_shared (mapping w) (m_dry jm) = Some (m_dry jm)) by now rewrite Mapped.
  pose proof (shared_snapshot_round_trip _ _ _ Import) as Export.
  eexists. apply ScheduledTimed. apply ScheduleOrdinary; [exact Idle |].
  apply ProcessLinuxFile.stock_fragment_is_linux_fragment. exists program. split; [exact Linked |].
  eapply Scheduled with (p := p) (original := IpcMutexComposition.mutex_request caller false sid b te (m_dry jm))
    (synchronized := m_dry jm).
  - exact Found.
  - exact At.
  - exact Import.
  - cbn [IpcMutexComposition.mutex_request IpcApply.at_apply_semop with_mem].
    eapply ReduceSemop with (err := 0).
    + change (1 <= 1 <= 3). lia.
    + exact Read.
    + exact Live.
    + exact Commit.
    + reflexivity.
  - exact Export.
Qed.

#[local] Existing Instance TraceRecordProof.CompSpecs.

(* The two semop events delimit the critical section of the actual C call.
   The waitpid half of the external history is carried through both replies. *)
Theorem scheduled_trace_event_success {Job} program w now sleeps out self p k run ab ao b i dash j
    pid ev result typ na nb sid jm view e waits semops F (state : @Protocol.State Job) :
  let run_ptr := Vptr run Ptrofs.zero in
  let actor := Vptr ab ao in
  let ptr := Vptr b Ptrofs.zero in
  let offset := 792 + i * sizeof t_record in
  let hist := kernel_history waits semops in
  let inputs := fun F' => TraceRecordWrite.trace_record_inputs actor typ b j na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * (TraceEvent.semid_cell sid run_ptr * F')) in
  let slot := record_slot ptr i actor (record_id j (Vptr dash Ptrofs.zero)) pid ev result
    (kind_byte ev (record_kind j typ)) na nb in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (Callstate (Internal TraceCall.trace_fn)
    [run_ptr; vint ev; actor; Vint pid; task_param j; Vint result] k (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b ->
  offset + sizeof t_record <= Z.of_nat (length (shared_bytes view)) ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  is_pointer_or_null (task_param j) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (has_ext hist * (Ipc.errno_at (errno_cell p) e * (trace_count ptr i * (uncommitted ptr i * inputs F))))%logic (m_phi jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) -> oracle_at jm hist ->
  TraceMutex.trace_mutex_refines sid None w state -> Protocol.mutex (Protocol.permits state) = 1 ->
  Protocol.mutex (adjustment w self) = 0 ->
  exists lock_req lock_reply unlock_req unlock_reply locked_values locked_adj values adj final new_view,
    let hist' := kernel_history waits (attempt sid unlock_batch 0 e :: attempt sid lock_batch 0 e :: semops) in
    let base := after_semop (replace_mapping (after_semop w self sid locked_values locked_adj) new_view) self sid values adj in
    let endpoint := update_life base self p (Running (Returnstate (vint 0) (call_cont k) (m_dry final))) in
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out) lock_req /\
    ProcessLinuxFile.linux_file_step lock_req (FileTimedEvent (ProcessAction self (SemopEnded lock_batch Committed))) lock_reply /\
    ProcessLinuxFile.linux_file_c_steps self lock_reply unlock_req /\
    ProcessLinuxFile.linux_file_step unlock_req (FileTimedEvent (ProcessAction self (SemopEnded unlock_batch Committed))) unlock_reply /\
    ProcessLinuxFile.linux_file_c_steps self unlock_reply (file_host (timed_host endpoint now sleeps) out) /\
    TraceMutex.trace_mutex_refines sid None endpoint state /\ Protocol.mutex (adjustment endpoint self) = 0 /\
    import_shared (Some new_view) (m_dry final) = Some (m_dry final) /\
    shared_block new_view = b /\ length (shared_bytes new_view) = length (shared_bytes view) /\
    oracle_at final hist' /\
    (has_ext hist' * (Ipc.errno_at (errno_cell p) e * (trace_count ptr (i+1) * (slot * inputs F))))%logic (m_phi final) /\
    forall reader synced,
      import_shared (Some new_view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (i+1)) /\
      Mem.loadbytes synced b offset (sizeof t_record) = Mem.loadbytes (m_dry final) b offset (sizeof t_record).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Block Fit Dash IdPtr Task Space Ev Na Nb Synced Owned
    ErrnoPrivate Oracle Free Available Undo.
  set (run_ptr := Vptr run Ptrofs.zero) in *.
  set (actor := Vptr ab ao) in *.
  set (ptr := Vptr b Ptrofs.zero) in *.
  set (hist := kernel_history waits semops) in *.
  set (keep := (trace_count ptr i * (uncommitted ptr i * TraceRecordWrite.trace_record_inputs actor typ b j na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * F)))%logic) in *.
  set (lock_frame := (has_ext hist * (Ipc.errno_at (errno_cell p) e * keep))%logic).
  assert (CallOwn : (TraceEvent.semid_cell sid run_ptr * lock_frame)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned].
    unfold lock_frame, keep, TraceRecordWrite.trace_record_inputs, TraceRecordWrite.occupancy_inputs. cancel. }
  assert (Live : Mem.valid_block (m_dry jm) (shared_block view)).
  { rewrite Block.
    assert (CountOwn : (trace_count ptr i * TT)%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact CallOwn]. unfold lock_frame, keep. cancel.
      apply (@TT_right mpred Nveric). }
    pose proof (ScalarStore.load_owned_scalar jm tuint Mint32 (Vptr b TraceAtomic.trace_count_offset) (vint i) TT
      (vint i) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate)
      (TraceAtomic.owned_count_scalar _ _ _ _ CountOwn)) as Load.
    eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies.
    - eapply Mem.load_valid_access. exact Load.
    - constructor. }
  destruct (TraceLockComposition.scheduled_trace_event_reaches_lock_request program w now sleeps out self p k jm view
    run (vint ev) actor (Vint pid) (task_param j) (Vint result) sid lock_frame
    Linked Idle Found At Mapped Live Synced CallOwn)
    as (stack & ready & Prepare & Operands & Private & Current & Ghost & Resources).
  set (caller := TraceCall.trace_lock_cont k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid) in *.
  set (te := IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 1) in *.
  set (request := IpcMutexComposition.mutex_request caller false sid stack te (m_dry ready)) in *.
  set (req_host := update_life w self p (Running request)) in *.
  set (requester := process (parent_pid p) (errno_cell p) (Running request)).
  assert (Here : PTree.get self (processes req_host) = Some requester) by apply PTree.gss.
  destruct (scheduled_trace_lock_commit_enabled program req_host now sleeps out self requester caller sid stack te ready view _
    state Linked Idle Here eq_refl Mapped Current Resources Free Available) as (lock_reply & Lock).
  set (lock_keep := (TraceEvent.semid_cell sid run_ptr * keep)%logic).
  assert (CommitOwn : (has_ext hist * KernelCallComposition.semop_cells Tsh lock_batch (Vptr stack Ptrofs.zero)
    (errno_cell requester) e lock_keep)%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact Resources].
    unfold requester, lock_keep, lock_frame, KernelCallComposition.semop_cells. cbn [errno_cell]. subst run_ptr. cancel. }
  assert (ReadyOracle : oracle_at ready hist) by (unfold oracle_at; now rewrite Ghost).
  destruct (TraceLockComposition.scheduled_trace_lock_commits program req_host now sleeps out self requester k run_ptr
    (Int.repr ev) actor pid (task_param j) result sid stack te (m_dry ready) ready view e waits semops lock_keep lock_reply state
    Linked Idle Here eq_refl Operands I I Task Mapped Private Current ErrnoPrivate ReadyOracle CommitOwn Free ltac:(lia) Undo Lock)
    as (locked_values & locked_adj & locked & Resume & Held & SyncedLocked & LockedOracle & LockedOwn).
  set (locked_hist := kernel_history waits (attempt sid lock_batch 0 e :: semops)) in *.
  set (locked_base := after_semop w self sid locked_values locked_adj) in *.
  set (locked_pc := TraceCall.after_trace_lock k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid true (m_dry locked)) in *.
  set (locked_host := update_life locked_base self p (Running locked_pc)).
  set (locker := process (parent_pid p) (errno_cell p) (Running locked_pc)).
  assert (Simplify : update_life (after_semop req_host self sid locked_values locked_adj) self requester (Running locked_pc) = locked_host).
  { unfold locked_host, locked_base, requester, req_host, update_life, after_semop, replace_processes. cbn.
    now rewrite PTree.set2. }
  change (ProcessLinuxFile.linux_file_c_steps self lock_reply
    (file_host (timed_host (update_life (after_semop req_host self sid locked_values locked_adj) self requester (Running locked_pc)) now sleeps) out)) in Resume.
  change (TraceMutex.trace_mutex_refines sid (Some self)
    (update_life (after_semop req_host self sid locked_values locked_adj) self requester (Running locked_pc)) state) in Held.
  rewrite Simplify in Resume, Held.
  assert (LockedHere : PTree.get self (processes locked_host) = Some locker) by apply PTree.gss.
  assert (RecordOwn : (trace_count ptr i * (uncommitted ptr i * TraceRecordWrite.trace_record_inputs actor typ b j na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * (TraceEvent.semid_cell sid run_ptr *
      (has_ext locked_hist * (Ipc.errno_at (errno_cell locker) e * F))))))%logic (m_phi locked)).
  { eapply WritevMemory.use_derives; [|exact LockedOwn].
    unfold lock_keep, keep, requester, locker, TraceRecordWrite.trace_record_inputs, TraceRecordWrite.occupancy_inputs.
    cbn [errno_cell]. cancel. }
  destruct (TraceLockedSuccess.scheduled_trace_success_from_lock program locked_host now sleeps out self locker k run ab ao b i dash j
    pid ev result typ na nb sid locked view e waits (attempt sid lock_batch 0 e :: semops) F state
    Linked Idle LockedHere eq_refl Mapped Block Fit Dash IdPtr Space Ev Na Nb SyncedLocked RecordOwn ErrnoPrivate LockedOracle Held)
    as (unlock_req & unlock_reply & values & adj & final & new_view & Body & Unlock & Finish & Released & NoUndo &
      SyncedFinal & NewBlock & Size & FinalOracle & FinalOwn & Visible).
  assert (SimplifyReturn : forall next,
    update_life (after_semop (replace_mapping locked_host new_view) self sid values adj) self locker next =
    update_life (after_semop (replace_mapping locked_base new_view) self sid values adj) self p next).
  { intro next. unfold locker, locked_host, update_life, after_semop, replace_mapping, replace_processes. cbn.
    now rewrite PTree.set2. }
  cbn zeta in Finish, Released, NoUndo.
  rewrite SimplifyReturn in Finish, Released, NoUndo.
  exists (file_host (timed_host req_host now sleeps) out), lock_reply, unlock_req, unlock_reply,
    locked_values, locked_adj, values, adj, final, new_view.
  split; [exact Prepare |]. split; [exact Lock |].
  split.
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption. }
  exact (conj Unlock (conj Finish (conj Released (conj NoUndo (conj SyncedFinal (conj NewBlock
    (conj Size (conj FinalOracle (conj FinalOwn Visible))))))))).
Qed.
