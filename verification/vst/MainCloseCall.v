From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import KernelCalls KernelOracle MainClose MainCloseEntry MainCloseSuccess MainClosePublishCall
  ProcessCore ProcessSleep ProcessWritev SysV.
From SemFlow Require Ipc IpcApply IpcMutexComposition KernelCallComposition MainCloseFlag ProcessLinuxFile ProgramLink
  TraceEvent TraceLockedEntry TraceMutex TraceSuccessCall WaitOracle WritevMemory.

Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Theorem scheduled_close_type_success {Job} program w now sleeps out pid p k run cfg typ sid b
    pa pb ca cb flag_a flag_b jm view e waits semops F (state : @Protocol.State Job) :
  let lane := lane typ in
  let n := consumer_count lane ca cb in
  let batch := publish_batch lane n in
  let before := sem_set (Protocol.permits state) Mutex 0 in
  let values := sem_set (adjust before (ready_key lane) n) Mutex 1 in
  let hist := kernel_history waits semops in
  let hist' := kernel_history waits (attempt sid batch 0 e :: attempt sid lock_batch 0 e :: semops) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_close_begin k (Vptr run Ptrofs.zero) (Vptr cfg Ptrofs.zero) typ (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) -> oracle_at jm hist ->
  app_pred (close_inputs run cfg b sid pa pb ca cb flag_a flag_b (has_ext hist * (Ipc.errno_at (errno_cell p) e * F)))%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid None w state -> Protocol.mutex (Protocol.permits state) = 1 ->
  Protocol.mutex (adjustment w pid) = 0 -> 1 <= n <= 8 -> in_sem_range (sem_get before (ready_key lane) + n) ->
  exists lock_req lock_reply publish_req publish_reply final view' adj,
    let next := Returnstate (Vint Int.zero) k (m_dry final) in
    let endpoint := update_life (after_semop (replace_mapping w view') pid sid values adj) pid p (Running next) in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out) lock_req /\
    ProcessLinuxFile.linux_file_step lock_req (FileTimedEvent (ProcessAction pid (SemopEnded lock_batch Committed))) lock_reply /\
    ProcessLinuxFile.linux_file_c_steps pid lock_reply publish_req /\
    ProcessLinuxFile.linux_file_step publish_req (FileTimedEvent (ProcessAction pid (SemopEnded batch Committed))) publish_reply /\
    ProcessLinuxFile.linux_file_c_steps pid publish_reply (file_host (timed_host endpoint now sleeps) out) /\
    semaphore_set endpoint = Some (sid, values) /\ Protocol.mutex (adjustment endpoint pid) = 0 /\
    Protocol.mutex values = 1 /\ sem_get values (ready_key lane) = sem_get before (ready_key lane) + n /\
    import_shared (Some view') (m_dry final) = Some (m_dry final) /\
    shared_block view' = b /\ length (shared_bytes view') = length (shared_bytes view) /\ oracle_at final hist' /\
    app_pred (close_inputs run cfg b sid pa pb ca cb (MainCloseFlag.closed_a typ flag_a) (MainCloseFlag.closed_b typ flag_b)
      (has_ext hist' * (Ipc.errno_at (errno_cell p) e * F)))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Caller Found At Mapped Block Valid Sync ErrnoPrivate Oracle Own
    Free Available NoUndo Count Capacity.
  set (run_ptr := Vptr run Ptrofs.zero) in *.
  set (cfg_ptr := Vptr cfg Ptrofs.zero) in *.
  set (hist := kernel_history waits semops) in *.
  set (keep := (flags_at (Vptr b Ptrofs.zero) flag_a flag_b * (TraceLockedEntry.trace_shared_cell run_ptr b *
    (counts_at Tsh cfg_ptr pa pb ca cb * F)))%logic).
  set (semid := TraceEvent.semid_cell sid run_ptr).
  set (frame := (has_ext hist * (Ipc.errno_at (errno_cell p) e * keep))%logic).
  assert (EntryOwn : app_pred (semid * frame)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold semid, frame, keep, close_inputs, run_ptr, cfg_ptr. cancel. }
  destruct (scheduled_close_type_reaches_lock_request program w now sleeps out pid p k jm view run cfg_ptr typ sid frame
    Linked Idle Found At Mapped Valid Sync EntryOwn) as (stack & ready & Prepare & Operands & Private & Current & Ghost & Resources).
  set (caller := close_lock_cont k run_ptr cfg_ptr typ sid) in *.
  set (te := IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 1) in *.
  set (request := IpcMutexComposition.mutex_request caller false sid stack te (m_dry ready)) in *.
  set (req_host := update_life w pid p (Running request)) in *.
  set (requester := process (parent_pid p) (errno_cell p) (Running request)).
  assert (Here : PTree.get pid (processes req_host) = Some requester) by apply PTree.gss.
  destruct (TraceSuccessCall.scheduled_trace_lock_commit_enabled program req_host now sleeps out pid requester caller sid stack te
    ready view _ state Linked Idle Here eq_refl Mapped Current Resources Free Available) as (lock_reply & Lock).
  set (lock_frame := (semid * keep)%logic).
  assert (CommitOwn : app_pred (has_ext hist * KernelCallComposition.semop_cells Tsh lock_batch (Vptr stack Ptrofs.zero)
    (errno_cell requester) e lock_frame)%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact Resources].
    unfold frame, lock_frame, semid, run_ptr, KernelCallComposition.semop_cells. cbn [requester errno_cell]. cancel. }
  assert (ReadyOracle : oracle_at ready hist) by (unfold oracle_at in *; now rewrite Ghost).
  destruct (scheduled_close_type_lock_commits program req_host now sleeps out pid requester k run_ptr cfg_ptr typ sid stack te
    (m_dry ready) ready view e waits semops lock_frame lock_reply state Linked Idle Here eq_refl Operands Mapped Private Current
    ErrnoPrivate ReadyOracle CommitOwn Free ltac:(lia) NoUndo Lock)
    as (locked_values & locked_adj & locked & Resume & Held & Synced & LockedOracle & LockedOwn).
  set (locked_hist := kernel_history waits (attempt sid lock_batch 0 e :: semops)) in *.
  set (locked_base := after_semop w pid sid locked_values locked_adj) in *.
  set (locked_pc := at_close_locked k run_ptr cfg_ptr typ sid (m_dry locked)) in *.
  set (locked_host := update_life locked_base pid p (Running locked_pc)).
  set (locker := process (parent_pid p) (errno_cell p) (Running locked_pc)).
  assert (Simplify : update_life (after_semop req_host pid sid locked_values locked_adj) pid requester (Running locked_pc) = locked_host).
  { unfold locked_host, locked_base, requester, req_host, update_life, after_semop, replace_processes. cbn. now rewrite PTree.set2. }
  cbn zeta in Resume, Held. fold locked_pc in Resume, Held. rewrite Simplify in Resume, Held.
  assert (LockedHere : PTree.get pid (processes locked_host) = Some locker) by apply PTree.gss.
  assert (BodyOwn : app_pred (close_inputs run cfg b sid pa pb ca cb flag_a flag_b
    (has_ext locked_hist * (Ipc.errno_at (errno_cell locker) e * F)))%logic (m_phi locked)).
  { eapply WritevMemory.use_derives; [|exact LockedOwn].
    unfold requester, locker, lock_frame, keep, close_inputs, semid, run_ptr, cfg_ptr. cbn [errno_cell]. cancel. }
  destruct (scheduled_close_success_from_lock program locked_host now sleeps out pid locker k run cfg typ sid b pa pb ca cb
    flag_a flag_b locked view e waits (attempt sid lock_batch 0 e :: semops) F state Linked Idle Caller LockedHere eq_refl Mapped
    Block Synced ErrnoPrivate LockedOracle BodyOwn Held Count Capacity) as
    (publish_req & publish_reply & final & view' & Body & Publish & Finish & SetAt & Released & IdleMutex & Ready & FinalSync &
      FinalBlock & Size & FinalOracle & FinalOwn).
  set (adj := sem_set (adjustment locked_host pid) Mutex 0) in *.
  set (values := sem_set (adjust (sem_set (Protocol.permits state) Mutex 0) (ready_key (lane typ)) (consumer_count (lane typ) ca cb)) Mutex 1) in *.
  assert (SimplifyReturn : forall l,
      update_life (after_semop (replace_mapping locked_host view') pid sid values adj) pid locker l =
      update_life (after_semop (replace_mapping w view') pid sid values adj) pid p l).
  { intro l. unfold locker, locked_host, locked_base, update_life, after_semop, replace_mapping, replace_processes. cbn.
    now rewrite PTree.set2, PTree.set2. }
  cbn zeta in Finish, SetAt, Released. rewrite SimplifyReturn in Finish, SetAt, Released.
  exists (file_host (timed_host req_host now sleeps) out), lock_reply, publish_req, publish_reply, final, view', adj.
  split; [exact Prepare |]. split; [exact Lock |]. split.
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Resume | exact Body]. }
  exact (conj Publish (conj Finish (conj SetAt (conj Released (conj IdleMutex (conj Ready
    (conj FinalSync (conj FinalBlock (conj Size (conj FinalOracle FinalOwn)))))))))).
Qed.
