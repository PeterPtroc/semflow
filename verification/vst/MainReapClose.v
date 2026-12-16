From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Events Maps.
From SemFlow Require Import KernelCalls KernelOracle MainClight MainCloseCall MainCloseSuccess MainReapProducer
  ProcessCore ProcessSleep ProcessWritev SysV.
From SemFlow Require Ipc IpcMutexComposition MainClose MainCloseEntry MainCloseFlag MainClosePublishCall
  MainForkEntry MainReapEntry MainReapSearch ProcessLinuxFile ProgramLink TraceMutex TraceRecordProof WaitOracle.

Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition reaped_close_temps te typ := PTree.set _t'11 (Vint Int.zero)
  (PTree.set _t'12 (Vint Int.zero) (PTree.set _t'14 (Vint (Int.repr (TraceRecordProof.kind_code typ))) te)).

Theorem linked_reap_close_success_continues program k ve te typ remaining status m :
  ProgramLink.linked = Some program -> 1 <= remaining <= 32 ->
  ve ! _status = Some (status, tint) -> ve ! MainReapEntry.reap_symbol = None ->
  te ! _remaining = Some (MainForkEntry.counter remaining) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate (Vint Int.zero) (MainReapProducer.close_cont (MainReapSearch.after_wait_cont k) ve
      (PTree.set _t'14 (Vint (Int.repr (TraceRecordProof.kind_code typ))) te)) m)
    (after_reap_loop_check k ve (reaped_close_temps te typ) remaining status m).
Proof.
  intros Linked Positive Status Global Remaining.
  assert (Current : (reaped_close_temps te typ) ! _remaining = Some (MainForkEntry.counter remaining)).
  { unfold reaped_close_temps. now do 3 rewrite PTree.gso by discriminate. }
  eapply MainReapProducer.unchanged_trans.
  - exact (linked_reap_close_return_routes (globalenv program) (MainReapSearch.after_wait_cont k) ve
      (PTree.set _t'14 (Vint (Int.repr (TraceRecordProof.kind_code typ))) te) Int.zero m).
  - eapply MainReapProducer.unchanged_trans.
    + exact (linked_reap_decrements_remaining (globalenv program) k ve _ remaining m Current).
    + exact (linked_reap_repeats_wait_or_finishes program k ve _ remaining status m Linked Positive Status Global).
Qed.

Theorem scheduled_reap_closes_and_continues {Job} program w now sleeps out pid p k ve te run cfg typ sid b
    remaining status pa pb ca cb flag_a flag_b jm view e waits semops F (state : @Protocol.State Job) :
  let lane := MainClosePublishCall.lane typ in
  let n := MainClose.consumer_count lane ca cb in
  let batch := publish_batch lane n in
  let before := sem_set (Protocol.permits state) Mutex 0 in
  let values := sem_set (adjust before (ready_key lane) n) Mutex 1 in
  let hist := kernel_history waits semops in
  let hist' := kernel_history waits (attempt sid batch 0 e :: attempt sid lock_batch 0 e :: semops) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> 1 <= remaining <= 32 ->
  ve ! _status = Some (status, tint) -> ve ! MainReapEntry.reap_symbol = None ->
  te ! _remaining = Some (MainForkEntry.counter remaining) ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_reap_close (MainReapSearch.after_wait_cont k) ve te run cfg typ (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) -> oracle_at jm hist ->
  app_pred (close_inputs run cfg b sid pa pb ca cb flag_a flag_b (has_ext hist * (Ipc.errno_at (errno_cell p) e * F)))%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid None w state -> Protocol.mutex (Protocol.permits state) = 1 ->
  Protocol.mutex (adjustment w pid) = 0 -> 1 <= n <= 8 -> in_sem_range (sem_get before (ready_key lane) + n) ->
  exists lock_req lock_reply publish_req publish_reply final view' adj,
    let next := after_reap_loop_check k ve (reaped_close_temps te typ) remaining status (m_dry final) in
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
  cbn zeta. intros Linked Idle Positive Status Global Remaining Found At Mapped Block Valid Sync ErrnoPrivate Oracle Own
    Free Available NoUndo Count Capacity.
  set (caller := MainReapProducer.close_cont (MainReapSearch.after_wait_cont k) ve (PTree.set _t'14 (Vint (Int.repr (TraceRecordProof.kind_code typ))) te)) in *.
  destruct (scheduled_close_type_success program w now sleeps out pid p caller run cfg typ sid b pa pb ca cb
    flag_a flag_b jm view e waits semops F state Linked Idle I Found At Mapped Block Valid Sync ErrnoPrivate Oracle Own
    Free Available NoUndo Count Capacity) as (lock_req & lock_reply & publish_req & publish_reply & final & view' & adj &
    Prepare & Lock & Body & Publish & Finish & SetAt & Released & IdleMutex & Ready & FinalSync & FinalBlock & Size & FinalOracle & FinalOwn).
  set (bin := MainClosePublishCall.lane typ) in *.
  set (n := MainClose.consumer_count bin ca cb) in *.
  set (values := sem_set (adjust (sem_set (Protocol.permits state) Mutex 0) (ready_key bin) n) Mutex 1) in *.
  set (base := after_semop (replace_mapping w view') pid sid values adj).
  set (returned := Returnstate (Vint Int.zero) caller (m_dry final)).
  set (next := after_reap_loop_check k ve (reaped_close_temps te typ) remaining status (m_dry final)).
  set (after_close := update_life base pid p (Running returned)).
  set (parent := process (parent_pid p) (errno_cell p) (Running returned)).
  pose proof (linked_reap_close_success_continues program k ve te typ remaining status (m_dry final)
    Linked Positive Status Global Remaining) as Continue.
  fold caller returned next in Continue.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Continue FinalSync) as ViewPath.
  pose proof (IpcMutexComposition.schedule_in_view program pid after_close parent returned next view' now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl eq_refl ViewPath) as Tail.
  unfold after_close, parent, update_life, replace_processes in Tail. cbn in Tail. rewrite PTree.set2 in Tail.
  exists lock_req, lock_reply, publish_req, publish_reply, final, view', adj. cbn zeta.
  split; [exact Prepare |]. split; [exact Lock |]. split; [exact Body |]. split; [exact Publish |]. split.
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Finish | exact Tail]. }
  exact (conj SetAt (conj Released (conj IdleMutex (conj Ready (conj FinalSync (conj FinalBlock (conj Size (conj FinalOracle FinalOwn)))))))).
Qed.
