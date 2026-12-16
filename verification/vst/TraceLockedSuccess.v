From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ProcessCore ProcessSequential ProcessSleep ProcessWritev TraceRecordProof.
From SemFlow Require Ipc IpcApply IpcMutexComposition KernelCallComposition ProcessLinuxFile ProcessProjectionLifecycle ProgramLink ScalarStore
  TraceAtomic TraceCall TraceEvent TraceLockedEntry TraceLockComposition TraceMutex TraceRecordWrite TraceUnlock WaitOracle WritevMemory.
From SemFlow Require Import KernelCalls KernelOracle SysV.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Local Lemma trace_acquire_enabled program w now sleeps out self p k run ev actor pid task code b i jm view F :
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (TraceLockedEntry.at_trace_count_acquire k run ev actor pid task code b (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count (Vptr b Ptrofs.zero) i * F)%logic (m_phi jm) ->
  exists after, ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self CStep)) after.
Proof.
  intros Linked Idle Found At Mapped Current Owned.
  pose proof (ScalarStore.load_owned_scalar jm tuint Mint32 (Vptr b TraceAtomic.trace_count_offset) (vint i) F
    (vint i) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate)
    (TraceAtomic.owned_count_scalar _ _ _ _ Owned)) as Read.
  eexists. apply ScheduledTimed. apply ScheduleOrdinary; [exact Idle |].
  apply ProcessLinuxFile.stock_fragment_is_linux_fragment. exists program. split; [exact Linked |].
  eapply Scheduled with (p := p) (original := TraceLockedEntry.at_trace_count_acquire k run ev actor pid task code b (m_dry jm))
    (synchronized := m_dry jm).
  - exact Found.
  - exact At.
  - cbn [TraceLockedEntry.at_trace_count_acquire TraceAtomic.trace_acquire_call syscall state_mem]. now rewrite Mapped.
  - cbn [TraceLockedEntry.at_trace_count_acquire TraceAtomic.trace_acquire_call syscall with_mem].
    apply ReduceAcquireLoad. exact Read.
  - exact (shared_snapshot_round_trip (mapping w) (m_dry jm) (m_dry jm)
      (eq_ind_r (fun region => import_shared region (m_dry jm) = Some (m_dry jm)) Current Mapped)).
Qed.

(* One process executes trace_locked from its actual entry through both atomic
   operations. The frame carries the caller's authority and private resources. *)
Theorem scheduled_trace_locked_success program w now sleeps out self p k run ab ao b i dash j
    pid ev result typ na nb jm view F :
  let run_ptr := Vptr run Ptrofs.zero in
  let actor := Vptr ab ao in
  let ptr := Vptr b Ptrofs.zero in
  let record_id_value := record_id j (Vptr dash Ptrofs.zero) in
  let offset := 792 + i * sizeof t_record in
  let inputs := TraceRecordWrite.trace_record_inputs actor typ b j na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * F) in
  let slot := record_slot ptr i actor record_id_value pid ev result (kind_byte ev (record_kind j typ)) na nb in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (Callstate (Internal TraceCall.trace_locked_fn)
    [run_ptr; vint ev; actor; Vint pid; task_param j; Vint result] k (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b ->
  offset + sizeof t_record <= Z.of_nat (length (shared_bytes view)) ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count ptr i * (uncommitted ptr i * inputs))%logic (m_phi jm) ->
  exists final new_view,
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life (replace_mapping w new_view) self p
        (Running (Returnstate (vint 0) (call_cont k) (m_dry final)))) now sleeps) out) /\
    import_shared (Some new_view) (m_dry final) = Some (m_dry final) /\
    shared_block new_view = b /\ length (shared_bytes new_view) = length (shared_bytes view) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    (trace_count ptr (i+1) * (slot * inputs))%logic (m_phi final) /\
    forall reader synced,
      import_shared (Some new_view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (i+1)) /\
      Mem.loadbytes synced b offset (sizeof t_record) = Mem.loadbytes (m_dry final) b offset (sizeof t_record).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Block Fit Dash IdPtr Space Ev Na Nb Synced Owned.
  assert (SharedOwn : (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b * TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned].
    unfold TraceRecordWrite.trace_record_inputs, TraceRecordWrite.occupancy_inputs. cancel. apply (@TT_right mpred Nveric). }
  pose proof (TraceLockedEntry.linked_trace_locked_reaches_count_acquire program k jm run
    (vint ev) (Vptr ab ao) (Vint pid) (task_param j) (Vint result) b _ Linked SharedOwn) as Entry.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Entry Synced) as EntryView.
  pose proof (IpcMutexComposition.schedule_in_view program self w p _ _ view now sleeps out
    Linked Idle Found At Mapped EntryView) as Start.
  set (acquire := TraceLockedEntry.at_trace_count_acquire k (Vptr run Ptrofs.zero) (vint ev)
    (Vptr ab ao) (Vint pid) (task_param j) (Vint result) b (m_dry jm)).
  set (acquire_host := update_life w self p (Running acquire)).
  set (acquirer := process (parent_pid p) (errno_cell p) (Running acquire)).
  assert (Here : PTree.get self (processes acquire_host) = Some acquirer) by apply PTree.gss.
  destruct (trace_acquire_enabled program acquire_host now sleeps out self acquirer k (Vptr run Ptrofs.zero) (vint ev)
    (Vptr ab ao) (Vint pid) (task_param j) (Vint result) b i jm view _
    Linked Idle Here eq_refl Mapped Synced Owned) as (reply & Step).
  pose proof (TraceLockedEntry.scheduled_trace_locked_count_reaches_guard program acquire_host now sleeps out self acquirer k
    (Vptr run Ptrofs.zero) (vint ev) (Vptr ab ao) (Vint pid) (task_param j) (Vint result) b
    (m_dry jm) jm view i _ reply Linked Idle Here eq_refl Mapped Synced Owned Step) as Guard.
  set (guard := TraceLockedEntry.at_trace_count_guard k (Vptr run Ptrofs.zero) (vint ev)
    (Vptr ab ao) (Vint pid) (task_param j) (Vint result) b i (m_dry jm)).
  set (guard_host := update_life w self p (Running guard)).
  set (guarder := process (parent_pid p) (errno_cell p) (Running guard)).
  unfold acquirer, acquire_host, update_life, replace_processes in Guard. cbn in Guard. rewrite PTree.set2 in Guard.
  assert (AtGuard : PTree.get self (processes guard_host) = Some guarder) by apply PTree.gss.
  destruct (TraceRecordWrite.scheduled_trace_guard_publishes program guard_host now sleeps out self guarder k
    (Vptr run Ptrofs.zero) ab ao b i dash j pid ev result typ na nb jm view _
    Linked Idle AtGuard eq_refl Mapped Block Fit Dash IdPtr Space Ev Na Nb Synced Owned)
    as (final & new_view & Publish & Post).
  unfold guarder, guard_host, replace_mapping, update_life, replace_processes in Publish. cbn in Publish.
  rewrite PTree.set2 in Publish.
  exists final, new_view. split; [|exact Post].
  apply Operators_Properties.clos_rt_rt1n. eapply rt_trans; [apply Operators_Properties.clos_rt1n_rt; exact Start |].
  eapply rt_trans.
  - apply Operators_Properties.clos_rt1n_rt.
    eapply Relation_Operators.rt1n_trans with (y := reply); [exact Step | exact Guard].
  - apply Operators_Properties.clos_rt1n_rt. exact Publish.
Qed.

(* The wrapper uses the continuation installed by its actual trace_locked
   call. The slot is published before the first unlock attempt. *)
Theorem scheduled_trace_publication_reaches_unlock {Job} program w now sleeps out self p k run ab ao b i dash j
    pid ev result typ na nb sid jm view F (state : @Protocol.State Job) :
  let run_ptr := Vptr run Ptrofs.zero in
  let actor := Vptr ab ao in
  let ptr := Vptr b Ptrofs.zero in
  let offset := 792 + i * sizeof t_record in
  let caller := TraceUnlock.success_unlock_caller k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid in
  let inputs := TraceRecordWrite.trace_record_inputs actor typ b j na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * (TraceEvent.semid_cell sid run_ptr * F)) in
  let slot := record_slot ptr i actor (record_id j (Vptr dash Ptrofs.zero)) pid ev result
    (kind_byte ev (record_kind j typ)) na nb in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (TraceCall.after_trace_lock k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid true (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b ->
  offset + sizeof t_record <= Z.of_nat (length (shared_bytes view)) ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count ptr i * (uncommitted ptr i * inputs))%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid (Some self) w state ->
  exists stack final new_view,
    let te := IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 1 in
    let endpoint := update_life (replace_mapping w new_view) self p
      (Running (IpcMutexComposition.mutex_request caller true sid stack te (m_dry final))) in
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
      (file_host (timed_host endpoint now sleeps) out) /\
    TraceMutex.trace_mutex_refines sid (Some self) endpoint state /\
    IpcApply.apply_operands te sid (Vptr stack Ptrofs.zero) 1 /\ stack <> b /\
    import_shared (Some new_view) (m_dry final) = Some (m_dry final) /\
    shared_block new_view = b /\ length (shared_bytes new_view) = length (shared_bytes view) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    (Ipc.batch_at Tsh unlock_batch (Vptr stack Ptrofs.zero) * (trace_count ptr (i+1) * (slot * inputs)))%logic (m_phi final) /\
    forall reader synced,
      import_shared (Some new_view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (i+1)) /\
      Mem.loadbytes synced b offset (sizeof t_record) = Mem.loadbytes (m_dry final) b offset (sizeof t_record).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Block Fit Dash IdPtr Space Ev Na Nb Synced Owned Held.
  set (run_ptr := Vptr run Ptrofs.zero) in *.
  set (actor := Vptr ab ao) in *.
  set (ptr := Vptr b Ptrofs.zero) in *.
  set (klocked := TraceCall.trace_locked_cont k
    (TraceUnlock.trace_success_temps run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid)).
  destruct (scheduled_trace_locked_success program w now sleeps out self p klocked run ab ao b i dash j pid ev result
    typ na nb jm view (TraceEvent.semid_cell sid run_ptr * F) Linked Idle Found At Mapped Block Fit Dash IdPtr Space Ev Na Nb Synced Owned)
    as (published & new_view & Publish & Current & NewBlock & Size & Ghost & Updated & Visible).
  set (after_record := TraceUnlock.after_trace_record k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid (m_dry published)).
  set (published_host := update_life (replace_mapping w new_view) self p (Running after_record)).
  set (publisher := process (parent_pid p) (errno_cell p) (Running after_record)).
  assert (Here : PTree.get self (processes published_host) = Some publisher) by apply PTree.gss.
  assert (Valid : Mem.valid_block (m_dry published) (shared_block new_view)).
  { rewrite NewBlock.
    pose proof (Mem.load_valid_access _ _ _ _ _ (proj1 (Visible (m_dry published) (m_dry published) Current))) as Access.
    apply Mem.perm_valid_block with (ofs := 788) (k := Cur) (p := Readable).
    apply (proj1 Access). change (788 <= 788 < 792). lia. }
  set (slot := record_slot ptr i actor (record_id j (Vptr dash Ptrofs.zero)) pid ev result
    (kind_byte ev (record_kind j typ)) na nb) in *.
  set (kept := (trace_count ptr (i+1) * (slot * TraceRecordWrite.trace_record_inputs actor typ b j na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * F)))%logic).
  assert (UnlockOwn : (TraceEvent.semid_cell sid run_ptr * kept)%logic (m_phi published)).
  { eapply WritevMemory.use_derives; [|exact Updated].
    unfold kept, TraceRecordWrite.trace_record_inputs, TraceRecordWrite.occupancy_inputs. cancel.
    unfold slot, ptr, actor, run_ptr. apply VST.msl.seplog.derives_refl. }
  destruct (TraceUnlock.scheduled_trace_success_reaches_unlock program published_host now sleeps out self publisher k run
    (vint ev) actor (Vint pid) (task_param j) (Vint result) sid published new_view kept
    Linked Idle Here eq_refl eq_refl Valid Current UnlockOwn)
    as (stack & final & Prepare & Operands & Private & SyncedFinal & FinalGhost & FinalOwn).
  unfold publisher, published_host, update_life, replace_processes in Prepare. cbn in Prepare. rewrite PTree.set2 in Prepare.
  assert (Prepared : ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life (replace_mapping w new_view) self p (Running
      (IpcMutexComposition.mutex_request
        (TraceUnlock.success_unlock_caller k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid)
        true sid stack (IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 1) (m_dry final)))) now sleeps) out)).
  { apply Operators_Properties.clos_rt_rt1n. eapply rt_trans;
      apply Operators_Properties.clos_rt1n_rt; [exact Publish | exact Prepare]. }
  exists stack, final, new_view. split; [exact Prepared |].
  split; [exact (TraceLockComposition.c_path_preserves_trace_mutex _ _ _ _ _ _ Prepared Held) |].
  split; [exact Operands |]. split; [now rewrite <- NewBlock at 1 |].
  split; [exact SyncedFinal |]. split; [exact NewBlock |]. split; [exact Size |].
  split; [now rewrite FinalGhost, Ghost |]. split.
  - eapply WritevMemory.use_derives; [|exact FinalOwn].
    unfold kept, TraceRecordWrite.trace_record_inputs, TraceRecordWrite.occupancy_inputs. cancel.
    unfold slot, ptr, actor, run_ptr. apply VST.msl.seplog.derives_refl.
  - intros reader synced Imported.
    destruct (Visible reader synced Imported) as (Count & Bytes).
    split; [exact Count |]. rewrite Bytes.
    symmetry. exact (proj2 (Visible (m_dry final) (m_dry final) SyncedFinal)).
Qed.

(* The successful path includes the actual unlock commit and records it in
   the same authority that already contains the waitpid and semop history. *)
Theorem scheduled_trace_success_from_lock {Job} program w now sleeps out self p k run ab ao b i dash j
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
  life p = Running (TraceCall.after_trace_lock k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid true (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b ->
  offset + sizeof t_record <= Z.of_nat (length (shared_bytes view)) ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count ptr i * (uncommitted ptr i * inputs (has_ext hist * (Ipc.errno_at (errno_cell p) e * F))))%logic (m_phi jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) -> oracle_at jm hist ->
  TraceMutex.trace_mutex_refines sid (Some self) w state ->
  exists request reply values adj final new_view,
    let hist' := kernel_history waits (attempt sid unlock_batch 0 e :: semops) in
    let endpoint := update_life (after_semop (replace_mapping w new_view) self sid values adj) self p
      (Running (Returnstate (vint 0) (call_cont k) (m_dry final))) in
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out) request /\
    ProcessLinuxFile.linux_file_step request (FileTimedEvent (ProcessAction self (SemopEnded unlock_batch Committed))) reply /\
    ProcessLinuxFile.linux_file_c_steps self reply (file_host (timed_host endpoint now sleeps) out) /\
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
  cbn zeta. intros Linked Idle Found At Mapped Block Fit Dash IdPtr Space Ev Na Nb Synced Owned ErrnoPrivate Oracle Held.
  set (hist := kernel_history waits semops) in *.
  set (external_frame := (has_ext hist * (Ipc.errno_at (errno_cell p) e * F))%logic) in *.
  destruct (scheduled_trace_publication_reaches_unlock program w now sleeps out self p k run ab ao b i dash j
    pid ev result typ na nb sid jm view external_frame state Linked Idle Found At Mapped Block Fit Dash IdPtr Space Ev Na Nb Synced Owned Held)
    as (stack & ready & new_view & Prepare & HeldReady & Operands & Private & Current & NewBlock & Size & Ghost & Resources & Visible).
  set (run_ptr := Vptr run Ptrofs.zero) in *.
  set (actor := Vptr ab ao) in *.
  set (ptr := Vptr b Ptrofs.zero) in *.
  set (caller := TraceUnlock.success_unlock_caller k run_ptr (vint ev) actor (Vint pid) (task_param j) (Vint result) sid) in *.
  set (te := IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 1) in *.
  set (request := IpcMutexComposition.mutex_request caller true sid stack te (m_dry ready)) in *.
  set (request_host := update_life (replace_mapping w new_view) self p (Running request)) in *.
  set (requester := process (parent_pid p) (errno_cell p) (Running request)).
  assert (Here : PTree.get self (processes request_host) = Some requester) by apply PTree.gss.
  destruct (TraceUnlock.scheduled_trace_unlock_commit_enabled program request_host now sleeps out self requester caller sid stack
    te ready new_view _ state Linked Idle Here eq_refl eq_refl Current Resources HeldReady) as (reply & Step & Preserved).
  set (keep := (trace_count ptr (i+1) * (record_slot ptr i actor (record_id j (Vptr dash Ptrofs.zero)) pid ev result
    (kind_byte ev (record_kind j typ)) na nb * TraceRecordWrite.trace_record_inputs actor typ b j na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * (TraceEvent.semid_cell sid run_ptr * F))))%logic).
  assert (CommitOwn : (has_ext hist * KernelCallComposition.semop_cells Tsh unlock_batch (Vptr stack Ptrofs.zero)
      (errno_cell requester) e keep)%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact Resources].
    unfold requester, keep, external_frame, KernelCallComposition.semop_cells,
      TraceRecordWrite.trace_record_inputs, TraceRecordWrite.occupancy_inputs. cbn [errno_cell]. cancel. }
  assert (CommitOracle : oracle_at ready hist) by (unfold oracle_at; now rewrite Ghost).
  assert (PrivateErrno : WaitOracle.private_wait_cell (Some new_view) (errno_cell requester)).
  { intros v Same. injection Same as <-. destruct (ErrnoPrivate _ eq_refl) as (eb & eo & Address & Outside).
    exists eb, eo. split; [exact Address | congruence]. }
  destruct (TraceUnlock.scheduled_trace_unlock_commits program request_host now sleeps out self requester k run_ptr
    (vint ev) actor (Vint pid) (task_param j) (Vint result) sid stack te (m_dry ready) ready new_view e waits semops keep reply state
    Linked Idle Here eq_refl Operands eq_refl ltac:(now rewrite NewBlock) Current PrivateErrno CommitOracle CommitOwn HeldReady Step)
    as (values & adj & final & Finish & IdleMutex & Undo & SyncedFinal & History & Post).
  unfold requester, request_host, after_semop, update_life, replace_processes in Finish. cbn in Finish.
  rewrite PTree.set2 in Finish.
  exists (file_host (timed_host request_host now sleeps) out), reply, values, adj, final, new_view.
  split; [exact Prepare |]. split; [exact Step |]. split; [exact Finish |].
  split; [exact IdleMutex |]. split; [exact Undo |]. split; [exact SyncedFinal |].
  split; [exact NewBlock |]. split; [exact Size |]. split; [exact History |]. split; [exact Post |].
  intros reader synced Imported. destruct (Visible reader synced Imported) as (Count & Bytes).
  split; [exact Count |]. rewrite Bytes. symmetry. exact (proj2 (Visible (m_dry final) (m_dry final) SyncedFinal)).
Qed.
