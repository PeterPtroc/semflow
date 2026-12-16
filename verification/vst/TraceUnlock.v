From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSequential ProcessSleep ProcessWritev KernelCalls KernelOracle SysV TraceClight TraceRecordProof.
From SemFlow Require ClightLocal Ipc IpcApply IpcMutexEntry IpcMutexComposition KernelCallComposition MmapGuard
  ProcessLinuxFile ProgramLink SemopMemory SemopOracle TraceCall TraceEvent TraceLockComposition TraceMutex WaitOracle WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition trace_success_temps run ev actor pid task code sid :=
  PTree.set _t'1 (Vint Int.zero) (TraceCall.trace_lock_temps run ev actor pid task code sid).
Definition after_trace_record k run ev actor pid task code sid m :=
  Returnstate (vint 0) (TraceCall.trace_locked_cont k (trace_success_temps run ev actor pid task code sid)) m.
Definition trace_unlock_temps te sid :=
  PTree.set _t'7 (Vint sid) (PTree.set _result (vint 0) (PTree.set _t'2 (vint 0) te)).
Definition trace_unlock_cont k te := match TraceCall.trace_tail with
  | Ssequence _ (Ssequence _ (Ssequence _ tail)) => Kcall (Some _t'6) TraceCall.trace_fn empty_env te (Kseq tail k)
  | _ => k end.
Definition at_trace_unlock k run ev actor pid task code sid m :=
  IpcMutexEntry.at_mutex (trace_unlock_cont k
    (trace_unlock_temps (trace_success_temps run ev actor pid task code sid) sid)) true sid m.

Local Lemma linked_unlock_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) _ipc_unlock = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some (Internal (IpcMutexEntry.mutex_function true))
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control next := eapply Relation_Operators.rt1n_trans; [split; [next | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem linked_trace_success_calls_unlock program k jm run ev actor pid task code sid F :
  ProgramLink.linked = Some program ->
  app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (after_trace_record k (Vptr run Ptrofs.zero) ev actor pid task code sid (m_dry jm))
    (at_trace_unlock k (Vptr run Ptrofs.zero) ev actor pid task code sid (m_dry jm)).
Proof.
  intros Linked Owned. pose proof linked_unlock_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Position & Function).
  pose proof TraceCall.trace_linked_layout as Layout. rewrite Linked in Layout.
  unfold after_trace_record, TraceCall.trace_locked_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_set with (v := vint 0); apply eval_Etempvar, PTree.gss).
  skip. seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Ebinop with (v1 := vint 0) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop with (v1 := Vint Int.one); constructor | reflexivity]
    | reflexivity]).
  skip. do 2 seq.
  control ltac:(eapply ClightLocal.step_set with (v := Vint sid);
    eapply TraceCall.eval_trace_semid with (run := run);
      [exact Layout | unfold trace_success_temps, TraceCall.trace_lock_temps, TraceCall.trace_temps;
         repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity
      | exact (TraceCall.load_owned_trace_semid jm run sid F Owned)]).
  skip.
  unfold at_trace_unlock, IpcMutexEntry.at_mutex, trace_unlock_cont, trace_unlock_temps.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity
    | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss | reflexivity | constructor]
    | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_trace_unlock_returns ge k te result m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint result) (trace_unlock_cont k te) m)
    (Returnstate (Vint result) (call_cont k) m).
Proof.
  unfold trace_unlock_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_return_1 with (v := Vint result);
    [apply eval_Etempvar, PTree.gss | reflexivity | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Definition success_unlock_caller k run ev actor pid task code sid :=
  trace_unlock_cont k (trace_unlock_temps (trace_success_temps run ev actor pid task code sid) sid).

Theorem scheduled_trace_success_reaches_unlock program w now sleeps out self p k run ev actor pid task code sid jm view F :
  let ptr := Vptr run Ptrofs.zero in
  let caller := success_unlock_caller k ptr ev actor pid task code sid in
  let frame := (TraceEvent.semid_cell sid ptr * F)%logic in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (after_trace_record k ptr ev actor pid task code sid (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred frame (m_phi jm) ->
  exists b final,
    let te := IpcApply.apply_temps sid (Vptr b Ptrofs.zero) 1 in
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w self p (Running
        (IpcMutexComposition.mutex_request caller true sid b te (m_dry final)))) now sleeps) out) /\
    IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 1 /\
    b <> shared_block view /\ import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (Ipc.batch_at Tsh unlock_batch (Vptr b Ptrofs.zero) * frame)%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Valid Synced Owned.
  set (unlock := at_trace_unlock k (Vptr run Ptrofs.zero) ev actor pid task code sid (m_dry jm)).
  set (proc := process (parent_pid p) (errno_cell p) (Running unlock)).
  pose proof (linked_trace_success_calls_unlock program k jm run ev actor pid task code sid F Linked Owned) as Call.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Call Synced) as ViewPath.
  pose proof (IpcMutexComposition.schedule_in_view program self w p _ _ view now sleeps out
    Linked Idle Found At Mapped ViewPath) as Path.
  fold unlock in Path.
  destruct (IpcMutexComposition.scheduled_mutex_reaches_semop program (update_life w self p (Running unlock)) now sleeps out
    self proc (success_unlock_caller k (Vptr run Ptrofs.zero) ev actor pid task code sid) true sid jm view _
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped Valid Synced Owned)
    as (b & final & Prepare & Operands & Private & Current & Ghost & FinalOwn).
  unfold proc, update_life, replace_processes in Prepare. cbn in Prepare. rewrite PTree.set2 in Prepare.
  exists b, final. split.
  - apply Operators_Properties.clos_rt_rt1n. eapply rt_trans;
      apply Operators_Properties.clos_rt1n_rt; [exact Path | exact Prepare].
  - exact (conj Operands (conj Private (conj Current (conj Ghost FinalOwn)))).
Qed.

Local Lemma trace_c_steps_preserve_adjustments self start finish :
  ProcessLinuxFile.linux_file_c_steps self start finish ->
  adjustments (TraceLockComposition.process_host finish) = adjustments (TraceLockComposition.process_host start).
Proof.
  induction 1 as [start | start mid finish First Tail IH]; [reflexivity |].
  rewrite IH. destruct (TraceLockComposition.file_process_step _ _ _ _ First) as (program & Linked & Schedule).
  inversion Schedule; subst.
  match goal with R : reduce _ _ _ _ _ _ CStep _ _ |- _ => inversion R; subst end; reflexivity.
Qed.

Theorem scheduled_trace_unlock_commits {Job} program w now sleeps out self p k run ev actor pid task code
    sid b te archived jm view e waits semops F after (state : @Protocol.State Job) :
  let caller := success_unlock_caller k run ev actor pid task code sid in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p -> life p = Running (IpcMutexComposition.mutex_request caller true sid b te archived) ->
  IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 1 ->
  mapping w = Some view -> b <> shared_block view -> import_shared (Some view) archived = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) *
    KernelCallComposition.semop_cells Tsh unlock_batch (Vptr b Ptrofs.zero) (errno_cell p) e F)%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid (Some self) w state ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self (SemopEnded unlock_batch Committed))) after ->
  exists values adj final,
    let hist := kernel_history waits (attempt sid unlock_batch 0 e :: semops) in
    let endpoint := update_life (after_semop w self sid values adj) self p
      (Running (Returnstate (vint 0) (call_cont k) (m_dry final))) in
    ProcessLinuxFile.linux_file_c_steps self after (file_host (timed_host endpoint now sleeps) out) /\
    TraceMutex.trace_mutex_refines sid None endpoint state /\ Protocol.mutex (adjustment endpoint self) = 0 /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final hist /\
    app_pred (has_ext hist * (Ipc.errno_at (errno_cell p) e * F))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Found At Operands Mapped Private Synced ErrnoPrivate Oracle Own Refines Step.
  set (caller := success_unlock_caller k run ev actor pid task code sid) in *.
  destruct (IpcMutexComposition.scheduled_mutex_attempt program w now sleeps out self p caller te true sid b archived jm view e waits semops F
    _ after Linked Idle I Found At Operands Mapped Private Synced ErrnoPrivate Oracle Own Step)
    as (result & before & values & undo & raw & final & next & Event & Sid & Effect & Path & Route & Current & Hist & Resources).
  injection Event as <-. cbn [IpcMutexComposition.mutex_attempt_outcome] in Route. destruct Route as (-> & _).
  set (base := after_semop w self sid values undo).
  set (from := Returnstate (vint 0) caller (m_dry final)) in *.
  set (dst := Returnstate (vint 0) (call_cont k) (m_dry final)).
  set (proc := process (parent_pid p) (errno_cell p) (Running from)).
  pose proof (linked_trace_unlock_returns (globalenv program) k
    (trace_unlock_temps (trace_success_temps run ev actor pid task code sid) sid) Int.zero (m_dry final)) as Return.
  change (ProcessLinuxFile.unchanged_c_steps (globalenv program) from dst) in Return.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Return Current) as ViewPath.
  pose proof (IpcMutexComposition.schedule_in_view program self (update_life base self p (Running from)) proc from dst view now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl Mapped ViewPath) as Finish.
  unfold proc, update_life, replace_processes in Finish. cbn in Finish. rewrite PTree.set2 in Finish.
  exists values, undo, final. fold base dst.
  assert (Schedule : ProcessLinuxFile.linux_file_c_steps self after (file_host (timed_host (update_life base self p (Running dst)) now sleeps) out)).
  { apply Operators_Properties.clos_rt_rt1n. eapply rt_trans;
      apply Operators_Properties.clos_rt1n_rt; [exact Path | exact Finish]. }
  destruct (TraceMutex.trace_mutex_release _ sid w self _ state Refines
    (TraceLockComposition.file_process_step _ _ _ _ Step)) as (Released & NoUndo).
  split; [exact Schedule |].
  assert (Restored := TraceLockComposition.c_path_preserves_trace_mutex _ _ _ _ _ _ Schedule Released).
  split; [exact Restored |]. split.
  - pose proof (trace_c_steps_preserve_adjustments _ _ _ Schedule) as SameAdjustments.
    cbn [TraceLockComposition.process_host file_timed_host timed_process_host] in SameAdjustments.
    unfold adjustment in NoUndo |- *. now rewrite SameAdjustments.
  - split; [exact Current |]. split; [exact Hist |].
    eapply WritevMemory.use_derives; [|exact Resources].
    cbn [IpcMutexComposition.mutex_stack_after IpcMutexEntry.mutex_batch SemopOracle.semop_code SemopOracle.semop_error]. cancel.
Qed.

(* The held-mutex relation fixes the semaphore value at zero. The actual
   prepared batch can add one and discharge the caller's undo adjustment. *)
Theorem scheduled_trace_unlock_commit_enabled {Job} program w now sleeps out self p caller sid b te jm view F
    (state : @Protocol.State Job) :
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (IpcMutexComposition.mutex_request caller true sid b te (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (Ipc.batch_at Tsh unlock_batch (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid (Some self) w state ->
  exists after,
    ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
      (FileTimedEvent (ProcessAction self (SemopEnded unlock_batch Committed))) after /\
    mapping (TraceLockComposition.process_host after) = Some view.
Proof.
  intros Linked Idle Found At Mapped Current Owned Held.
  pose proof (SemopMemory.production_semop_batches_fit Protocol.A 1 ltac:(lia)) as Bounds.
  rewrite Forall_forall in Bounds.
  destruct (Bounds unlock_batch ltac:(simpl; auto)) as (_ & Deltas).
  pose proof (SemopMemory.read_owned_semop_batch jm Tsh unlock_batch b Ptrofs.zero F
    readable_share_top Deltas Owned) as Read.
  destruct Held as (Live & IdleSpec & Adjust).
  set (before := sem_set (Protocol.permits state) Mutex 0) in *.
  set (after := sem_set (Protocol.permits state) Mutex 1).
  assert (Commit : semop_finish unlock_batch before (adjustment w self) Committed after
    (undo_batch unlock_batch (adjustment w self))).
  { apply BatchCommit. unfold before, after. destruct (Protocol.permits state). reflexivity. }
  assert (Import : import_shared (mapping w) (m_dry jm) = Some (m_dry jm)) by now rewrite Mapped.
  pose proof (shared_snapshot_round_trip _ _ _ Import) as Export.
  eexists. split.
  - apply ScheduledTimed. apply ScheduleOrdinary; [exact Idle |].
    apply ProcessLinuxFile.stock_fragment_is_linux_fragment. exists program. split; [exact Linked |].
    eapply Scheduled with (p := p) (original := IpcMutexComposition.mutex_request caller true sid b te (m_dry jm))
      (synchronized := m_dry jm).
    + exact Found.
    + exact At.
    + exact Import.
    + cbn [IpcMutexComposition.mutex_request IpcApply.at_apply_semop with_mem].
      eapply ReduceSemop with (err := 0).
      * change (1 <= 1 <= 3). lia.
      * exact Read.
      * exact Live.
      * exact Commit.
      * reflexivity.
    + exact Export.
  - exact Mapped.
Qed.
