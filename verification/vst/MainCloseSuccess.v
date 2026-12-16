From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import KernelCalls KernelOracle MainClose MainCloseEntry MainCloseFlag MainClosePublishCall
  ProcessCore ProcessSequential ProcessSleep ProcessWritev SysV.
From SemFlow Require Ipc IpcApply IpcMutexComposition IpcPublishEntry IpcPublishCommit KernelCallComposition
  ProcessLinuxFile ProgramLink TraceEvent TraceLockedEntry TraceMutex WaitOracle WritevMemory.

Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition close_inputs run cfg b sid pa pb ca cb flag_a flag_b (F : mpred) :=
  (flags_at (Vptr b Ptrofs.zero) flag_a flag_b *
    (TraceLockedEntry.trace_shared_cell (Vptr run Ptrofs.zero) b *
    (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) *
    (counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb * F))))%logic.

Theorem scheduled_close_success_from_lock {Job} program w now sleeps out pid p k run cfg typ sid b
    pa pb ca cb flag_a flag_b jm view e waits semops F (state : @Protocol.State Job) :
  let lane := lane typ in
  let n := consumer_count lane ca cb in
  let batch := publish_batch lane n in
  let before := sem_set (Protocol.permits state) Mutex 0 in
  let values := sem_set (adjust before (ready_key lane) n) Mutex 1 in
  let adj := sem_set (adjustment w pid) Mutex 0 in
  let hist := kernel_history waits semops in
  let hist' := kernel_history waits (attempt sid batch 0 e :: semops) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_close_locked k (Vptr run Ptrofs.zero) (Vptr cfg Ptrofs.zero) typ sid (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) -> oracle_at jm hist ->
  app_pred (close_inputs run cfg b sid pa pb ca cb flag_a flag_b (has_ext hist * (Ipc.errno_at (errno_cell p) e * F)))%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid (Some pid) w state -> 1 <= n <= 8 ->
  in_sem_range (sem_get before (ready_key lane) + n) ->
  exists request reply final view',
    let next := Returnstate (Vint Int.zero) k (m_dry final) in
    let endpoint := update_life (after_semop (replace_mapping w view') pid sid values adj) pid p (Running next) in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out) request /\
    ProcessLinuxFile.linux_file_step request (FileTimedEvent (ProcessAction pid (SemopEnded batch Committed))) reply /\
    ProcessLinuxFile.linux_file_c_steps pid reply (file_host (timed_host endpoint now sleeps) out) /\
    semaphore_set endpoint = Some (sid, values) /\ Protocol.mutex (adjustment endpoint pid) = 0 /\
    Protocol.mutex values = 1 /\ sem_get values (ready_key lane) = sem_get before (ready_key lane) + n /\
    import_shared (Some view') (m_dry final) = Some (m_dry final) /\
    shared_block view' = b /\ length (shared_bytes view') = length (shared_bytes view) /\ oracle_at final hist' /\
    app_pred (close_inputs run cfg b sid pa pb ca cb (MainCloseFlag.closed_a typ flag_a) (MainCloseFlag.closed_b typ flag_b)
      (has_ext hist' * (Ipc.errno_at (errno_cell p) e * F)))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Caller Found At Mapped Block Current ErrnoPrivate Oracle Own
    (Live & _ & Held) Count Capacity.
  set (run_ptr := Vptr run Ptrofs.zero) in *.
  set (cfg_ptr := Vptr cfg Ptrofs.zero) in *.
  set (bin := lane typ) in *.
  set (n := consumer_count bin ca cb) in *.
  set (before := sem_set (Protocol.permits state) Mutex 0) in *.
  set (hist := kernel_history waits semops) in *.
  set (keep := (TraceEvent.semid_cell sid run_ptr * (counts_at Tsh cfg_ptr pa pb ca cb *
    (has_ext hist * (Ipc.errno_at (errno_cell p) e * F))))%logic).
  destruct (linked_close_sets_owned_flag program k jm view run cfg_ptr typ sid b flag_a flag_b keep
    Linked Block Current Own) as (flagged & view' & FlagPath & FlagSync & FlagBlock & Size & FlagGhost & Valid & FlagStore & FlagOwn).
  set (kept := fun X => close_inputs run cfg b sid pa pb ca cb (MainCloseFlag.closed_a typ flag_a) (MainCloseFlag.closed_b typ flag_b) X).
  set (frame := (has_ext hist * (Ipc.errno_at (errno_cell p) e * F))%logic).
  assert (CallOwn : app_pred (TraceEvent.semid_cell sid run_ptr * (counts_at Tsh cfg_ptr pa pb ca cb *
    (flags_at (Vptr b Ptrofs.zero) (MainCloseFlag.closed_a typ flag_a) (MainCloseFlag.closed_b typ flag_b) *
     (TraceLockedEntry.trace_shared_cell run_ptr b * frame))))%logic (m_phi flagged)).
  { eapply WritevMemory.use_derives; [|exact FlagOwn]. unfold keep, frame, run_ptr. cancel. }
  pose proof (linked_close_calls_publish program k flagged run cfg typ sid b pa pb ca cb _ Linked CallOwn) as CallPath.
  set (caller := close_publish_cont k run_ptr cfg_ptr typ sid b n) in *.
  change (ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (after_close_flag k run_ptr cfg_ptr typ sid b (m_dry flagged))
    (IpcPublishEntry.publish_begin caller sid bin n (m_dry flagged))) in CallPath.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ CallPath FlagSync) as CallView.
  destruct (IpcPublishEntry.linked_ipc_publish_reaches_semop program caller sid bin n flagged view' (kept frame)
    Linked Count Valid FlagSync FlagOwn) as (stack & ready & Setup & Private & Synced & StackGhost & StackOwn).
  set (te := IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 2) in *.
  set (req := IpcPublishEntry.publish_request caller sid bin n stack te (m_dry ready)) in *.
  assert (Prepare : Smallstep.star ordinary_view_step (globalenv program)
    (at_close_locked k run_ptr cfg_ptr typ sid (m_dry jm), Some view) E0 (req, Some view')).
  { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact FlagPath | | reflexivity].
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact CallView | exact Setup | reflexivity]. }
  set (mapped := replace_mapping w view').
  set (req_host := update_life mapped pid p (Running req)).
  set (requester := process (parent_pid p) (errno_cell p) (Running req)).
  assert (PrepareSchedule : ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host req_host now sleeps) out)).
  { apply (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program); [exact Linked | exact Idle |].
    exact (ordinary_view_path_schedules _ pid _ _ Prepare w p Found At Mapped). }
  assert (Operands : IpcApply.apply_operands te sid (Vptr stack Ptrofs.zero) 2).
  { unfold te, IpcApply.apply_operands, IpcApply.apply_temps.
    repeat (split || rewrite PTree.gss || rewrite PTree.gso by discriminate || reflexivity). }
  assert (PrivErrno : WaitOracle.private_wait_cell (Some view') (errno_cell requester)).
  { intros actual Same. injection Same as <-.
    destruct (ErrnoPrivate view eq_refl) as (cell & ofs & Address & Different).
    exists cell, ofs. split; [exact Address | now rewrite FlagBlock, <- Block]. }
  assert (ReadyOracle : oracle_at ready hist).
  { unfold oracle_at in *. now rewrite StackGhost, FlagGhost. }
  assert (SemopOwn : app_pred (has_ext hist * KernelCallComposition.semop_cells Tsh (publish_batch bin n)
    (Vptr stack Ptrofs.zero) (errno_cell requester) e (kept F))%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact StackOwn].
    unfold frame, kept, close_inputs, KernelCallComposition.semop_cells. cbn [requester errno_cell]. cancel. }
  assert (ReqFound : PTree.get pid (processes req_host) = Some requester) by apply PTree.gss.
  destruct (IpcPublishCommit.scheduled_ipc_publish_commits program req_host now sleeps out pid requester caller te sid bin n
    stack ready view' e waits semops (kept F) before Linked Idle I Count ReqFound eq_refl Operands eq_refl Private Synced
    PrivErrno ReadyOracle SemopOwn Live eq_refl Held Capacity) as (reply & final & Commit & Return & Sync & History & Resources).
  set (values := sem_set (adjust before (ready_key bin) n) Mutex 1) in *.
  set (adj := sem_set (adjustment w pid) Mutex 0) in *.
  set (base := after_semop mapped pid sid values adj).
  set (returned := Returnstate (Vint Int.zero) caller (m_dry final)).
  set (next := Returnstate (Vint Int.zero) k (m_dry final)).
  assert (Simplify : forall l, update_life (after_semop req_host pid sid values adj) pid requester l = update_life base pid p l).
  { intro l. unfold requester, req_host, base, update_life, replace_processes, after_semop. cbn. now rewrite PTree.set2. }
  change (ProcessLinuxFile.linux_file_c_steps pid reply
    (file_host (timed_host (update_life (after_semop req_host pid sid values adj) pid requester (Running returned)) now sleeps) out)) in Return.
  rewrite Simplify in Return.
  assert (K : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  pose proof (linked_close_returns_publish_result (globalenv program) k run_ptr cfg_ptr typ sid b n Int.zero (m_dry final)) as Unwrap.
  rewrite K in Unwrap. fold caller returned next in Unwrap.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Unwrap Sync) as ReturnView.
  set (return_host := update_life base pid p (Running returned)).
  set (returner := process (parent_pid p) (errno_cell p) (Running returned)).
  pose proof (IpcMutexComposition.schedule_in_view program pid return_host returner returned next view' now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl eq_refl ReturnView) as CloseReturn.
  unfold return_host, returner, update_life, replace_processes in CloseReturn. cbn in CloseReturn. rewrite PTree.set2 in CloseReturn.
  exists (file_host (timed_host req_host now sleeps) out), reply, final, view'. cbn zeta. fold values adj mapped base next.
  split; [exact PrepareSchedule |]. split; [exact Commit |]. split.
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Return | exact CloseReturn]. }
  split; [reflexivity |]. split.
  { unfold adjustment. change (Protocol.mutex (match (PTree.set pid adj (adjustments w)) ! pid with
      Some a => a | None => zero_adj end) = 0). now rewrite PTree.gss. }
  split; [reflexivity |]. split.
  { unfold values, adjust. rewrite get_set_other by (destruct bin; discriminate). apply get_set_here. }
  split; [exact Sync |]. split; [exact FlagBlock |]. split; [exact Size |]. split; [exact History |].
  eapply WritevMemory.use_derives; [|exact Resources]. unfold kept, close_inputs. cbn [requester errno_cell]. cancel.
Qed.
