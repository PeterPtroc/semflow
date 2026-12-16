From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Events Maps.
From SemFlow Require Import KernelCalls KernelOracle MainClight MainChildLedger MainReapReport MainReapTable MainReapStart
  ProcessCore ProcessSleep ProcessWritev SysV TraceRecordProof WaitStatus.
From SemFlow Require ClightControl ClightLocal ConfigActors Ipc IpcMutexComposition KernelReapComposition MainChildEntry MainReapSearch
  MainIpcReturn MainWait ProcessLinuxFile ProgramLink TraceCall TraceClight TraceEvent TraceLockedEntry
  TraceMutex TraceRecordWrite TraceSuccessCall WaitOracle WritevMemory.

Local Definition code := MainIpcReturn.linked_run_children.
Local Definition checked_code_failure := match MainReapReport.after_reap_log with
  | Ssequence (Sifthenelse _ fail _) _ => fail | _ => Sskip end.
Local Definition checked_code_success := match MainReapReport.after_reap_log with
  | Ssequence _ next => next | _ => Sskip end.

Definition reap_trace_cont k ve te cfg i raw why :=
  Kcall (Some _t'8) code ve (MainReapReport.decoded_temps te cfg i raw why)
    (Kseq MainReapReport.log_failed (Kseq MainReapReport.after_reap_log k)).

Definition reap_checked k ve te cfg i raw why m :=
  let temps := PTree.set _t'8 (vint 0) (MainReapReport.decoded_temps te cfg i raw why) in
  if Int.eq (report_code why) Int.zero
  then State code checked_code_success k ve temps m
  else State code checked_code_failure (Kseq checked_code_success k) ve temps m.

Local Ltac control step := ClightControl.next_control step.
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem reap_trace_success_routes_control ge k ve te cfg i raw why :
  ClightControl.control_path ge
    (Returnstate (vint 0) (reap_trace_cont k ve te cfg i raw why))
    (reap_checked k ve te cfg i raw why).
Proof.
  unfold reap_trace_cont, reap_checked. cbn zeta.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  unfold MainReapReport.log_failed.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop;
      [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity]
    | reflexivity]).
  skip. unfold MainReapReport.after_reap_log. seq.
  assert (Test : forall m, Clight.eval_expr ge ve
    (PTree.set _t'8 (vint 0) (MainReapReport.decoded_temps te cfg i raw why)) m
    (Ebinop Cop.One (Etempvar _code tint) (Econst_int Int.zero tint) tint)
    (Val.of_bool (negb (Int.eq (report_code why) Int.zero)))).
  { intro m. eapply eval_Ebinop with (v1 := Vint (report_code why)) (v2 := Vint Int.zero).
    - apply eval_Etempvar. unfold MainReapReport.decoded_temps.
      rewrite PTree.gso by discriminate. apply PTree.gss.
    - constructor.
    - reflexivity. }
  destruct (Int.eq (report_code why) Int.zero).
  - control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
      [apply Test | reflexivity]). skip. apply rt1n_refl.
  - control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
      [apply Test | reflexivity]). apply rt1n_refl.
Qed.

Theorem linked_reap_trace_success_routes ge k ve te cfg i raw why m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (vint 0) (reap_trace_cont k ve te cfg i raw why) m)
    (reap_checked k ve te cfg i raw why m).
Proof. intros. apply ClightControl.control_path_at. now apply reap_trace_success_routes_control. Qed.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

#[local] Instance ipc_to_main : change_composite_env Ipc.CompSpecs MainWait.CompSpecs.
Proof. make_cs_preserve Ipc.CompSpecs MainWait.CompSpecs. Defined.

Local Lemma same_errno_cell ep e : Ipc.errno_at ep e = MainWait.errno_at ep e.
Proof.
  unfold Ipc.errno_at, MainWait.errno_at.
  pose proof (@data_at_change_composite Ipc.CompSpecs MainWait.CompSpecs ipc_to_main Tsh tint
    (Vint e) (Vint e) (JMeq_refl (Vint e)) eq_refl) as Same.
  now rewrite Same.
Qed.

(* The PID slot fixes which actor's private fields are needed by REAP.
   The same wait reply drives the PID clear, record, and exit-code branch. *)
Theorem parent_reaps_and_publishes_record {Job} program w pid p k children producers status cfg run te remaining slots
    archived jm view now sleeps out old err waits semops F child raw after idx b index dash typ na nb sid
    (state : @Protocol.State Job) :
  let count := Zlength slots in
  let ve := MainChildEntry.child_env children producers status in
  let dst := Vptr status Ptrofs.zero in
  let table := MainChildEntry.pid_table children (pid_cells slots) in
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  let actor := Vptr cfg (Ptrofs.repr (40 + 20 * idx)) in
  let ptr := Vptr b Ptrofs.zero in
  let run_ptr := Vptr run Ptrofs.zero in
  let inputs := fun F' => TraceRecordWrite.trace_record_inputs actor typ b None na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * (TraceEvent.semid_cell sid run_ptr * F')) in
  let trace_frame := (trace_count ptr index * (uncommitted ptr index * inputs F))%logic in
  let offset := 792 + index * sizeof t_record in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_first_waitpid k ve te remaining status archived) ->
  mapping w = Some view -> import_shared (Some view) archived = Some (m_dry jm) ->
  normal_zombies w -> registered_children w pid (outstanding slots) ->
  count <= 32 -> NoDup (outstanding slots) -> 0 <= idx < count -> Znth idx slots = Some child ->
  Forall (fun op => forall x, op = Some x -> Z.pos x <= Int.max_signed) slots ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _run = Some run_ptr ->
  children <> shared_block view ->
  WaitOracle.private_wait_cell (Some view) dst -> WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  oracle_at jm (kernel_history waits semops) ->
  (has_ext (kernel_history waits semops) *
    (table * (actors * WaitOracle.wait_cells dst old (errno_cell p) err trace_frame)))%logic (m_phi jm) ->
  shared_block view = b -> offset + sizeof t_record <= Z.of_nat (length (shared_bytes view)) ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash ->
  0 <= index < trace_cap -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  TraceMutex.trace_mutex_refines sid None w state -> Protocol.mutex (Protocol.permits state) = 1 ->
  Protocol.mutex (adjustment w pid) = 0 ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid (Reaped child raw))) after ->
  exists exit_code temps lock_req lock_reply unlock_req unlock_reply final new_view endpoint,
    let why := ExitedWith exit_code in
    let pending := upd_Znth idx slots None in
    let next := reap_checked (MainReapSearch.after_wait_cont k) ve temps cfg idx raw why (m_dry final) in
    let history' := kernel_history (wait_attempt Int.mone (Some (child, why)) err :: waits)
      (attempt sid unlock_batch 0 err :: attempt sid lock_batch 0 err :: semops) in
    let slot := record_slot ptr index actor (Vptr dash Ptrofs.zero) (Int.repr (Z.pos child)) 5
      (report_code why) (kind_byte 5 typ) na nb in
    raw = wait_word why /\
    ProcessLinuxFile.linux_file_c_steps pid after lock_req /\
    ProcessLinuxFile.linux_file_step lock_req (FileTimedEvent (ProcessAction pid (SemopEnded lock_batch Committed))) lock_reply /\
    ProcessLinuxFile.linux_file_c_steps pid lock_reply unlock_req /\
    ProcessLinuxFile.linux_file_step unlock_req (FileTimedEvent (ProcessAction pid (SemopEnded unlock_batch Committed))) unlock_reply /\
    ProcessLinuxFile.linux_file_c_steps pid unlock_reply (file_host (timed_host endpoint now sleeps) out) /\
    PTree.get pid (processes endpoint) = Some (process (parent_pid p) (errno_cell p) (Running next)) /\
    registered_children endpoint pid (outstanding pending) /\
    TraceMutex.trace_mutex_refines sid None endpoint state /\ Protocol.mutex (adjustment endpoint pid) = 0 /\
    mapping endpoint = Some new_view /\ import_shared (Some new_view) (m_dry final) = Some (m_dry final) /\
    shared_block new_view = b /\ length (shared_bytes new_view) = length (shared_bytes view) /\
    oracle_at final history' /\
    (has_ext history' * (MainChildEntry.pid_table children (pid_cells pending) *
      (actors * WaitOracle.wait_cells dst (Vint raw) (errno_cell p) err
        (trace_count ptr (index+1) * (slot * inputs F)))))%logic (m_phi final) /\
    forall reader synced,
      import_shared (Some new_view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (index+1)) /\
      Mem.loadbytes synced b offset (sizeof t_record) = Mem.loadbytes (m_dry final) b offset (sizeof t_record).
Proof.
  cbn zeta. intros Linked Idle Present At Map Import Normal Registry Count Unique Selected Entry Bounds Config Run
    Private StatusPrivate ErrnoPrivate Oracle Own Block Fit Dash Space Na Nb Free Available Undo Step.
  set (dst := Vptr status Ptrofs.zero) in *.
  set (actors := ConfigActors.actor_count (Zlength slots) (Vptr cfg Ptrofs.zero)) in *.
  set (run_ptr := Vptr run Ptrofs.zero) in *.
  set (ptr := Vptr b Ptrofs.zero) in *.
  set (actor := Vptr cfg (Ptrofs.repr (40 + 20 * idx))) in *.
  set (inputs := fun F' => TraceRecordWrite.trace_record_inputs actor typ b None na nb
    (TraceLockedEntry.trace_shared_cell run_ptr b * (TraceEvent.semid_cell sid run_ptr * F'))) in *.
  set (trace_frame := (trace_count ptr index * (uncommitted ptr index * inputs F))%logic) in *.
  destruct (KernelReapComposition.parent_reaps_to_trace_with_kernel_history program w pid p k children producers status cfg
    run te remaining slots archived jm view now sleeps out old err waits semops trace_frame child raw after
    Linked Idle Present At Map Import Normal Registry Count Unique Bounds Config Run Private ltac:(now rewrite Map) ltac:(now rewrite Map) Oracle Own Step)
    as (exit_code & i & reported & temps & Raw & Range & Found & Reap & Registry' & Current & ReapOracle & ReapOwn).
  assert (i = idx) by (eapply MainReapTable.outstanding_unique; eassumption). subst i.
  set (why := ExitedWith exit_code) in *.
  set (pending := upd_Znth idx slots None) in *.
  set (table := MainChildEntry.pid_table children (pid_cells pending)) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (reap_k := MainReapSearch.after_wait_cont k) in *.
  set (log_k := reap_trace_cont reap_k ve temps cfg idx raw why).
  set (log_pc := at_reap_trace reap_k ve temps (m_dry reported) run cfg idx child raw why) in *.
  set (log_host := update_life (after_reap w child) pid p (Running log_pc)) in *.
  set (logger := process (parent_pid p) (errno_cell p) (Running log_pc)).
  set (waits' := wait_attempt Int.mone (Some (child, why)) err :: waits) in *.
  set (keep := (table * (actors * data_at Tsh tint (Vint raw) dst))%logic).
  assert (Logger : PTree.get pid (processes log_host) = Some logger) by apply PTree.gss.
  assert (RecordOwn : (has_ext (kernel_history waits' semops) * (Ipc.errno_at (errno_cell logger) err *
    (trace_count ptr index * (uncommitted ptr index * inputs (keep * F)))))%logic (m_phi reported)).
  { eapply WritevMemory.use_derives; [|exact ReapOwn].
    unfold WaitOracle.wait_cells, trace_frame, keep, inputs, logger, TraceRecordWrite.trace_record_inputs,
      TraceRecordWrite.occupancy_inputs. cbn [errno_cell]. fold table actors dst waits'. rewrite same_errno_cell. cancel. }
  destruct (TraceSuccessCall.scheduled_trace_event_success program log_host now sleeps out pid logger log_k run cfg
    (Ptrofs.repr (40 + 20 * idx)) b index dash None (Int.repr (Z.pos child)) 5 (report_code why) typ na nb sid reported
    view err waits' semops (keep * F)%logic state Linked Idle Logger eq_refl Map Block Fit Dash I ltac:(reflexivity) Space
    ltac:(lia) Na Nb Current RecordOwn ErrnoPrivate ReapOracle Free Available Undo)
    as (lock_req & lock_reply & unlock_req & unlock_reply & lock_vals & lock_adj & vals & adj & final & new_view &
      Setup & Lock & Body & Unlock & Finish & Released & NoUndo & Synced & NewBlock & Size & FinalOracle & FinalOwn & Visible).
  set (base := after_semop (replace_mapping (after_semop log_host pid sid lock_vals lock_adj) new_view) pid sid vals adj) in *.
  set (returned := Returnstate (vint 0) log_k (m_dry final)).
  set (traced_host := update_life base pid logger (Running returned)).
  set (tracer := process (parent_pid p) (errno_cell p) (Running returned)).
  set (next := reap_checked reap_k ve temps cfg idx raw why (m_dry final)) in *.
  set (endpoint := update_life base pid logger (Running next)).
  assert (Tracer : PTree.get pid (processes traced_host) = Some tracer) by apply PTree.gss.
  pose proof (linked_reap_trace_success_routes (globalenv program) reap_k ve temps cfg idx raw why (m_dry final)) as Route.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ returned next (Some new_view) Route Synced) as ViewPath.
  pose proof (IpcMutexComposition.schedule_in_view program pid traced_host tracer returned next new_view now sleeps out
    Linked Idle Tracer eq_refl eq_refl ViewPath) as Tail.
  assert (Collapse : update_life traced_host pid tracer (Running next) = endpoint).
  { unfold traced_host, tracer, endpoint, update_life, replace_processes. cbn [processes parent_pid errno_cell].
    now rewrite PTree.set2. }
  rewrite Collapse in Tail.
  exists exit_code, temps, lock_req, lock_reply, unlock_req, unlock_reply, final, new_view, endpoint. cbn zeta.
  split; [exact Raw |]. split.
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption. }
  split; [exact Lock |]. split; [exact Body |]. split; [exact Unlock |]. split.
  { apply clos_rt_rt1n. eapply rt_trans.
    - apply clos_rt1n_rt. exact Finish.
    - apply clos_rt1n_rt. exact Tail. }
  split; [apply PTree.gss |]. split.
  { intro c. unfold endpoint. rewrite (MainChildLedger.set_life_keeps_parent base pid logger logger
      (Running next) pid c Logger eq_refl). exact (Registry' c). }
  split; [exact Released |]. split; [exact NoUndo |]. split; [reflexivity |].
  split; [exact Synced |]. split; [exact NewBlock |]. split; [exact Size |]. split; [exact FinalOracle |].
  split; [|exact Visible].
  eapply WritevMemory.use_derives; [|exact FinalOwn].
  unfold keep, inputs, WaitOracle.wait_cells, logger, TraceRecordWrite.trace_record_inputs,
    TraceRecordWrite.occupancy_inputs. cbn zeta. fold actor ptr run_ptr table actors dst waits'.
  rewrite same_errno_cell. subst waits' why. cbn [errno_cell record_id record_kind]. cancel.

Qed.
