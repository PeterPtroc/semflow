From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ClightControl IpcMutexEntry KernelCalls KernelOracle MainClight ProcessCore ProcessSleep ProcessWritev SysV TraceRecordProof.
From SemFlow Require ClightLocal Ipc IpcApply IpcMutexComposition KernelCallComposition MainReapProducer
  ProcessLinuxFile ProgramLink SemopOracle TraceCall TraceEvent TraceLockComposition TraceMutex WaitOracle WritevMemory.

Local Open Scope logic.

Local Definition close_fun := MainReapProducer.close_fun.
Local Definition close_temps run cfg typ := PTree.set _type (vint (kind_code typ))
  (PTree.set _config cfg (PTree.set _run run (create_undef_temps (fn_temps close_fun)))).
Local Definition close_branch := match fn_body close_fun with
  | Ssequence (Ssequence _ branch) _ => branch | _ => Sskip end.
Local Definition close_body := match fn_body close_fun with
  | Ssequence _ body => body | _ => Sskip end.
Definition close_lock_cont k run cfg typ sid :=
  Kcall (Some _t'1) close_fun empty_env (PTree.set _t'6 (Vint sid) (close_temps run cfg typ))
    (Kseq close_branch (Kseq close_body k)).
Definition at_close_begin k run cfg typ m :=
  Callstate (Internal close_fun) [run; cfg; vint (kind_code typ)] k m.
Definition at_close_locked k run cfg typ sid m :=
  State close_fun close_body k empty_env (PTree.set _t'1 (vint 0) (PTree.set _t'6 (Vint sid) (close_temps run cfg typ))) m.

Local Ltac control next := eapply Relation_Operators.rt1n_trans; [split; [next | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem close_lock_path program k run cfg typ sid :
  ProgramLink.linked = Some program -> guarded_path (globalenv program) (TraceCall.semid_load run sid)
    (at_close_begin k (Vptr run Ptrofs.zero) cfg typ)
    (at_mutex (close_lock_cont k (Vptr run Ptrofs.zero) cfg typ sid) false sid).
Proof.
  intro Linked.
  pose proof TraceCall.trace_linked_layout as Layout. rewrite Linked in Layout.
  pose proof TraceCall.linked_lock_symbol as Symbols. rewrite Linked in Symbols. destruct Symbols as (fn & Position & Function).
  set (regs := close_temps (Vptr run Ptrofs.zero) cfg typ).
  unfold at_close_begin.
  next_guarded ltac:(apply ClightLocal.step_internal_function with (le := regs) (e := empty_env);
    apply function_entry2_intro; [constructor
    | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil
    | unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
    | apply alloc_variables_nil | reflexivity]).
  do 3 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply TraceCall.eval_trace_semid_dry with (run := run);
    [exact Layout | unfold regs, close_temps; do 2 rewrite PTree.gso by discriminate; apply PTree.gss
    | match goal with H : TraceCall.semid_load _ _ _ |- _ => exact H end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  unfold at_mutex, close_lock_cont. fold regs.
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss | reflexivity | constructor]
    | exact Function | reflexivity]).
  apply rt1n_refl.
Qed.

Theorem linked_close_type_calls_lock program k jm run cfg typ sid F :
  ProgramLink.linked = Some program ->
  app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_close_begin k (Vptr run Ptrofs.zero) cfg typ (m_dry jm))
    (at_mutex (close_lock_cont k (Vptr run Ptrofs.zero) cfg typ sid) false sid (m_dry jm)).
Proof.
  intros Linked Owned. exact (guarded_path_at _ _ _ _ _ (close_lock_path _ _ _ _ _ _ Linked)
    (TraceCall.load_owned_trace_semid jm run sid F Owned)).
Qed.

Theorem close_lock_result_path ge k run cfg typ sid committed :
  control_path ge
    (Returnstate (Vint (TraceCall.lock_code committed)) (close_lock_cont k run cfg typ sid))
    (if committed then at_close_locked k run cfg typ sid else Returnstate (vint (-1)) (call_cont k)).
Proof.
  unfold close_lock_cont.
  next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  destruct committed.
  - next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := vint 0);
      [eapply eval_Ebinop with (v1 := vint 0) (v2 := Vint Int.mone);
        [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity] | reflexivity]).
    next_control ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
  - next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := vint 1);
      [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone);
        [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity] | reflexivity]).
    next_control ltac:(eapply ClightLocal.step_return_1 with (v := vint (-1));
      [eapply eval_Eunop; [constructor | reflexivity] | reflexivity | reflexivity]).
    apply rt1n_refl.
Qed.

Theorem linked_close_type_lock_returns ge k run cfg typ sid committed m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint (TraceCall.lock_code committed)) (close_lock_cont k run cfg typ sid) m)
    (if committed then at_close_locked k run cfg typ sid m else Returnstate (vint (-1)) (call_cont k) m).
Proof.
  pose proof (control_path_at _ _ _ m (close_lock_result_path ge k run cfg typ sid committed)) as Path.
  destruct committed; exact Path.
Qed.

Theorem scheduled_close_type_reaches_lock_request program w now sleeps out pid p k jm view run cfg typ sid F :
  let ptr := Vptr run Ptrofs.zero in
  let caller := close_lock_cont k ptr cfg typ sid in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (at_close_begin k ptr cfg typ (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (TraceEvent.semid_cell sid ptr * F)%logic (m_phi jm) ->
  exists stack ready,
    let te := IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 1 in
    let req := IpcMutexComposition.mutex_request caller false sid stack te (m_dry ready) in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w pid p (Running req)) now sleeps) out) /\
    IpcApply.apply_operands te sid (Vptr stack Ptrofs.zero) 1 /\
    stack <> shared_block view /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    ghost_of (m_phi ready) = ghost_of (m_phi jm) /\
    app_pred (Ipc.batch_at Tsh SysV.lock_batch (Vptr stack Ptrofs.zero) * (TraceEvent.semid_cell sid ptr * F))%logic (m_phi ready).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Live Sync Frame.
  set (caller := close_lock_cont k (Vptr run Ptrofs.zero) cfg typ sid) in *.
  set (at_lock := at_mutex caller false sid (m_dry jm)).
  set (mid := update_life w pid p (Running at_lock)).
  set (proc := process (parent_pid p) (errno_cell p) (Running at_lock)).
  pose proof (linked_close_type_calls_lock program k jm run cfg typ sid F Linked Frame) as Enter.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Enter Sync) as ViewPath.
  pose proof (IpcMutexComposition.schedule_in_view program pid w p _ _ view now sleeps out Linked Idle Found At Mapped ViewPath) as Path.
  assert (There : PTree.get pid (processes mid) = Some proc) by apply PTree.gss.
  destruct (IpcMutexComposition.scheduled_mutex_reaches_semop program mid now sleeps out pid proc caller false sid jm view _
    Linked Idle There eq_refl Mapped Live Sync Frame) as (stack & ready & Setup & Params & Private & Current & Ghost & Own).
  exists stack, ready. split; [|exact (conj Params (conj Private (conj Current (conj Ghost Own))))].
  unfold mid, proc, update_life, replace_processes in Setup. cbn in Setup. rewrite PTree.set2 in Setup.
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

Theorem scheduled_close_type_lock_commits {Job} program w now sleeps out pid p k run cfg typ sid stack te
    archived jm view e waits semops F after (state : @Protocol.State Job) :
  let caller := close_lock_cont k run cfg typ sid in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (IpcMutexComposition.mutex_request caller false sid stack te archived) ->
  IpcApply.apply_operands te sid (Vptr stack Ptrofs.zero) 1 -> mapping w = Some view -> stack <> shared_block view ->
  import_shared (Some view) archived = Some (m_dry jm) -> WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) *
    KernelCallComposition.semop_cells Tsh lock_batch (Vptr stack Ptrofs.zero) (errno_cell p) e F)%logic (m_phi jm) ->
  TraceMutex.trace_mutex_refines sid None w state -> Protocol.mutex (Protocol.permits state) <= 1 ->
  Protocol.mutex (adjustment w pid) = 0 ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid (SemopEnded lock_batch Committed))) after ->
  exists values adj final,
    let next := at_close_locked k run cfg typ sid (m_dry final) in
    let endpoint := update_life (after_semop w pid sid values adj) pid p (Running next) in
    let history' := kernel_history waits (attempt sid lock_batch 0 e :: semops) in
    ProcessLinuxFile.linux_file_c_steps pid after (file_host (timed_host endpoint now sleeps) out) /\
    TraceMutex.trace_mutex_refines sid (Some pid) endpoint state /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final history' /\
    app_pred (has_ext history' * (Ipc.errno_at (errno_cell p) e * F))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Found At Operands Mapped Private Sync ErrnoPrivate Oracle Own Refines Upper Adj Step.
  set (caller := close_lock_cont k run cfg typ sid) in *.
  destruct (IpcMutexComposition.scheduled_mutex_attempt program w now sleeps out pid p caller te false sid stack
    archived jm view e waits semops F _ after Linked Idle I Found At Operands Mapped Private Sync ErrnoPrivate Oracle Own Step)
    as (result & before & values & adj & raw & final & next & Event & Sid & Effect & Path & Route & Current & FinalOracle & Resources).
  injection Event as <-. cbn [IpcMutexComposition.mutex_attempt_outcome] in Route. destruct Route as (-> & _).
  set (base := after_semop w pid sid values adj) in *.
  set (returned := Returnstate (vint 0) caller (m_dry final)) in *.
  set (resume := at_close_locked k run cfg typ sid (m_dry final)).
  set (proc := process (parent_pid p) (errno_cell p) (Running returned)).
  pose proof (linked_close_type_lock_returns (globalenv program) k run cfg typ sid true (m_dry final)) as Choice.
  change (ProcessLinuxFile.unchanged_c_steps (globalenv program) returned resume) in Choice.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Choice Current) as ViewPath.
  pose proof (IpcMutexComposition.schedule_in_view program pid (update_life base pid p (Running returned)) proc
    returned resume view now sleeps out Linked Idle (PTree.gss _ _ _) eq_refl Mapped ViewPath) as Enter.
  unfold proc, update_life, replace_processes in Enter. cbn in Enter. rewrite PTree.set2 in Enter.
  exists values, adj, final. cbn zeta. fold base resume.
  assert (Schedule : ProcessLinuxFile.linux_file_c_steps pid after
    (file_host (timed_host (update_life base pid p (Running resume)) now sleeps) out)).
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Path | exact Enter]. }
  split; [exact Schedule |]. split.
  - eapply (TraceLockComposition.c_path_preserves_trace_mutex _ _ _ _ _ _ Schedule).
    eapply TraceMutex.trace_mutex_acquire; [exact Refines | exact Upper | exact Adj |].
    exact (TraceLockComposition.file_process_step _ _ _ _ Step).
  - split; [exact Current |]. split; [exact FinalOracle |].
    eapply WritevMemory.use_derives; [|exact Resources].
    cbn [IpcMutexComposition.mutex_stack_after mutex_batch SemopOracle.semop_code SemopOracle.semop_error]. cancel.
Qed.
