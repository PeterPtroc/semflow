From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution ProductionMutexEntry ProductionParent
  ProductionProducerScan ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSpawn ProductionTaskLoads
  ProductionTraceAcquire ProductionTraceCall ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerRole
  ProductionWorkerSymbols SysV WorkerClight.
From SemFlow Require ClightLocal ConfigActors ConfigOwned ConfigReadPrefix Input IpcMutexEntry MainReapReport
  ProductionComposition ProductionDiagnostics ProgramLink WorkerActorResources.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation actor := ConfigActors.t_actor.
Local Notation task := ConfigOwned.t_task.

Definition put_operation := match matched_body with Ssequence _ tail => tail | _ => Sskip end.
Definition begin_failure := match matched_body with Ssequence (Ssequence _ test) _ => test | _ => Sskip end.
Definition begin_put := match matched_body with Ssequence (Ssequence (Ssequence _ begin) _) _ => begin | _ => Sskip end.
Definition work_delay := match matched_body with
  | Ssequence (Ssequence (Ssequence (Ssequence (Sifthenelse _ delay _) _) _) _) _ => delay | _ => Sskip end.
Definition put_check := Sset _t'3 (Ecast (Ebinop Cop.Oeq (Etempvar _t'4 tint)
  (Eunop Cop.Oneg (Econst_int Int.one tint) tint) tint) tbool).
Definition put_log := Scall (Some _t'4) (Evar _trace_event (Tfunction MainReapReport.call_types tint cc_default))
  [Etempvar _run (tptr (Tstruct _Run noattr)); Econst_int Int.zero tint; Etempvar _actor (tptr actor);
   Etempvar _pid tint; Etempvar _task (tptr task); Econst_int Int.zero tint].
Definition put_resume k := Kseq begin_put (Kseq begin_failure (Kseq put_operation (scan_cont k))).
Definition put_cont k te := Kcall (Some _t'4) produce_code empty_env te (Kseq put_check (put_resume k)).
Definition put_request k te rb cfg i pid j := Callstate (Ctypes.Internal MainReapReport.log_fn)
  [Vptr rb Ptrofs.zero; Vint Int.zero; actor_at cfg i; pid_result pid; task_pointer cfg j; Vint Int.zero] (put_cont k te).

Local Lemma matched_shape : matched_body = Ssequence (Ssequence (Ssequence (Ssequence
  (Sifthenelse (Etempvar _previous tbool) work_delay (Sset _t'1 (Econst_int Int.zero tint)))
  (Sifthenelse (Etempvar _t'1 tint) (Sset _t'3 (Econst_int Int.one tint)) (Ssequence put_log put_check)))
  begin_put) begin_failure) put_operation.
Proof. reflexivity. Qed.

Definition first_log_regs te := PTree.set _t'1 (Vint Int.zero) te.
Theorem first_put_path program k te rb cfg i pid j :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j false ->
  PTree.get _task te = Some (task_pointer cfg j) ->
  control_path (globalenv program) (scan_match k te) (put_request k (first_log_regs te) rb cfg i pid j).
Proof.
  intros Linked (Run & _ & _ & Actor & Pid & _ & Prev) Task.
  pose proof MainReapReport.linked_reap_symbols as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (status & fn & _ & _ & Address & Function).
  unfold scan_match. rewrite matched_shape. do 4 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar; exact Prev|reflexivity]).
  next_control ltac:(apply ClightLocal.step_set with (v := Vint Int.zero); constructor).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity]).
  next_control ltac:(apply ClightLocal.step_seq). unfold put_log.
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := MainReapReport.call_types) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]
    | |exact Function|reflexivity]).
  - unfold MainReapReport.call_types.
    eapply eval_Econs with (v1 := Vptr rb Ptrofs.zero); [apply eval_Etempvar; now rewrite PTree.gso by discriminate|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|].
    eapply eval_Econs with (v1 := actor_at cfg i); [apply eval_Etempvar; now rewrite PTree.gso by discriminate|reflexivity|].
    eapply eval_Econs with (v1 := pid_result pid); [apply eval_Etempvar; now rewrite PTree.gso by discriminate|reflexivity|].
    eapply eval_Econs with (v1 := task_pointer cfg j); [apply eval_Etempvar; now rewrite PTree.gso by discriminate|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Definition put_acquired run n stop pid parent ep b k te rb cfg i j actors tasks :=
  exists sid l u t after index, (n < l < u)%nat /\ (u < t < stop)%nat /\
    batch_event run l pid sid (IpcMutexEntry.mutex_batch false) Committed /\ count_read run u pid b (m_dry after) index /\
    role_snapshot ep b rb cfg actors tasks None after /\ TraceCall.semid_load rb sid (m_dry after) /\
    at_control pid parent ep b (m_dry after) (logged_guard (put_cont k te) rb Int.zero (actor_at cfg i)
      (Int.repr (Z.pos pid)) (task_pointer cfg j) Int.zero sid b index) (at_state run t).

Theorem bounded_put_request points program call run n stop pid parent ep b base k te rb cfg i j actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> role_snapshot ep b rb cfg actors tasks None base ->
  at_control pid parent ep b (m_dry base) (put_request k te rb cfg i pid j) (at_state run n) ->
  put_acquired run n stop pid parent ep b k te rb cfg i j actors tasks.
Proof.
  intros Linked Exec Healthy Time End Snapshot At.
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ true Snapshot eq_refl)
    as (eb & eo & sid & P & -> & Err & Frame & Own & Back).
  destruct (bounded_trace_guard _ _ _ _ n stop pid parent eb eo b base (put_cont k te)
    rb Int.zero (actor_at cfg i) (Int.repr (Z.pos pid)) (task_pointer cfg j) Int.zero sid P
    Linked Exec Healthy Time End (proj1 Snapshot) Err I I Frame Own At)
    as (l & u & t & after & index & L & U & Event & Load & Live & Updated & Guard).
  exists sid, l, u, t, after, index. exact (conj L (conj U (conj Event (conj Load
    (conj (Back after Live Updated) (conj (proj2 (proj2 Frame after Updated)) Guard)))))).
Qed.

Theorem producer_done_path ge k rb cfg i ms pid te : is_call_cont k ->
  control_path ge (scan_done (role_cont k rb cfg i ms pid true) te) (Returnstate (Vint Int.zero) k).
Proof.
  intro Call. unfold scan_done, producer_return.
  next_control ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.zero) (v' := Vint Int.zero);
    [constructor|reflexivity|reflexivity]).
  cbn [role_cont call_cont]. next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); eapply eval_Ecast with (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.zero) (v' := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity|reflexivity]).
  assert (Caller : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  rewrite Caller. apply rt1n_refl.
Qed.

Definition producer_first run n stop pid parent ep b base k rb cfg i ms actors tasks owners :=
  let cont := role_cont k rb cfg i ms pid true in
  exists j te t, first_owned owners i 0 j /\ scan_regs te rb cfg i pid j false /\ (n <= t < stop)%nat /\
    at_control pid parent ep b (m_dry base) (scan_result cont owners j te) (at_state run t) /\
    if Z.ltb j (Zlength owners) then
      PTree.get _task te = Some (task_pointer cfg j) /\
      exists q, (t <= q < stop)%nat /\
        at_control pid parent ep b (m_dry base) (put_request cont (first_log_regs te) rb cfg i pid j) (at_state run q) /\
        put_acquired run q stop pid parent ep b cont (first_log_regs te) rb cfg i j actors tasks
    else exists q, (t <= q < stop)%nat /\ at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) k) (at_state run q).

Theorem bounded_producer_first points program call run n stop pid parent ep b base k rb cfg i ms actors tasks accepted conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> cfg <> b -> is_call_cont k -> 0 <= i < 32 ->
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  role_snapshot ep b rb cfg actors tasks None base ->
  at_control pid parent ep b (m_dry base) (producer_head k rb cfg i ms pid) (at_state run n) ->
  producer_first run n stop pid parent ep b base k rb cfg i ms actors tasks (assignments conf records).
Proof.
  intros Linked Exec Healthy Time End Cfg Call Actor Prefix Snapshot At.
  destruct (assignment_bounds _ _ _ _ _ Prefix) as (Size & Valid & Stored).
  pose proof (role_task_loads _ _ _ _ _ _ _ _ _ Snapshot Stored) as Loads.
  set (owners := assignments conf records) in *.
  set (cont := role_cont k rb cfg i ms pid true).
  destruct (producer_scan_path program cont rb cfg i pid false owners 0 _ Linked Size Valid Actor
    ltac:(pose proof (Zlength_nonneg owners); lia) (scan_initial_regs _ _ _ _)) as (j & te & First & Regs & Task & Path).
  destruct (bounded_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End
    (task_loads_refresh _ _ _ _ Cfg Loads) Path At) as (t & T & Reached).
  exists j, te, t. refine (conj First (conj Regs (conj T (conj Reached _)))).
  unfold scan_result in Reached. destruct (Z.ltb j (Zlength owners)) eqn:Test.
  - apply Z.ltb_lt in Test. specialize (Task Test). split; [exact Task|].
    destruct (bounded_control_path _ _ _ _ t stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
      (first_put_path _ cont _ _ _ _ _ _ Linked Regs Task) Reached) as (q & Q & Request).
    exists q. refine (conj Q (conj Request _)).
    eapply bounded_put_request; [exact Linked|exact Exec|exact Healthy|lia|exact End|exact Snapshot|exact Request].
  - exact (bounded_control_path _ _ _ _ t stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
      (producer_done_path _ _ _ _ _ _ _ _ Call) Reached).
Qed.
