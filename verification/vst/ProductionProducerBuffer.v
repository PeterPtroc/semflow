From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProductionControl ProductionExecution ProductionMutexEntry
  ProductionProducerBegin ProductionProducerLoop ProductionProducerPublish ProductionProducerRequest ProductionProducerScan
  ProductionRoleEntry ProductionRoleHead ProductionTaskLoads ProductionTraceAcquire ProductionTraceCall
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerSymbols WorkerClight.
From SemFlow Require Buffer BufferClight ClightLocal ConfigActors ConfigOwned MainBufferEntry MainReapReport
  ProductionComposition ProductionDiagnostics ProgramLink TraceCall TraceLockedEntry.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero) (only parsing).
Local Notation shared := (Tstruct _Shared noattr).
Definition buffer_put_fn := ProgramLink.rename_func (ProgramLink.renamed_global BufferClight.prog
    (ProgramLink.ceiling ProgramLink.units) 1) BufferClight.f_buffer_put.
Definition buffer_types := [tptr Buffer.t_buffer; tptr Buffer.t_task].
Definition buffer_invoke := Scall None (Evar _buffer_put (Tfunction buffer_types tvoid cc_default))
  [Eaddrof (Efield (Ederef (Etempvar _t'12 (tptr shared)) shared) _buffer Buffer.t_buffer) (tptr Buffer.t_buffer);
    Etempvar _task (tptr Buffer.t_task)].
Definition put_locked_call := Scall (Some _t'7) (Evar _trace_locked (Tfunction MainReapReport.call_types tint cc_default))
  [Etempvar _run (tptr (Tstruct _Run noattr)); Econst_int Int.one tint; Etempvar _actor (tptr ConfigActors.t_actor);
    Etempvar _pid tint; Etempvar _task (tptr ConfigOwned.t_task); Econst_int Int.zero tint].
Definition after_buffer := Ssequence (Ssequence (Ssequence put_locked_call put_logged) publish_failure) published.
Definition buffer_cont k te := Kcall None produce_code empty_env te (Kseq after_buffer (scan_cont k)).
Definition buffer_entry k te b cfg j := Callstate (Ctypes.Internal buffer_put_fn)
  [ptr b; task_pointer cfg j] (buffer_cont k te).
Definition buffer_regs te b := PTree.set _t'12 (ptr b) (PTree.set _t'5 (Vint Int.zero) (PTree.set _t'6 (Vint Int.zero) te)).
Definition put_trace_args rb cfg i pid j := [ptr rb; Vint Int.one; actor_at cfg i; pid_result pid; task_pointer cfg j; Vint Int.zero].
Definition put_trace_guard k te rb cfg i pid j b := TraceLockedEntry.at_trace_count_guard (put_logged_cont k te)
  (ptr rb) (Vint Int.one) (actor_at cfg i) (pid_result pid) (task_pointer cfg j) (Vint Int.zero) b.

Local Lemma buffer_shape : put_operation = Ssequence
  (Ssequence (Sset _t'12 TraceLockedEntry.run_shared_expr) buffer_invoke) after_buffer /\
  begin_failure = Sifthenelse (Etempvar _t'5 tint) (Sreturn (Some (Eunop Cop.Oneg (Econst_int Int.one tint) tint))) Sskip.
Proof. split; reflexivity. Qed.
Local Lemma buffer_symbol : match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) _buffer_put = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal buffer_put_fn)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Theorem producer_buffer_path program k te rb cfg i pid j previous b :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  scan_regs (buffer_regs te b) rb cfg i pid j previous /\ PTree.get _task (buffer_regs te b) = Some (task_pointer cfg j) /\
  guarded_path (globalenv program) (TraceLockedEntry.shared_load rb b)
    (Returnstate (Vint Int.zero) (begin_cont k te)) (buffer_entry k (buffer_regs te b) b cfg j).
Proof.
  intros Linked Regs Task. split.
  { unfold buffer_regs, scan_regs in *. repeat split; repeat rewrite PTree.gso by discriminate; tauto. }
  split; [unfold buffer_regs; now rewrite !PTree.gso by discriminate|].
  destruct Regs as (Run & _). pose proof buffer_symbol as Symbol. pose proof MainBufferEntry.linked_layouts as Layout.
  rewrite Linked in Symbol, Layout. destruct Symbol as (fn & Address & Function).
  unfold begin_cont, begin_check. rewrite (proj1 buffer_shape), (proj2 buffer_shape). unfold buffer_invoke.
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); eapply eval_Ecast with (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := ptr b); eapply TraceLockedEntry.eval_run_shared with (run := rb);
    [exact Linked|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|assumption]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := buffer_types) (tyres := tvoid) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]| |exact Function|reflexivity]).
  - unfold buffer_types. eapply eval_Econs with (v1 := ptr b).
    + apply eval_Eaddrof. eapply MainBufferEntry.eval_at_zero; [reflexivity|exact (proj2 Layout)|].
      eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Ederef, eval_Etempvar, PTree.gss|now apply deref_loc_copy].
    + reflexivity.
    + eapply eval_Econs with (v1 := task_pointer cfg j);
        [apply eval_Etempvar; cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Local Lemma readable_shared ep b rb cfg actors tasks base :
  role_snapshot ep b rb cfg actors tasks None base ->
  refresh_guard b (m_dry base) (TraceLockedEntry.shared_load rb b).
Proof.
  intro Snapshot. destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ true Snapshot eq_refl)
    as (eb & eo & sid & F & _ & _ & (Private & Read) & Own & _).
  eapply private_frame_guard; [exact Private|exact Own|]. intros jm Frame. exact (proj1 (Read jm Frame)).
Qed.

Theorem deadline_buffer_call points program call run n stop pid parent ep b base k te rb cfg i j previous actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> role_snapshot ep b rb cfg actors tasks None base ->
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (begin_cont k te)) (at_state run n) ->
  exists u out, (n <= u <= stop)%nat /\ private_span run pid n u /\ scan_regs out rb cfg i pid j previous /\ PTree.get _task out = Some (task_pointer cfg j) /\
    at_control pid parent ep b (m_dry base) (buffer_entry k out b cfg j) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Snapshot Regs Task Start.
  destruct (producer_buffer_path _ k te rb cfg i pid j previous b Linked Regs Task) as (Out & Pointer & Path).
  destruct (deadline_private_guarded_path _ _ _ _ n stop _ _ _ _ _ _ _ _ Linked Exec Healthy Time End
    (readable_shared _ _ _ _ _ _ _ Snapshot) Path Start) as (u & Order & Span & Next).
  exists u, (buffer_regs te b). exact (conj Order (conj Span (conj Out (conj Pointer Next)))).
Qed.

Theorem bounded_buffer_call points program call run n stop pid parent ep b base k te rb cfg i j previous actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> role_snapshot ep b rb cfg actors tasks None base ->
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (begin_cont k te)) (at_state run n) ->
  exists u out, (n <= u < stop)%nat /\ private_span run pid n u /\ scan_regs out rb cfg i pid j previous /\ PTree.get _task out = Some (task_pointer cfg j) /\
    at_control pid parent ep b (m_dry base) (buffer_entry k out b cfg j) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Snapshot Regs Task Start.
  destruct (deadline_buffer_call _ _ _ _ n stop pid parent ep b base k te rb cfg i j previous actors tasks
    Linked Exec Healthy Time (or_introl End) Snapshot Regs Task Start) as (u & out & Order & Post).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact (proj2 (proj2 (proj2 Post)))).
  exists u,out. split; [lia|exact Post].
Qed.

Theorem producer_locked_path program k te rb cfg i pid j previous :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  control_path (globalenv program) (Returnstate Vundef (buffer_cont k te))
    (Callstate (Ctypes.Internal TraceCall.trace_locked_fn) (put_trace_args rb cfg i pid j) (put_logged_cont k te)).
Proof.
  intros Linked (Run & _ & _ & Actor & Pid & _) Task.
  pose proof TraceCall.linked_trace_locked_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Address & Function).
  unfold buffer_cont, after_buffer, put_locked_call.
  next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  do 3 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := MainReapReport.call_types) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]| |exact Function|reflexivity]).
  - unfold MainReapReport.call_types.
    eapply eval_Econs with (v1 := ptr rb); [apply eval_Etempvar; exact Run|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.one); [constructor|reflexivity|].
    eapply eval_Econs with (v1 := actor_at cfg i); [apply eval_Etempvar; exact Actor|reflexivity|].
    eapply eval_Econs with (v1 := pid_result pid); [apply eval_Etempvar; exact Pid|reflexivity|].
    eapply eval_Econs with (v1 := task_pointer cfg j); [apply eval_Etempvar; exact Task|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Theorem bounded_put_count points program call run n stop pid parent ep b base k te rb cfg i j previous actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> role_snapshot ep b rb cfg actors tasks None base ->
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run n) ->
  exists read t index, (n <= read < t)%nat /\ (t < stop)%nat /\ count_read run read pid b (m_dry base) index /\
    at_control pid parent ep b (m_dry base) (put_trace_guard k te rb cfg i pid j b index) (at_state run t).
Proof.
  intros Linked Exec Healthy Time End Snapshot Regs Task Start.
  destruct (bounded_control_path _ _ _ _ n stop _ _ _ _ _ _ _ Linked Exec Healthy Time End
    (producer_locked_path _ k te rb cfg i pid j previous Linked Regs Task) Start) as (u & U & Locked).
  pose proof (TraceLockedEntry.trace_locked_acquire_path program (put_logged_cont k te) rb (Vint Int.one) (actor_at cfg i)
    (pid_result pid) (task_pointer cfg j) (Vint Int.zero) b Linked) as Path.
  destruct (bounded_guarded_path _ _ _ _ u stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (readable_shared _ _ _ _ _ _ _ Snapshot) Path Locked) as (v & V & Acquire).
  destruct (bounded_trace_acquire _ _ _ _ v stop pid parent ep b _ (put_logged_cont k te) rb _ _ _ _ _
    Linked Exec Healthy ltac:(lia) End Acquire) as (read & t & index & Order & Limit & Load & Guard).
  exists read, t, index. split; [lia|exact (conj Limit (conj Load Guard))].
Qed.
