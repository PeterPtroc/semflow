From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionApply ClightControl ProcessCore ProductionControl ProductionExecution ProductionLaneBatch
  ProductionProducerLoop ProductionProducerPlan ProductionProducerPublish ProductionProducerRequest ProductionProducerScan
  ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionTaskLoads ProductionTraceAcquire ProductionTraceCall
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerSymbols SysV WorkerClight.
From SemFlow Require ClightLocal ConfigActors ConfigOwned ConfigReadPrefix ConfigTask ConfigTaskRefinement Input Ipc IpcMutexEntry
  MainReapProducer Observation ProductionComposition ProductionDiagnostics ProgramLink TraceCall.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)) (only parsing).

Definition begin_check := Sset _t'5 (Ecast (Ebinop Cop.Oeq (Etempvar _t'6 tint)
  (Eunop Cop.Oneg (Econst_int Int.one tint) tint) tint) tbool).
Definition begin_cont k te := Kcall (Some _t'6) produce_code empty_env te
  (Kseq begin_check (Kseq begin_failure (Kseq put_operation (scan_cont k)))).
Definition begin_regs te sid a := PTree.set _t'14 (lane_word a) (PTree.set _t'13 (Vint sid)
  (PTree.set _t'3 (Vint Int.zero) (PTree.set _t'4 (Vint Int.zero) te))).

Local Lemma begin_shape : begin_put = Sifthenelse (Etempvar _t'3 tint) (Sset _t'5 (Econst_int Int.one tint))
  (Ssequence (Ssequence (Sset _t'13 TraceCall.semid_expr)
    (Ssequence (Sset _t'14 (MainReapProducer.actor_field _type tint))
      (Scall (Some _t'6) (Evar _ipc_begin_put (Tfunction [tint; tint] tint cc_default))
        [Etempvar _t'13 tint; Etempvar _t'14 tint]))) begin_check).
Proof. reflexivity. Qed.

Local Lemma begin_symbol : match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) _ipc_begin_put = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal (lane_func BeginPut))
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Theorem producer_begin_path program k te rb cfg i pid j previous sid a :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  scan_regs (begin_regs te sid a) rb cfg i pid j previous /\ PTree.get _task (begin_regs te sid a) = Some (task_pointer cfg j) /\
  guarded_path (globalenv program) (publish_guard rb sid cfg i a)
    (Returnstate (Vint Int.zero) (put_cont k te))
    (lane_call BeginPut (begin_cont k (begin_regs te sid a)) sid (lane a)).
Proof.
  intros Linked Regs Task. split.
  { unfold begin_regs, scan_regs in *. repeat split; repeat rewrite PTree.gso by discriminate; tauto. }
  split; [unfold begin_regs; now rewrite !PTree.gso by discriminate|].
  destruct Regs as (Run & _ & _ & Actor & _).
  pose proof begin_symbol as Symbol. pose proof TraceCall.trace_linked_layout as Layout.
  pose proof MainReapProducer.linked_actor_fields as Fields. rewrite Linked in Symbol, Layout, Fields.
  destruct Symbol as (fn & Address & Function).
  unfold put_cont, put_check, put_resume. rewrite begin_shape.
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); eapply eval_Ecast with (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity]).
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply TraceCall.eval_trace_semid_dry with (run := rb);
    [exact Layout|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|
     match goal with H : publish_guard _ _ _ _ _ _ |- _ => exact (proj1 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply MainReapProducer.eval_actor_field with
    (z := 4) (ch := Mint32) (b := cfg) (ofs := actor_ofs i) (v := lane_word a);
    [exact (proj2 Fields)|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|reflexivity|
     match goal with H : publish_guard _ _ _ _ _ _ |- _ => exact (proj1 (proj2 H)) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [tint; tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]| |exact Function|reflexivity]).
  - eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar; rewrite PTree.gso by discriminate; apply PTree.gss|reflexivity|].
    eapply eval_Econs with (v1 := lane_word a); [apply eval_Etempvar, PTree.gss|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Theorem deadline_producer_begin points program call run n stop pid parent ep b base k te rb cfg i j previous actors tasks sid :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  role_snapshot ep b rb cfg actors tasks None base -> TraceCall.semid_load rb sid (m_dry base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (put_cont k te)) (at_state run n) ->
  exists begin, (n < begin <= stop)%nat /\
    batch_event run begin pid sid (begin_put_batch (lane (Znth i actors))) Committed /\
    private_span run pid n begin /\
    after_commit run pid begin (fun u => exists out after,
    scan_regs out rb cfg i pid j previous /\ PTree.get _task out = Some (task_pointer cfg j) /\
    role_snapshot ep b rb cfg actors tasks None after /\ TraceCall.semid_load rb sid (m_dry after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (begin_cont k out)) (at_state run u)).
Proof.
  intros Linked Exec Healthy Time End Cfg Index Size Regs Task Snapshot Load Start.
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ true Snapshot eq_refl)
    as (eb & eo & saved & F & -> & Err & (Private & Read) & Own & Back).
  assert (saved = sid) as -> by (pose proof (proj2 (Read base Own)); unfold TraceCall.semid_load in *; congruence).
  destruct (producer_begin_path _ k te rb cfg i pid j previous sid (Znth i actors) Linked Regs Task) as (Out & Pointer & Path).
  assert (Guard : refresh_guard b (m_dry base) (publish_guard rb sid cfg i (Znth i actors))).
  { intros bs m Import. split.
    - eapply private_frame_guard; [exact Private|exact Own| |exact Import]. intros jm Frame. exact (proj2 (Read jm Frame)).
    - exact (role_fields_refresh _ _ _ _ _ Cfg (role_field_loads _ _ _ _ _ _ _ _ _ Snapshot Index Size) bs m Import). }
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Guard Path Start)
    as (t & T & Before & Call).
  destruct (deadline_lane_batch _ _ _ _ t stop pid parent eb eo b base BeginPut (begin_cont k (begin_regs te sid (Znth i actors)))
    sid (lane (Znth i actors)) F Linked Exec Healthy ltac:(lia) End (proj1 Snapshot) I Err Private Own Call)
    as (begin & Order & Event & Wait & Resume).
  exists begin. split; [lia|]. split; [exact Event|]. split; [exact (span_join _ _ _ _ _ Before Wait)|].
  intros limit Later Done. destruct (Resume limit Later Done) as (u & Limit & Tail & after & Valid & Frame & Returned).
  exists u. split; [exact Limit|]. split; [exact Tail|]. exists (begin_regs te sid (Znth i actors)),after.
  exact (conj Out (conj Pointer (conj (Back after Valid Frame) (conj (proj2 (Read after Frame)) Returned)))).
Qed.

Theorem bounded_producer_begin points program call run n stop pid parent ep b base k te rb cfg i j previous actors tasks sid :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  role_snapshot ep b rb cfg actors tasks None base -> TraceCall.semid_load rb sid (m_dry base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (put_cont k te)) (at_state run n) ->
  exists begin u out after, (n < begin < u)%nat /\ (u < stop)%nat /\
    batch_event run begin pid sid (begin_put_batch (lane (Znth i actors))) Committed /\
    private_span run pid n begin /\ private_span run pid (S begin) u /\
    scan_regs out rb cfg i pid j previous /\ PTree.get _task out = Some (task_pointer cfg j) /\
    role_snapshot ep b rb cfg actors tasks None after /\ TraceCall.semid_load rb sid (m_dry after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (begin_cont k out)) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Cfg Index Size Regs Task Snapshot Load Start.
  destruct (deadline_producer_begin _ _ _ _ n stop pid parent ep b base k te rb cfg i j previous actors tasks sid
    Linked Exec Healthy Time (or_introl End) Cfg Index Size Regs Task Snapshot Load Start) as (begin & Order & Event & Left & Resume).
  assert (begin <> stop) by (intro Eq; subst begin; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (u & T & Right & out & after & Post).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 Post))))).
  exists begin,u,out,after. split; [lia|]. split; [lia|]. exact (conj Event (conj Left (conj Right Post))).
Qed.
