From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Errors Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionApply ClightControl ProcessCore ProductionConsumerLoop ProductionControl ProductionExecution
  ProductionLaneBatch ProductionPrivateSteps ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionTraceCall ProductionWorkerBound
  ProductionWorkerDispatch SysV WorkerClight.
From SemFlow Require ClightLocal ConfigActors Input MainBufferEntry MainMmap ProductionComposition ProductionDiagnostics
  ProgramLink TraceCall TraceLockedEntry WorkerGet.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation consume := WorkerGet.consume_code.

Definition get_body := match consumer_loop with Sloop body _ => body | _ => Sskip end.
Definition get_tail := match get_body with Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Definition get_test := match get_tail with Ssequence (Ssequence _ test) _ => test | _ => Sskip end.
Definition get_work := match get_tail with Ssequence _ work => work | _ => Sskip end.
Definition get_loop_cont k := Kloop1 get_body Sskip k.
Definition get_error := Sifthenelse (Ebinop Cop.Oeq (Etempvar _t'2 tint)
  (Eunop Cop.Oneg (Econst_int Int.one tint) tint) tint)
  (Sreturn (Some (Eunop Cop.Oneg (Econst_int Int.one tint) tint))) Sskip.
Definition get_begin_cont k x te := Kcall (Some _t'2) consume (consumer_env x) te
  (Kseq get_error (Kseq get_tail (get_loop_cont k))).
Definition get_cont k x te := Kcall (Some _t'5) consume (consumer_env x) te (Kseq get_test (Kseq get_work (get_loop_cont k))).
Definition get_entry k x te b a := Callstate (Ctypes.Internal WorkerGet.scoped_get)
  [ptr b; lane_word a; ptr x] (get_cont k x te).
Definition begin_regs te sid := PTree.set _t'27 (Vint sid) te.
Definition get_regs te b := PTree.set _t'26 (ptr b) (PTree.set _t'2 (Vint Int.zero) te).

Local Lemma get_shape : consumer_loop = Sloop get_body Sskip /\
  get_body = Ssequence Sskip (Ssequence (Ssequence (Ssequence (Sset _t'27 TraceCall.semid_expr)
    (Scall (Some _t'2) (Evar _ipc_begin_get (Tfunction [tint; tint] tint cc_default))
      [Etempvar _t'27 tint; Etempvar _type tint])) get_error) get_tail) /\
  get_tail = Ssequence (Ssequence (Ssequence (Sset _t'26 TraceLockedEntry.run_shared_expr) WorkerGet.get_call) get_test) get_work.
Proof. repeat split; reflexivity. Qed.

Local Lemma begin_symbol : match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) _ipc_begin_get = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal (lane_func BeginGet))
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

(* The consumer has a local Task in its environment, including at the later
   finish_get, lock and unlock calls. Both Run fields use the same layouts. *)
Lemma consumer_semid program ve te m rb sid :
  ProgramLink.linked = Some program -> PTree.get _run te = Some (ptr rb) -> TraceCall.semid_load rb sid m ->
  @Clight.eval_expr (globalenv program) ve te m TraceCall.semid_expr (Vint sid).
Proof.
  intros Linked Run Load. pose proof TraceCall.trace_linked_layout as Layout. rewrite Linked in Layout.
  change (TraceCall.semid_layout (globalenv program)) in Layout. unfold TraceCall.semid_layout in Layout.
  change (match PTree.get _Run (genv_cenv (globalenv program)) with
    | Some co => Ctypes.field_offset (globalenv program) _semid (co_members co) = OK (8, Full)
    | None => False end) in Layout.
  destruct (PTree.get _Run (genv_cenv (globalenv program))) as [co|] eqn:Composite; [|contradiction].
  eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.repr 8) (bf := Full).
  - change (Ptrofs.repr 8) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8)).
    eapply eval_Efield_struct with (ofs := Ptrofs.zero) (id := _Run) (co := co) (delta := 8);
      [|reflexivity|exact Composite|exact Layout].
    eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Ederef, eval_Etempvar; exact Run|now apply deref_loc_copy].
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity|exact Load].
Qed.

Lemma consumer_shared_ptr program ve te m rb b :
  ProgramLink.linked = Some program -> PTree.get _run te = Some (ptr rb) -> Mem.load Mptr m rb 0 = Some (ptr b) ->
  @Clight.eval_expr (globalenv program) ve te m TraceLockedEntry.run_shared_expr (ptr b).
Proof.
  intros Linked Run Read. pose proof MainMmap.linked_shared_offset as Layout. rewrite Linked in Layout.
  eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.zero) (bf := Full).
  - eapply MainBufferEntry.eval_at_zero with (tag := _Run) (attr := noattr); [reflexivity|exact Layout|].
    eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Ederef, eval_Etempvar; exact Run|now apply deref_loc_copy].
  - eapply deref_loc_value with (chunk := Mptr); [reflexivity|exact Read].
Qed.

Theorem consumer_begin_path program k x te rb cfg i a pid sid :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (begin_regs te sid) rb cfg i a pid /\ guarded_path (globalenv program) (TraceCall.semid_load rb sid)
    (loop_head k x te) (lane_call BeginGet (get_begin_cont k x (begin_regs te sid)) sid (lane a)).
Proof.
  intros Linked Regs. split.
  { unfold begin_regs, consumer_regs in *. repeat split; repeat rewrite PTree.gso by discriminate; tauto. }
  destruct Regs as (Run & _ & _ & Kind). pose proof begin_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Address & Function).
  unfold loop_head. rewrite (proj1 get_shape). next_guarded ltac:(apply ClightLocal.step_loop).
  rewrite (proj1 (proj2 get_shape)). next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). do 3 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply consumer_semid; eassumption).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := [tint; tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]| |exact Function|reflexivity]).
  - eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss|reflexivity|].
    eapply eval_Econs with (v1 := lane_word a); [apply eval_Etempvar; now rewrite PTree.gso by discriminate|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Definition get_reserved run pid parent ep b k rb cfg i a x actors tasks sid t base te :=
  consumer_regs te rb cfg i a pid /\ role_snapshot ep b rb cfg actors tasks (Some x) base /\
  TraceCall.semid_load rb sid (m_dry base) /\
  at_control pid parent ep b (m_dry base) (get_entry k x te b a) (at_state run t).

Theorem consumer_buffer_path program k x te rb cfg i a pid b :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (get_regs te b) rb cfg i a pid /\ guarded_path (globalenv program) (TraceLockedEntry.shared_load rb b)
    (Returnstate (Vint Int.zero) (get_begin_cont k x te)) (get_entry k x (get_regs te b) b a).
Proof.
  intros Linked Regs. split.
  { unfold get_regs, consumer_regs in *. repeat split; repeat rewrite PTree.gso by discriminate; tauto. }
  destruct Regs as (Run & _ & _ & Kind). pose proof WorkerGet.linked_consume_get_call as Symbol.
  pose proof MainBufferEntry.linked_layouts as Layout. rewrite Linked in Symbol, Layout.
  destruct Symbol as (_ & fn & Address & Function).
  unfold get_begin_cont, get_error. rewrite (proj2 (proj2 get_shape)).
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). do 3 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := ptr b); eapply consumer_shared_ptr with (rb := rb);
    [exact Linked|cbn [set_opttemp]; now rewrite PTree.gso by discriminate|assumption]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). unfold WorkerGet.get_call, WorkerGet.get_operands.
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := WorkerGet.get_types) (tyres := tbool) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]| |exact Function|reflexivity]).
  - unfold WorkerGet.get_types. eapply eval_Econs with (v1 := ptr b).
    + apply eval_Eaddrof. eapply MainBufferEntry.eval_at_zero; [reflexivity|exact (proj2 Layout)|].
      eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Ederef, eval_Etempvar, PTree.gss|now apply deref_loc_copy].
    + reflexivity.
    + eapply eval_Econs with (v1 := lane_word a);
        [apply eval_Etempvar; cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|reflexivity|].
      eapply eval_Econs with (v1 := ptr x); [apply eval_Eaddrof, eval_Evar_local, PTree.gss|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Theorem deadline_consumer_begin points program call run n stop pid parent ep b base k te rb cfg i a x actors tasks sid :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> x <> b ->
  consumer_at run pid parent ep b k rb cfg i a x actors tasks sid n base te ->
  exists begin, (n < begin <= stop)%nat /\
    batch_event run begin pid sid (begin_get_batch (lane a)) Committed /\
    private_span run pid n begin /\
    after_commit run pid begin (fun t => exists after out,
    get_reserved run pid parent ep b k rb cfg i a x actors tasks sid t after out).
Proof.
  intros Linked Exec Healthy Time End Slot (Regs & Snapshot & Load & Head).
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ false Snapshot (conj eq_refl Slot))
    as (eb & eo & saved & F & -> & Err & (Private & Read) & Own & Back).
  assert (saved = sid) as -> by (pose proof (proj2 (Read base Own)); unfold TraceCall.semid_load in *; congruence).
  destruct (consumer_begin_path _ k x te rb cfg i a pid sid Linked Regs) as (Out & Path).
  assert (Guard : refresh_guard b (m_dry base) (TraceCall.semid_load rb sid)).
  { eapply private_frame_guard; [exact Private|exact Own|]. intros jm Frame. exact (proj2 (Read jm Frame)). }
  destruct (deadline_private_guarded_path _ _ _ _ n stop _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Guard Path Head)
    as (u & U & Initial & Call).
  destruct (deadline_lane_batch _ _ _ _ u stop pid parent eb eo b base BeginGet (get_begin_cont k x (begin_regs te sid))
    sid (lane a) F Linked Exec Healthy ltac:(lia) End (proj1 Snapshot) I Err Private Own Call)
    as (begin & Order & Event & Wait & Resume).
  exists begin. split; [lia|]. split; [exact Event|]. split; [exact (span_join _ _ _ _ _ Initial Wait)|].
  intros limit Later Done. destruct (Resume limit Later Done) as (v & V & Returning & after & Valid & Frame & Returned).
  destruct (consumer_buffer_path _ k x _ rb cfg i a pid b Linked Out) as (Ready & Invoke).
  assert (Shared : refresh_guard b (m_dry after) (TraceLockedEntry.shared_load rb b)).
  { eapply private_frame_guard; [exact Private|exact Frame|]. intros jm Res. exact (proj1 (Read jm Res)). }
  destruct (deadline_private_guarded_path _ _ _ _ v limit _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) Done Shared Invoke Returned)
    as (t & T & InvokeSpan & Entry).
  exists t. split; [lia|]. split; [exact (span_join _ _ _ _ _ Returning InvokeSpan)|].
  exists after,(get_regs (begin_regs te sid) b).
  exact (conj Ready (conj (Back after Valid Frame) (conj (proj2 (Read after Frame)) Entry))).
Qed.

Theorem bounded_consumer_begin points program call run n stop pid parent ep b base k te rb cfg i a x actors tasks sid :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b ->
  consumer_at run pid parent ep b k rb cfg i a x actors tasks sid n base te ->
  exists begin t after out, (n < begin < t)%nat /\ (t < stop)%nat /\
    batch_event run begin pid sid (begin_get_batch (lane a)) Committed /\
    private_span run pid n begin /\
    private_span run pid (S begin) t /\
    get_reserved run pid parent ep b k rb cfg i a x actors tasks sid t after out.
Proof.
  intros Linked Exec Healthy Time End Slot Head.
  destruct (deadline_consumer_begin _ _ _ _ n stop pid parent ep b base k te rb cfg i a x actors tasks sid
    Linked Exec Healthy Time (or_introl End) Slot Head) as (begin & Order & Event & Left & Resume).
  assert (begin <> stop) by (intro Eq; subst begin; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (t & T & Right & after & out & Post).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact (proj2 (proj2 (proj2 Post)))).
  exists begin,t,after,out. split; [lia|]. split; [lia|]. exact (conj Event (conj Left (conj Right Post))).
Qed.
