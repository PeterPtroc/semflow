From SemFlow Require Import ProductionApply ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProductionControl ProductionExecution ProductionProducerLoop
  ProductionProducerPlan ProductionProducerRequest ProductionProducerScan ProductionPublish ProductionRoleEntry ProductionRoleHead ProductionSemop
  ProductionTaskLoads ProductionTraceAcquire ProductionTraceCall ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerSymbols SysV WorkerClight.
From SemFlow Require ClightLocal ConfigActors ConfigOwned ConfigReadPrefix ConfigTask ConfigTaskRefinement Input Ipc IpcMutexEntry
  IpcPublishEntry MainClosePublishCall MainReapProducer Observation ProductionComposition ProductionDiagnostics ProgramLink TraceCall.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)) (only parsing).
Local Notation args := MainClosePublishCall.publish_types.

Definition publish_invoke := Scall (Some _t'9) (Evar _ipc_publish (Tfunction args tint cc_default))
  [Etempvar _t'10 tint; Etempvar _t'11 tint; Econst_int Int.one tint].
Definition publish_fields := Ssequence (Sset _t'10 TraceCall.semid_expr)
  (Ssequence (Sset _t'11 (MainReapProducer.actor_field _type tint)) publish_invoke).
Definition put_logged := Sifthenelse (Ebinop Cop.Oeq (Etempvar _t'7 tint)
  (Eunop Cop.Oneg (Econst_int Int.one tint) tint) tint) (Sset _t'8 (Econst_int Int.one tint))
  (Ssequence publish_fields publish_check).
Definition put_logged_cont k te := Kcall (Some _t'7) produce_code empty_env te
  (Kseq put_logged (Kseq publish_failure (Kseq published (scan_cont k)))).
Definition publish_regs te sid a := PTree.set _t'11 (lane_word a)
  (PTree.set _t'10 (Vint sid) (PTree.set _t'7 (Vint Int.zero) te)).
Definition publish_guard rb sid cfg i a m := TraceCall.semid_load rb sid m /\ role_fields cfg i a m.

Theorem producer_publish_path program k te rb cfg i pid j previous sid a :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j previous ->
  scan_regs (publish_regs te sid a) rb cfg i pid j previous /\
  guarded_path (globalenv program) (publish_guard rb sid cfg i a)
    (Returnstate (Vint Int.zero) (put_logged_cont k te))
    (IpcPublishEntry.publish_begin (publish_return k (publish_regs te sid a)) sid (lane a) 1).
Proof.
  intros Linked Regs. split.
  { unfold publish_regs, scan_regs in *. repeat split; repeat rewrite PTree.gso by discriminate; tauto. }
  destruct Regs as (Run & _ & _ & Actor & _).
  pose proof MainClosePublishCall.linked_publish_symbol as Symbol. pose proof TraceCall.trace_linked_layout as Layout.
  pose proof MainReapProducer.linked_actor_fields as Fields. rewrite Linked in Symbol, Layout, Fields.
  destruct Symbol as (fn & Address & Function).
  unfold put_logged_cont, put_logged, publish_fields, publish_invoke.
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply TraceCall.eval_trace_semid_dry with (run := rb);
    [exact Layout|cbn [set_opttemp]; now rewrite PTree.gso by discriminate|
     match goal with H : publish_guard _ _ _ _ _ _ |- _ => exact (proj1 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply MainReapProducer.eval_actor_field with
    (z := 4) (ch := Mint32) (b := cfg) (ofs := actor_ofs i) (v := lane_word a);
    [exact (proj2 Fields)|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|reflexivity|
     match goal with H : publish_guard _ _ _ _ _ _ |- _ => exact (proj1 (proj2 H)) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := args) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]| |exact Function|reflexivity]).
  - unfold args. eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar; rewrite PTree.gso by discriminate; apply PTree.gss|reflexivity|].
    eapply eval_Econs with (v1 := lane_word a); [apply eval_Etempvar, PTree.gss|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.one); [constructor|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Theorem deadline_producer_publish points program call run n stop pid parent ep b base k te rb cfg i j previous actors tasks sid :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  scan_regs te rb cfg i pid j previous -> role_snapshot ep b rb cfg actors tasks None base ->
  TraceCall.semid_load rb sid (m_dry base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (put_logged_cont k te)) (at_state run n) ->
  exists publish, (n < publish <= stop)%nat /\
    batch_event run publish pid sid (publish_batch (lane (Znth i actors)) 1) Committed /\
    private_span run pid n publish /\
    after_commit run pid publish (fun u => exists out after,
    scan_regs out rb cfg i pid j previous /\ role_snapshot ep b rb cfg actors tasks None after /\
    TraceCall.semid_load rb sid (m_dry after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k out)) (at_state run u)).
Proof.
  intros Linked Exec Healthy Time End Cfg Index Size Regs Snapshot Load Start.
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ true Snapshot eq_refl)
    as (eb & eo & saved & F & -> & Err & (Private & Read) & Own & Back).
  assert (saved = sid) as -> by (pose proof (proj2 (Read base Own)); unfold TraceCall.semid_load in *; congruence).
  destruct (producer_publish_path _ k te rb cfg i pid j previous sid (Znth i actors) Linked Regs) as (Out & Path).
  assert (Guard : refresh_guard b (m_dry base) (publish_guard rb sid cfg i (Znth i actors))).
  { intros bytes m Import. split.
    - eapply private_frame_guard; [exact Private|exact Own| |exact Import]. intros jm Frame. exact (proj2 (Read jm Frame)).
    - exact (role_fields_refresh _ _ _ _ _ Cfg (role_field_loads _ _ _ _ _ _ _ _ _ Snapshot Index Size) bytes m Import). }
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Guard Path Start)
    as (t & T & Before & Call).
  destruct (deadline_publish _ _ _ _ t stop pid parent eb eo b base (publish_return k (publish_regs te sid (Znth i actors)))
    sid (lane (Znth i actors)) 1 F
    Linked Exec Healthy ltac:(lia) End (proj1 Snapshot) I Err Private ltac:(lia) Own Call)
    as (publish & Order & Event & Wait & Resume).
  exists publish. split; [lia|]. split; [exact Event|]. split; [exact (span_join _ _ _ _ _ Before Wait)|].
  intros limit Later Done. destruct (Resume limit Later Done) as (u & Limit & Tail & after & Valid & Frame & Returned).
  exists u. split; [exact Limit|]. split; [exact Tail|]. exists (publish_regs te sid (Znth i actors)),after.
  exact (conj Out (conj (Back after Valid Frame) (conj (proj2 (Read after Frame)) Returned))).
Qed.

Theorem bounded_producer_publish points program call run n stop pid parent ep b base k te rb cfg i j previous actors tasks sid :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  scan_regs te rb cfg i pid j previous -> role_snapshot ep b rb cfg actors tasks None base ->
  TraceCall.semid_load rb sid (m_dry base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (put_logged_cont k te)) (at_state run n) ->
  exists publish u out after, (n < publish < u)%nat /\ (u < stop)%nat /\
    batch_event run publish pid sid (publish_batch (lane (Znth i actors)) 1) Committed /\
    private_span run pid n publish /\ private_span run pid (S publish) u /\
    scan_regs out rb cfg i pid j previous /\ role_snapshot ep b rb cfg actors tasks None after /\
    TraceCall.semid_load rb sid (m_dry after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k out)) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Cfg Index Size Regs Snapshot Load Start.
  destruct (deadline_producer_publish _ _ _ _ n stop pid parent ep b base k te rb cfg i j previous actors tasks sid
    Linked Exec Healthy Time (or_introl End) Cfg Index Size Regs Snapshot Load Start) as (publish & Order & Event & Left & Resume).
  assert (publish <> stop) by (intro Eq; subst publish; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (u & T & Right & out & after & Post).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact (proj2 (proj2 (proj2 Post)))).
  exists publish,u,out,after. split; [lia|]. split; [lia|]. exact (conj Event (conj Left (conj Right Post))).
Qed.

(* The public task type and the private actor field are read from different
   cells. Compare them through the parser's positional correspondence. *)
Theorem assigned_entry_lane accepted conf records actors tasks i j job :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  0 <= i < 32 -> 0 <= j < Zlength tasks ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
  assigned_index (Input.pa_count conf) job = i -> lane (Znth i actors) = Input.task_kind job.
Proof.
  intros Prefix Index J (_ & _ & Kind & _ & Owner) Assigned.
  destruct (assignment_bounds _ _ _ _ _ Prefix) as (_ & Bounds & _).
  pose proof Prefix as (_ & _ & _ & _ & Match & _).
  assert (Range : 0 <= j < Zlength (Input.tasks records)) by (rewrite <- (Forall2_Zlength Match); lia).
  assert (Stored : ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) (Znth j (Input.tasks records)))
    by (eapply Forall2_Znth; [exact Match|exact J]).
  destruct Stored as (_ & _ & TypeOf & _ & Actual).
  set (real := Znth j (Input.tasks records)) in *.
  pose proof (Znth_In _ _ Range) as InList. fold real in InList.
  destruct (assigned_actor _ _ _ _ _ _ Prefix InList) as (_ & Key).
  assert (Bound : 0 <= assigned_index (Input.pa_count conf) real < 16).
  { rewrite Forall_forall in Bounds. apply Bounds. now apply in_map. }
  assert (Same : assigned_index (Input.pa_count conf) real = i).
  { rewrite Owner in Actual. change (ConfigOwned.size_word (assigned_index (Input.pa_count conf) job) =
      ConfigOwned.size_word (assigned_index (Input.pa_count conf) real)) in Actual.
    rewrite Assigned in Actual. unfold ConfigOwned.size_word in Actual. injection Actual as Eq.
    change (Int64.unsigned (Int64.repr i) =
      Int64.unsigned (Int64.repr (assigned_index (Input.pa_count conf) real))) in Eq.
    rewrite !Int64.unsigned_repr in Eq by rep_lia. lia. }
  rewrite Same in Key. rewrite Key. rewrite Kind in TypeOf. cbn [Input.kind].
  destruct (Input.task_kind job), (Input.task_kind real); congruence || discriminate.
Qed.

Definition put_through_log run stop pid parent ep b k rb cfg i actors tasks conf records (row : nat -> Observation.Milestone -> Prop) :=
  forall t base j job te previous sid index lock read,
    0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    job = Znth j (Input.tasks records) -> assigned_index (Input.pa_count conf) job = i -> lane (Znth i actors) = Input.task_kind job ->
    scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
    (lock < read < t)%nat -> (t < stop)%nat ->
    batch_event run lock pid sid (IpcMutexEntry.mutex_batch false) Committed -> count_read run read pid b (m_dry base) index ->
    role_snapshot ep b rb cfg actors tasks None base -> TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (logged_guard (put_cont k te) rb Int.zero (actor_at cfg i)
      (Int.repr (Z.pos pid)) (task_pointer cfg j) Int.zero sid b index) (at_state run t) ->
    exists request begin put na nb u out after,
      (t <= request < begin)%nat /\ (begin < put < u)%nat /\ (u < stop)%nat /\
      row request (Observation.RequestPut job) /\ batch_event run begin pid sid (begin_put_batch (Input.task_kind job)) Committed /\
      row put (Observation.Enqueue job na nb) /\ scan_regs out rb cfg i pid j previous /\
      role_snapshot ep b rb cfg actors tasks None after /\ TraceCall.semid_load rb sid (m_dry after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (put_logged_cont k out)) (at_state run u).

Theorem put_segment_after_log points program call run stop pid parent ep b k rb cfg i actors tasks accepted conf records row :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  put_through_log run stop pid parent ep b k rb cfg i actors tasks conf records row ->
  put_segment run stop pid parent ep b k rb cfg i actors tasks conf records row.
Proof.
  intros Linked Exec Healthy End Cfg Index Size Prefix Logged t base j job te previous sid index lock read
    J Match Job Assigned Regs Task Times Limit Lock Read Snapshot Load At.
  pose proof (assigned_entry_lane _ _ _ _ _ i j job Prefix ltac:(lia) J Match Assigned) as Lane.
  destruct (Logged t base j job te previous sid index lock read J Match Job Assigned Lane Regs Task Times Limit Lock Read Snapshot Load At)
    as (request & begin & put & na & nb & u & out & after & R & B & U & Req & Begin & Put & Saved & Frame & Semid & Returned).
  destruct (bounded_producer_publish _ _ _ _ u stop _ _ _ _ _ k out _ _ _ _ _ _ _ sid Linked Exec Healthy ltac:(lia)
    End Cfg Index Size Saved Frame Semid Returned) as (publish & v & regs & ready & P & V & Publish & _ & _ & Keep & Fresh & _ & Return).
  rewrite Lane in Publish. exists request, begin, put, publish, na, nb, v, regs, ready.
  split; [lia|]. split; [lia|]. split; [lia|].
  exact (conj Req (conj Begin (conj Put (conj Publish (conj Keep (conj Fresh Return)))))).
Qed.
