From SemFlow Require Import ProductionPrivateProgress ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionDelayStack
  ProductionExecution ProductionMutexEntry ProductionProducerRequest ProductionProducerScan ProductionRoleEntry
  ProductionRoleHead ProductionSleepSchedule ProductionTaskLoads ProductionWorkerBound ProductionWorkerDispatch
  ProductionWorkerStartup ProductionWorkerSymbols WorkerClight.
From SemFlow Require ClightLocal ConfigActors Input MainReapProducer MainReapReport ProductionComposition
  ProductionDiagnostics ProductionProgress ProgramLink TraceRecordWrite WorkerDelay.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation scoped := (ProgramLink.renamed_global WorkerClight.prog (ProgramLink.ceiling ProgramLink.units) 6).
Definition work_ms a := Input.work_ms (ConfigActors.actor_delay a).
Definition work_check := Sset _t'1 (Ecast (Ebinop Cop.Oeq (Etempvar _t'2 tint)
  (Eunop Cop.Oneg (Econst_int Int.one tint) tint) tint) tbool).
Definition work_next := Sifthenelse (Etempvar _t'1 tint) (Sset _t'3 (Econst_int Int.one tint))
  (Ssequence put_log put_check).
Definition work_regs te a := PTree.set _t'15 (work_word a) te.
Definition work_cont k te a := Kcall (Some _t'2) produce_code empty_env (work_regs te a)
  (Kseq work_check (Kseq work_next (put_resume k))).
Definition delayed_regs te a := first_log_regs (PTree.set _t'2 (Vint Int.zero) (work_regs te a)).

Local Lemma work_member : match ProgramLink.linked with Some program =>
  TraceRecordWrite.member_at (globalenv program) _Actor _work_ms 16 | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma work_shape : work_delay = Ssequence (Ssequence (Sset _t'15 (MainReapProducer.actor_field _work_ms tint))
  (Scall (Some _t'2) (Evar (scoped _delay_ms) (Tfunction [tint] tint cc_default)) [Etempvar _t'15 tint])) work_check.
Proof. reflexivity. Qed.

Theorem work_call_path program k te rb cfg i pid j a :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j true ->
  guarded_path (globalenv program) (role_fields cfg i a) (scan_match k te)
    (delay_call (work_cont k te a) (work_ms a)).
Proof.
  intros Linked (_ & _ & _ & Actor & _ & _ & Prev).
  pose proof ProductionWorkerDispatch.linked_startup as Link. pose proof work_member as Member.
  rewrite Linked in Link, Member. destruct Link as (_ & fn & Symbol & Callee).
  unfold scan_match. rewrite ProductionProducerRequest.matched_shape, work_shape.
  do 4 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [apply eval_Etempvar; exact Prev|reflexivity]).
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply MainReapProducer.eval_actor_field with
    (z := 16) (ch := Mint32) (b := cfg) (ofs := actor_ofs i) (v := work_word a);
    [exact Member|exact Actor|reflexivity|match goal with H : role_fields _ _ _ _ |- _ => exact (proj2 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Symbol]|now apply deref_loc_reference]|
      eapply eval_Econs with (v1 := work_word a); [apply eval_Etempvar, PTree.gss|reflexivity|constructor]|
      exact Callee|reflexivity]).
  apply rt1n_refl.
Qed.

Local Ltac kept H := apply eval_Etempvar; cbn [set_opttemp]; unfold work_regs;
  repeat rewrite PTree.gso by discriminate; exact H.
Theorem delayed_put_path program k te rb cfg i pid j a :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j true ->
  PTree.get _task te = Some (task_pointer cfg j) ->
  control_path (globalenv program) (Returnstate (Vint Int.zero) (work_cont k te a))
    (put_request k (delayed_regs te a) rb cfg i pid j).
Proof.
  intros Linked (Run & _ & _ & Actor & Pid & _ & _) Task.
  pose proof MainReapReport.linked_reap_symbols as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (status & fn & _ & _ & Address & Function).
  unfold work_cont, work_check, work_next. next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); eapply eval_Ecast with (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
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
    eapply eval_Econs with (v1 := Vptr rb Ptrofs.zero); [kept Run|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|].
    eapply eval_Econs with (v1 := actor_at cfg i); [kept Actor|reflexivity|].
    eapply eval_Econs with (v1 := pid_result pid); [kept Pid|reflexivity|].
    eapply eval_Econs with (v1 := task_pointer cfg j); [kept Task|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Definition request_regs (previous : bool) te a := if previous then delayed_regs te a else first_log_regs te.
Lemma request_keeps_cursor previous te rb cfg i pid j a :
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  let out := request_regs previous te a in
  scan_regs out rb cfg i pid j previous /\ PTree.get _task out = Some (task_pointer cfg j).
Proof.
  intros Regs Task. destruct previous; unfold request_regs, delayed_regs, first_log_regs, work_regs, scan_regs in *;
    repeat rewrite PTree.gso by discriminate; auto.
Qed.

Theorem deadline_matched_request points program call run n stop pid parent ep b base k te rb cfg i j actors tasks previous :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= work_ms (Znth i actors) <= 3000 -> role_snapshot ep b rb cfg actors tasks None base ->
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  at_control pid parent ep b (m_dry base) (scan_match k te) (at_state run n) ->
  let a := Znth i actors in let out := request_regs previous te a in
  exists q after, (n <= q <= stop)%nat /\ no_commit run pid n q /\
    (previous = true -> WorkerDelay.ns_ms (work_ms a) <= run_time run q - run_time run n) /\
    role_snapshot ep b rb cfg actors tasks None after /\
    at_control pid parent ep b (m_dry after) (put_request k out rb cfg i pid j) (at_state run q).
Proof.
  intros Linked Exec Healthy Time End Cfg Index Size Delay Snapshot Regs Task At a out.
  assert (Clock : forall s t, (s <= t)%nat -> run_time run s <= run_time run t)
    by (intros s t; exact (ProductionProgress.execution_clock_monotone _ _ _ _ _ _ Exec)).
  destruct previous.
  - pose proof (role_field_loads _ _ _ _ _ _ _ _ _ Snapshot Index Size) as Fields.
    destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End
      (role_fields_refresh _ _ _ _ _ Cfg Fields) (work_call_path _ k _ _ _ _ _ _ a Linked Regs) At) as (s & S & Pre & Call).
    destruct (deadline_snapshot_delay _ _ _ _ s stop _ _ _ _ _ _ _ _ _ (work_cont k te a) (work_ms a)
      Linked Exec Healthy ltac:(lia) End Delay Snapshot Call) as (t & after & T & Quiet & Elapsed & Back & Return).
    destruct (progress_path _ _ _ _ _ _ t _ _ _ _ _ (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) (proj2 T)
      (delayed_put_path _ k _ _ _ _ _ _ a Linked Regs Task) Return) as (q & Q & Cut & Post & Request).
    exists q, after. split; [lia|].
    split; [exact (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Pre) (quiet_join _ _ _ _ _ Quiet (quiet_private _ _ _ _ Post)))|]. split.
    + intro. pose proof (Clock n s ltac:(lia)). pose proof (Clock t q ltac:(lia)). lia.
    + exact (conj Back Request).
  - destruct (progress_path _ _ _ _ _ _ n _ _ _ _ _ (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) Time
      (first_put_path _ k _ _ _ _ _ _ Linked Regs Task) At) as (q & Q & Cut & Post & Request).
    exists q,base. split; [lia|]. split; [exact (quiet_private _ _ _ _ Post)|].
    split; [intros Eq; discriminate Eq|exact (conj Snapshot Request)].
Qed.

Theorem bounded_matched_request points program call run n stop pid parent ep b base k te rb cfg i j actors tasks previous :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= work_ms (Znth i actors) <= 3000 -> role_snapshot ep b rb cfg actors tasks None base ->
  scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
  at_control pid parent ep b (m_dry base) (scan_match k te) (at_state run n) ->
  let a := Znth i actors in let out := request_regs previous te a in
  exists q after, (n <= q < stop)%nat /\ no_commit run pid n q /\
    (previous = true -> WorkerDelay.ns_ms (work_ms a) <= run_time run q - run_time run n) /\
    role_snapshot ep b rb cfg actors tasks None after /\
    at_control pid parent ep b (m_dry after) (put_request k out rb cfg i pid j) (at_state run q) /\
    put_acquired run q stop pid parent ep b k out rb cfg i j actors tasks.
Proof.
  intros Linked Exec Healthy Time End Cfg Index Size Delay Snapshot Regs Task At a out.
  destruct (deadline_matched_request _ _ _ _ n stop pid parent ep b base k te rb cfg i j actors tasks previous
    Linked Exec Healthy Time (or_introl End) Cfg Index Size Delay Snapshot Regs Task At)
    as (q & after & T & Quiet & Elapsed & Back & Request).
  assert (q <> stop) by (intro Eq; subst q; apply End; eapply control_running; exact Request).
  exists q,after. split; [lia|]. refine (conj Quiet (conj Elapsed (conj Back (conj Request _)))).
  eapply bounded_put_request; [exact Linked|exact Exec|exact Healthy|lia|exact End|exact Back|exact Request].
Qed.
