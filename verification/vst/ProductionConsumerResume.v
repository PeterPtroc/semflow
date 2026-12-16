From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl IpcMutexEntry ProcessCore ProductionConsumerBegin ProductionConsumerLog
  ProductionConsumerLoop ProductionConsumerRoutes ProductionRoleEntry ProductionRoleHead ProductionWorkerDispatch WorkerClight.
From SemFlow Require ClightLocal Input MainReapReport ProductionBufferCheck ProgramLink TraceCall TraceRecordWrite
  TraceUnlock WorkerGet WorkerResult.

Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation consume := WorkerGet.consume_code.
Local Notation value j := (Int.repr (Input.task_value j)).
Local Notation result j := (Int.repr (Input.process_task j)).

Definition post := right_stmt work_tail.
Definition final_test := right_stmt post.
Definition try_unlock := right_stmt (left_stmt post).
Definition try_again := right_stmt (left_stmt (left_stmt post)).
Definition try_done := right_stmt (left_stmt (left_stmt (left_stmt post))).
Definition unlock_tail k := Kseq final_test (get_loop_cont k).
Definition again_tail k := Kseq try_unlock (unlock_tail k).
Definition done_tail k := Kseq try_again (again_tail k).
Definition lock_cont k x te := Kcall (Some _t'11) consume (consumer_env x) te (Kseq try_done (done_tail k)).
Definition done_cont k x te := Kcall (Some _t'13) consume (consumer_env x) te
  (Kseq (right_stmt (otherwise try_done)) (done_tail k)).
Definition again_cont k x te := Kcall (Some _t'15) consume (consumer_env x) te
  (Kseq (right_stmt (otherwise try_again)) (again_tail k)).
Definition resume_cont k x te := Kcall (Some _t'17) consume (consumer_env x) te
  (Kseq (right_stmt (otherwise try_unlock)) (unlock_tail k)).

Definition lock_regs te sid job := PTree.set _t'19 (Vint sid) (PTree.set _result (Vint (result job))
  (PTree.set _t'20 (Vint (value job)) (PTree.set _t'9 (Vint Int.zero) (PTree.set _t'10 (Vint Int.zero) te)))).
Definition done_regs te := PTree.set _t'11 (Vint Int.zero) te.
Definition again_regs te := PTree.set _t'12 (Vint Int.zero) (PTree.set _t'13 (Vint Int.zero) te).
Definition resume_regs te sid := PTree.set _t'18 (Vint sid) (PTree.set _t'14 (Vint Int.zero) (PTree.set _t'15 (Vint Int.zero) te)).
Definition next_regs te := PTree.set _t'16 (Vint Int.zero) (PTree.set _t'17 (Vint Int.zero) te).
Definition calculation_reads rb sid x job m := TraceCall.semid_load rb sid m /\ Mem.load Mint32 m x 12 = Some (Vint (value job)).

Local Lemma value_read program te m x job : ProgramLink.linked = Some program ->
  Mem.load Mint32 m x 12 = Some (Vint (value job)) ->
  @Clight.eval_expr (globalenv program) (consumer_env x) te m (Efield (Evar _task (Tstruct _Task noattr)) _value tint)
    (Vint (value job)).
Proof.
  intros Linked Read. pose proof ProductionBufferCheck.linked_copy_layout as Layout. rewrite Linked in Layout.
  destruct Layout as (_ & _ & _ & _ & _ & Member & _).
  change (TraceRecordWrite.member_at (globalenv program) _Task _value 12) in Member.
  unfold TraceRecordWrite.member_at in Member.
  destruct (PTree.get _Task (genv_cenv (globalenv program))) as [co|] eqn:Composite; [|contradiction].
  eapply eval_Elvalue with (loc := x) (ofs := Ptrofs.add Ptrofs.zero (Ptrofs.repr 12)) (bf := Full).
  - eapply eval_Efield_struct with (co := co) (delta := 12); [|reflexivity|exact Composite|exact Member].
    eapply eval_Elvalue with (bf := Full); [apply eval_Evar_local, PTree.gss|now apply deref_loc_copy].
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity|exact Read].
Qed.

Ltac mutex_call Address Function fn sid :=
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|global_callee fn Address|eapply eval_Econs with (v1 := Vint sid);
      [apply eval_Etempvar, PTree.gss|reflexivity|constructor]|exact Function|reflexivity]); apply rt1n_refl.

Theorem calculation_path program k x te rb cfg i a pid sid job :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (lock_regs te sid job) rb cfg i a pid /\
  PTree.get _result (lock_regs te sid job) = Some (Vint (result job)) /\
  guarded_path (globalenv program) (calculation_reads rb sid x job)
    (Returnstate (Vint Int.zero) (pause_cont k x te)) (at_mutex (lock_cont k x (lock_regs te sid job)) false sid).
Proof.
  intros Linked Regs. split; [unfold lock_regs; keep_consumer_regs|].
  split; [unfold lock_regs; rewrite PTree.gso by discriminate; apply PTree.gss|].
  destruct Regs as (Run & Actor & Pid & Kind). pose proof TraceCall.linked_lock_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Address & Function). unfold pause_cont, delay_tail. guarded_success.
  next_guarded save_success. next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded saved_success.
  next_guarded ltac:(apply ClightLocal.step_skip_seq). change work_tail with (Ssequence WorkerResult.calculate post).
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply value_read with (job := job);
    [exact Linked|match goal with H : calculation_reads _ _ _ _ _ |- _ => exact (proj2 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint (result job));
    eapply eval_Ebinop with (v1 := Vint (Int.mul (Int.repr 2) (value job))) (v2 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint (Int.repr 2)) (v2 := Vint (value job));
     [constructor|apply eval_Etempvar, PTree.gss|reflexivity]|constructor|]).
  - change (Some (Vint (Int.add (Int.mul (Int.repr 2) (value job)) (Int.repr 1))) = Some (Vint (result job))).
    now rewrite mul_repr, add_repr.
  - next_guarded ltac:(apply ClightLocal.step_skip_seq). do 5 (next_guarded ltac:(apply ClightLocal.step_seq)).
    next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply consumer_semid with (rb := rb);
      [exact Linked|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|
        match goal with H : calculation_reads _ _ _ _ _ |- _ => exact (proj1 H) end]).
    next_guarded ltac:(apply ClightLocal.step_skip_seq). mutex_call Address Function fn sid.
Qed.

Theorem done_path program k x te rb cfg i a pid job :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  PTree.get _result te = Some (Vint (result job)) ->
  consumer_regs (done_regs te) rb cfg i a pid /\ control_path (globalenv program)
    (Returnstate (Vint Int.zero) (lock_cont k x te)) (work_call (done_cont k x (done_regs te)) rb cfg i pid (ptr x) 4 (result job)).
Proof.
  intros Linked Regs Result. split; [unfold done_regs; keep_consumer_regs|].
  destruct Regs as (Run & Actor & Pid & Kind). unfold lock_cont. return_success. next_control test_success.
  next_control ltac:(apply ClightLocal.step_seq).
  work_log_call Linked rb cfg i pid Run Actor Pid 4 (ptr x) (result job)
    ltac:(apply eval_Eaddrof, eval_Evar_local, PTree.gss) ltac:(use_saved Result).
Qed.

Theorem again_path program k x te rb cfg i a pid :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (again_regs te) rb cfg i a pid /\ control_path (globalenv program)
    (Returnstate (Vint Int.zero) (done_cont k x te)) (work_call (again_cont k x (again_regs te)) rb cfg i pid nullval 2 Int.zero).
Proof.
  intros Linked Regs. split; [unfold again_regs; keep_consumer_regs|].
  destruct Regs as (Run & Actor & Pid & Kind). unfold done_cont, done_tail. return_success.
  next_control save_success. next_control ltac:(apply ClightLocal.step_skip_seq). next_control saved_success.
  next_control ltac:(apply ClightLocal.step_seq).
  work_log_call Linked rb cfg i pid Run Actor Pid 2 nullval Int.zero
    ltac:(eapply eval_Ecast with (v1 := Vint Int.zero); [constructor|reflexivity]) ltac:(constructor).
Qed.

Theorem resume_path program k x te rb cfg i a pid sid :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (resume_regs te sid) rb cfg i a pid /\ guarded_path (globalenv program) (TraceCall.semid_load rb sid)
    (Returnstate (Vint Int.zero) (again_cont k x te)) (at_mutex (resume_cont k x (resume_regs te sid)) true sid).
Proof.
  intros Linked Regs. split; [unfold resume_regs; keep_consumer_regs|].
  destruct Regs as (Run & Actor & Pid & Kind). pose proof TraceUnlock.linked_unlock_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Address & Function). unfold again_cont, again_tail. guarded_success.
  next_guarded save_success. next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded saved_success.
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply consumer_semid with (rb := rb);
    [exact Linked|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|assumption]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). mutex_call Address Function fn sid.
Qed.

Theorem next_path program k x te rb cfg i a pid :
  consumer_regs te rb cfg i a pid -> consumer_regs (next_regs te) rb cfg i a pid /\ control_path (globalenv program)
    (Returnstate (Vint Int.zero) (resume_cont k x te)) (loop_head k x (next_regs te)).
Proof.
  intros Regs. split; [unfold next_regs; keep_consumer_regs|].
  unfold resume_cont, unlock_tail, get_loop_cont. return_success.
  next_control save_success. next_control ltac:(apply ClightLocal.step_skip_seq). next_control saved_success.
  next_control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
  next_control ltac:(apply ClightLocal.step_skip_loop2). apply rt1n_refl.
Qed.
