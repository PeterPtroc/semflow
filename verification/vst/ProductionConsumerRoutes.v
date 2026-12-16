From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Memdata Values.
From SemFlow Require Import ClightControl ProcessCore ProductionConsumerBegin ProductionConsumerLog ProductionConsumerLoop
  ProductionDelayStack ProductionLaneBatch ProductionRoleEntry ProductionRoleHead ProductionWorkerDispatch WorkerClight.
From SemFlow Require ClightLocal ConfigActors Input MainReapProducer MainReapReport ProductionConsumerClose
  ProductionProducerDelay ProgramLink TraceCall WorkerGet.

Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation consume := WorkerGet.consume_code.

Definition left_stmt s := match s with Ssequence l _ => l | _ => Sskip end.
Definition right_stmt s := match s with Ssequence _ r => r | _ => Sskip end.
Definition otherwise s := match s with Sifthenelse _ _ r => r | _ => Sskip end.
Definition work_tail := right_stmt get_work.
Definition failed_delay := right_stmt (left_stmt get_work).
Definition try_delay := right_stmt (left_stmt (left_stmt get_work)).
Definition try_finish := right_stmt (left_stmt (left_stmt (left_stmt get_work))).
Definition delay_tail k := Kseq failed_delay (Kseq work_tail (get_loop_cont k)).
Definition finish_tail k := Kseq try_delay (delay_tail k).
Definition taken_cont k x te := Kcall (Some _t'6) consume (consumer_env x) te (Kseq try_finish (finish_tail k)).
Definition finish_cont k x te := Kcall (Some _t'8) consume (consumer_env x) te
  (Kseq (right_stmt (otherwise try_finish)) (finish_tail k)).
Definition pause_cont k x te := Kcall (Some _t'10) consume (consumer_env x) te
  (Kseq (right_stmt (otherwise try_delay)) (delay_tail k)).
Definition taken_regs te := PTree.set _t'5 (Vint Int.one) te.
Definition finish_regs te sid := PTree.set _t'22 (Vint sid) (PTree.set _t'6 (Vint Int.zero) te).
Definition pause_regs te a := PTree.set _t'21 (work_word a) (PTree.set _t'7 (Vint Int.zero) (PTree.set _t'8 (Vint Int.zero) te)).

Local Lemma finish_symbol : match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) _ipc_finish_get = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal (lane_func FinishGet))
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Ltac keep_consumer_regs := unfold consumer_regs in *; repeat split; repeat rewrite PTree.gso by discriminate; tauto.
Ltac use_saved H := apply eval_Etempvar; cbn [set_opttemp]; repeat rewrite PTree.gso by discriminate; exact H.
Ltac return_success := next_control ltac:(apply ClightLocal.step_returnstate); next_control ltac:(apply ClightLocal.step_skip_seq).
Ltac guarded_success := next_guarded ltac:(apply ClightLocal.step_returnstate); next_guarded ltac:(apply ClightLocal.step_skip_seq).
Ltac check_success := eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
  [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity].
Ltac test_success := eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero); [check_success|reflexivity].
Ltac save_success := eapply ClightLocal.step_set with (v := Vint Int.zero);
  eapply eval_Ecast with (v1 := Vint Int.zero); [check_success|reflexivity].
Ltac saved_success := eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
  [apply eval_Etempvar, PTree.gss|reflexivity].
Ltac global_callee fn Address := eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
  [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference].
Ltac work_log_call Linked rb cfg i pid Run Actor Pid ev task result TaskEval ResultEval :=
  let Symbol := fresh in let fn := fresh in let Address := fresh in let Function := fresh in
  pose proof TraceCall.linked_trace_locked_symbol as Symbol; rewrite Linked in Symbol; destruct Symbol as (fn & Address & Function);
  next_control ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := MainReapReport.call_types)
    (tyres := tint) (cconv := cc_default); [reflexivity|global_callee fn Address| |exact Function|reflexivity]);
  [unfold MainReapReport.call_types;
    eapply eval_Econs with (v1 := ptr rb); [use_saved Run|reflexivity|];
    eapply eval_Econs with (v1 := Vint (Int.repr ev)); [constructor|reflexivity|];
    eapply eval_Econs with (v1 := actor_at cfg i); [use_saved Actor|reflexivity|];
    eapply eval_Econs with (v1 := pid_result pid); [use_saved Pid|reflexivity|];
    eapply eval_Econs with (v1 := task); [TaskEval|reflexivity|];
    eapply eval_Econs with (v1 := Vint result); [ResultEval|reflexivity|constructor]
  |apply rt1n_refl].

Theorem taken_path program k x te rb cfg i a pid :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (taken_regs te) rb cfg i a pid /\ control_path (globalenv program)
    (Returnstate (Vint Int.one) (get_cont k x te)) (work_call (taken_cont k x (taken_regs te)) rb cfg i pid (ptr x) 3 Int.zero).
Proof.
  intros Linked Regs. split; [unfold taken_regs; keep_consumer_regs|].
  destruct Regs as (Run & Actor & Pid & Kind). unfold get_cont. rewrite ProductionConsumerClose.close_shape.
  return_success. next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Eunop with (v1 := Vint Int.one); [apply eval_Etempvar, PTree.gss|reflexivity]|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq). do 4 (next_control ltac:(apply ClightLocal.step_seq)).
  work_log_call Linked rb cfg i pid Run Actor Pid 3 (ptr x) Int.zero
    ltac:(apply eval_Eaddrof, eval_Evar_local, PTree.gss) ltac:(constructor).
Qed.

Theorem finish_path program k x te rb cfg i a pid sid :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (finish_regs te sid) rb cfg i a pid /\ guarded_path (globalenv program) (TraceCall.semid_load rb sid)
    (Returnstate (Vint Int.zero) (taken_cont k x te)) (lane_call FinishGet (finish_cont k x (finish_regs te sid)) sid (lane a)).
Proof.
  intros Linked Regs. split; [unfold finish_regs; keep_consumer_regs|].
  destruct Regs as (Run & Actor & Pid & Kind). pose proof finish_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Address & Function). unfold taken_cont. guarded_success. next_guarded test_success.
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply consumer_semid with (rb := rb);
    [exact Linked|cbn [set_opttemp]; now rewrite PTree.gso by discriminate|assumption]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := [tint; tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|global_callee fn Address| |exact Function|reflexivity]).
  - eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss|reflexivity|].
    eapply eval_Econs with (v1 := lane_word a); [use_saved Kind|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Theorem pause_path program k x te rb cfg i a pid :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  consumer_regs (pause_regs te a) rb cfg i a pid /\ guarded_path (globalenv program) (role_fields cfg i a)
    (Returnstate (Vint Int.zero) (finish_cont k x te))
    (delay_call (pause_cont k x (pause_regs te a)) (Input.work_ms (ConfigActors.actor_delay a))).
Proof.
  intros Linked Regs. split; [unfold pause_regs; keep_consumer_regs|].
  destruct Regs as (Run & Actor & Pid & Kind). pose proof ProductionWorkerDispatch.linked_startup as Link.
  pose proof ProductionProducerDelay.work_member as Member. rewrite Linked in Link, Member.
  destruct Link as (_ & fn & Symbol & Callee). unfold finish_cont, finish_tail. guarded_success.
  next_guarded save_success. next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded saved_success.
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply MainReapProducer.eval_actor_field with
    (z := 16) (ch := Mint32) (b := cfg) (ofs := actor_ofs i) (v := work_word a);
    [exact Member|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|reflexivity|
      match goal with H : role_fields _ _ _ _ |- _ => exact (proj2 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|global_callee fn Symbol|eapply eval_Econs with (v1 := work_word a);
      [apply eval_Etempvar, PTree.gss|reflexivity|constructor]|exact Callee|reflexivity]).
  apply rt1n_refl.
Qed.
