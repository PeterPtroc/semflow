From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProductionControl ProductionDelayInit ProductionDelayStack
  ProductionExecution ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerIdentity WorkerClight.
From SemFlow Require ClightLocal ConfigNumberEntry MainReapReturn ProductionComposition ProductionDiagnostics
  ProgramLink WorkerDelay.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr := (tptr WorkerDelay.t_timespec).
Definition sleep_external : Clight.fundef := Ctypes.External
  (EF_external "nanosleep" (mksignature [AST.Xptr; AST.Xptr] AST.Xint cc_default)) [ptr;ptr] tint cc_default.
Definition sleep_loop := match delay_loop_tail with Ssequence loop _ => loop | _ => Sskip end.
Definition sleep_body := match sleep_loop with Sloop body _ => body | _ => Sskip end.
Definition sleep_test := match sleep_body with Ssequence (Ssequence _ test) _ => test | _ => Sskip end.
Definition sleep_handler := match sleep_body with Ssequence _ handler => handler | _ => Sskip end.
Definition sleep_check := match sleep_handler with Ssequence _ check => check | _ => Sskip end.
Definition loop_cont k := Kseq (Sreturn (Some (Econst_int Int.zero tint))) k.
Definition body_cont k := Kloop1 sleep_body Sskip (loop_cont k).
Definition sleep_cont k slot te := Kcall (Some _t'1) delay_code (delay_env slot) te
  (Kseq sleep_test (Kseq sleep_handler (body_cont k))).
Definition sleep_request k slot te := Callstate sleep_external [Vptr slot Ptrofs.zero; Vptr slot Ptrofs.zero]
  (sleep_cont k slot te).
Definition sleep_head k slot te := State delay_code sleep_loop (loop_cont k) (delay_env slot) te.
Definition sleep_result te v := PTree.set _t'1 (int_arg v) te.
Definition error_cont k slot te := Kcall (Some _t'2) delay_code (delay_env slot) (sleep_result te (-1))
  (Kseq sleep_check (body_cont k)).
Definition retry_temps te ep := PTree.set _t'3 (int_arg 4) (PTree.set _t'2 ep (sleep_result te (-1))).

Local Lemma linked_nanosleep : match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) _nanosleep = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some sleep_external
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Lemma sleep_first_path ge k slot te : control_path ge (delay_initialized k slot te) (sleep_head k slot te).
Proof. next_control ltac:(apply ClightLocal.step_seq). apply Relation_Operators.rt1n_refl. Qed.

Local Ltac symbol fn Symbol :=
  eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
    [apply eval_Evar_global; [reflexivity|exact Symbol]|now apply deref_loc_reference].
Local Ltac remaining slot := eapply eval_Econs with (v1 := Vptr slot Ptrofs.zero);
  [apply eval_Eaddrof, eval_Evar_local, PTree.gss|reflexivity|].

Lemma sleep_call_path program k slot te : ProgramLink.linked = Some program ->
  control_path (globalenv program) (sleep_head k slot te) (sleep_request k slot te).
Proof.
  intro Linked. pose proof linked_nanosleep as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Symbol & Callee). next_control ltac:(apply ClightLocal.step_loop).
  do 2 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [ptr;ptr])
    (tyres := tint) (cconv := cc_default); [reflexivity|symbol fn Symbol|remaining slot; remaining slot; constructor|exact Callee|reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Local Ltac check_sleep_result result failed value :=
  next_control ltac:(apply ClightLocal.step_returnstate); next_control ltac:(apply ClightLocal.step_skip_seq);
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := failed) (v1 := value);
    [eapply eval_Ebinop with (v1 := result) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).

Lemma sleep_done_path ge k slot te : control_path ge (Returnstate (int_arg 0) (sleep_cont k slot te))
  (delay_return k slot (sleep_result te 0)).
Proof.
  check_sleep_result (int_arg 0) false Vfalse.
  next_control ltac:(apply ClightLocal.step_break_seq). next_control ltac:(apply ClightLocal.step_break_loop1).
  next_control ltac:(apply ClightLocal.step_skip_seq). apply Relation_Operators.rt1n_refl.
Qed.

Lemma sleep_error_path program k slot te : ProgramLink.linked = Some program ->
  control_path (globalenv program) (Returnstate (int_arg (-1)) (sleep_cont k slot te))
    (Callstate ConfigNumberEntry.number_errno_external [] (error_cont k slot te)).
Proof.
  intro Linked. pose proof MainReapReturn.linked_errno_symbol as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Symbol & Callee). check_sleep_result (int_arg (-1)) true Vtrue.
  next_control ltac:(apply ClightLocal.step_skip_seq). next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [])
    (tyres := tptr tint) (cconv := cc_default); [reflexivity|symbol fn Symbol|constructor|exact Callee|reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Definition interrupted eb eo m := Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (int_arg 4).

Lemma sleep_retry_path ge k slot te eb eo : let ep := Vptr eb eo in
  guarded_path ge (interrupted eb eo) (Returnstate ep (error_cont k slot te))
    (sleep_head k slot (retry_temps te ep)).
Proof.
  intro ep. next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := int_arg 4);
    eapply eval_Elvalue with (bf := Full) (loc := eb) (ofs := eo);
    [apply eval_Ederef, eval_Etempvar, PTree.gss|eapply deref_loc_value with (chunk := Mint32); [reflexivity|assumption]]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Ebinop with (v1 := int_arg 4) (v2 := int_arg 4); [apply eval_Etempvar, PTree.gss|constructor|reflexivity]|reflexivity]).
  next_guarded ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
  next_guarded ltac:(apply ClightLocal.step_skip_loop2). apply Relation_Operators.rt1n_refl.
Qed.

Theorem deadline_sleep_retry points program call run n stop pid parent eb eo b base k slot te :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> eb <> b -> interrupted eb eo base ->
  at_control pid parent ep b base (Returnstate (int_arg (-1)) (sleep_cont k slot te)) (at_state run n) ->
  exists j, (n < j <= stop)%nat /\ private_span run pid n j /\ at_control pid parent ep b base (sleep_head k slot (retry_temps te ep)) (at_state run j).
Proof.
  intros ep Linked Exec Healthy Time End Private Load Start.
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (sleep_error_path _ k slot te Linked)) Start) as (u & Order & Q0 & At).
  destruct (deadline_identity_reply _ _ _ _ u stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (errno_reply _ pid parent ep _) At) as (v & Next & _ & Q1 & Return).
  assert (Guard : refresh_guard b base (interrupted eb eo)).
  { intros bytes m Import. unfold interrupted. now rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb _ (or_introl Private)). }
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy (proj2 Next) End Guard
    (sleep_retry_path _ k slot te eb eo) Return) as (j & Last & Q2 & Retry). exists j. split; [lia|].
  exact (conj (span_join _ _ _ _ _ Q0 (span_join _ _ _ _ _ Q1 Q2)) Retry).
Qed.

Theorem bounded_sleep_retry points program call run n stop pid parent eb eo b base k slot te :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> eb <> b -> interrupted eb eo base ->
  at_control pid parent ep b base (Returnstate (int_arg (-1)) (sleep_cont k slot te)) (at_state run n) ->
  exists j, (n < j < stop)%nat /\ private_span run pid n j /\ at_control pid parent ep b base (sleep_head k slot (retry_temps te ep)) (at_state run j).
Proof. 
  intros ep L E H T D V R A.
  destruct (deadline_sleep_retry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) V R A)
    as (j & B & Post). exists j. split; [|exact Post].
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact (proj2 (Post))). lia.
 Qed.
