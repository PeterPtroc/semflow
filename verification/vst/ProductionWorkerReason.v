From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl MainClight MainForkEntry MainForkReturn ProcessCore
  ProductionControl ProductionExecution ProductionWorkerBound ProductionWorkerIdentity
  ProductionInterruptible ProductionWorkerInterval ProductionDelayCut ProductionDelayReply.
From SemFlow Require ClightLocal ConfigNumberEntry MainReapReturn ProductionDiagnostics ProgramLink ProductionWorkerExit.

Local Notation linux := ProductionDiagnostics.linux_integration.
Definition failed_temps te := PTree.set _t'2 (Vint Int.mone) (fork_temps te Int.zero).
Definition report_tail := match MainForkReturn.worker_error_tail with Ssequence _ tail => tail | _ => Sskip end.
Definition print_tail := match MainForkReturn.worker_error_tail with Ssequence (Ssequence _ print) _ => print | _ => Sskip end.
Definition reason_tail := match MainForkReturn.worker_error_tail with
  Ssequence (Ssequence (Ssequence _ reason) _) _ => reason | _ => Sskip end.
Definition report_cont k := Kseq report_tail (Kseq MainForkReturn.record_child (spawn_iter_cont k)).
Definition reason_cont k := Kseq print_tail (report_cont k).
Definition errno_cont k ve te := Kcall (Some _t'3) MainForkReturn.code ve (failed_temps te) (Kseq reason_tail (reason_cont k)).
Definition reason_temps te ep err := PTree.set _t'26 (Vint err) (PTree.set _t'3 ep (failed_temps te)).
Definition text_cont k ve te ep err := Kcall (Some _t'4) MainForkReturn.code ve (reason_temps te ep err) (reason_cont k).
Definition reason_request k ve te ep err := Callstate ProductionDiagnostics.strerror_fn [Vint err] (text_cont k ve te ep err).

Local Lemma linked_text : match ProgramLink.linked with Some program =>
  exists fn, Genv.find_symbol (globalenv program) _strerror = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some ProductionDiagnostics.strerror_fn | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Lemma worker_errno_path program k ve te : ProgramLink.linked = Some program -> PTree.get ___errno_location ve = None ->
  control_path (globalenv program) (Returnstate (Vint Int.mone) (worker_cont k ve te))
    (Callstate ConfigNumberEntry.number_errno_external [] (errno_cont k ve te)).
Proof.
  intros Link Free. pose proof MainReapReturn.linked_errno_symbol as Symbols. rewrite Link in Symbols.
  destruct Symbols as (fn & Address & Callee). unfold worker_cont. rewrite ProductionWorkerExit.success_shape.
  next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss|constructor|reflexivity]|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  do 3 next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [])
    (tyres := tptr tint) (cconv := cc_default); [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [exact Free|exact Address]|now apply deref_loc_reference]|constructor|exact Callee|reflexivity]).
  apply rt1n_refl.
Qed.

Definition error_value eb eo err m := Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (Vint err).
Lemma reason_path program k ve te eb eo err : let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> PTree.get _strerror ve = None ->
  guarded_path (globalenv program) (error_value eb eo err) (Returnstate ep (errno_cont k ve te)) (reason_request k ve te ep err).
Proof.
  intros ep Link Free. pose proof linked_text as Symbols. rewrite Link in Symbols. destruct Symbols as (fn & Address & Callee).
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint err);
    eapply eval_Elvalue with (bf := Full) (loc := eb) (ofs := eo);
    [apply eval_Ederef, eval_Etempvar, PTree.gss|eapply deref_loc_value with (chunk := Mint32); [reflexivity|assumption]]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [tint])
    (tyres := tptr tuchar) (cconv := cc_default); [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [exact Free|exact Address]|now apply deref_loc_reference]|
      eapply eval_Econs with (v1 := Vint err); [apply eval_Etempvar, PTree.gss|reflexivity|constructor]|exact Callee|reflexivity]).
  apply rt1n_refl.
Qed.

Theorem interruptible_worker_reason points program call run n stop pid parent eb eo b base k ve te err :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  PTree.get ___errno_location ve = None -> PTree.get _strerror ve = None -> eb <> b -> error_value eb eo err base ->
  at_control pid parent ep b base (Returnstate (Vint Int.mone) (worker_cont k ve te)) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => at_control pid parent ep b base
    (reason_request k ve te ep err) (at_state run t)).
Proof.
  intros ep Link Exec Time Loc Text Private Load At.
  eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time
    (worker_errno_path _ k ve te Link Loc) At)|].
  intros u Range Here.
  eapply worker_bind; [exact (interruptible_identity _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Range)
    (errno_reply _ pid parent ep _) Here)|].
  intros v Bounds Return. apply worker_private.
  assert (Guard : refresh_guard b base (error_value eb eo err)).
  { intros bytes m Import. unfold error_value. rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb _ (or_introl Private)). exact Load. }
  exact (interruptible_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Bounds) Guard
    (reason_path _ k ve te eb eo err Link Text) Return).
Qed.
