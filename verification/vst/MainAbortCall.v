From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl MainClight MainWait MainForkEntry MainForkReturn MainChildEntry MainCreateFailure
  ProcessLinuxFile ProductionMainLiterals ProductionExecution.
From SemFlow Require ClightLocal MainClose MainIpcReturn MainMmap ProductionMainSignal ProductionReadStat ProgramLink.
Local Notation code := MainIpcReturn.linked_run_children.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Definition abort_code := ProgramLink.rename_func MainMmap.main_rename f_abort_children.
Definition abort_sym := MainMmap.main_rename _abort_children.
Definition abort_types := [tptr MainClose.t_run; tptr MainClose.t_config; tptr tint].
Definition abort_call := Scall (Some _t'13) (Evar abort_sym (Tfunction abort_types tbool cc_default))
  [Etempvar _run (tptr MainClose.t_run); Etempvar _config (tptr MainClose.t_config); Evar _children (tarray tint 32)].
Definition abort_save := Sassign (Ederef (Etempvar _all_reaped (tptr tbool)) tbool) (Etempvar _t'13 tbool).
Definition abort_return := Sreturn (Some (Eunop Oneg (Econst_int Int.one tint) tint)).
Definition abort_cont k ve te := Kcall (Some _t'13) code ve te (Kseq abort_save (Kseq abort_return k)).
Definition abort_request k ve te rb cfg children m := Callstate (Ctypes.Internal abort_code)
  [ptr rb; ptr cfg; ptr children] (abort_cont k ve te) m.
Definition fork_warning_cont k ve te := Kcall None code ve (fork_temps te Int.mone)
  (Kseq (Sgoto _failed) (Kseq MainForkReturn.after_failure_check (spawn_iter_cont k))).
Definition fork_warning p k ve te m := Callstate ProductionReadStat.perror_external [text_ptr p ___stringlit_12]
  (fork_warning_cont k ve te) m.

Lemma fork_warning_path p k children producers status te :
  let ve := child_env children producers status in
  ProgramLink.linked = Some p ->
  Genv.find_symbol (globalenv p) (MainMmap.main_rename ___stringlit_12) = Some (text_block p ___stringlit_12) ->
  control_path (globalenv p) (Returnstate (Vint Int.mone) (fork_cont k ve te)) (fork_warning p k ve te).
Proof.
  intros ve Link Sym. apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt.
  - pose proof (MainForkReturn.fork_result_test (globalenv p) k ve te Int.mone) as Test.
    rewrite Int.eq_true in Test. exact Test.
  - change MainForkReturn.failed_branch with
      (Ssequence (ProductionReportSites.error_site ___stringlit_12 5) (Sgoto _failed)). next_control ltac:(apply ClightLocal.step_seq).
    eapply perror_site_control; [exact Link|reflexivity|reflexivity|exact Sym].
Qed.

Local Lemma abort_symbol : match ProgramLink.linked with Some p =>
  PTree.get abort_sym (prog_defmap p) = Some (Gfun (Ctypes.Internal abort_code)) | None => False end.
Proof. vm_compute. reflexivity. Qed.
Local Lemma abort_label k : find_label _failed (fn_body code) k =
  Some (Ssequence abort_call abort_save, Kseq abort_return k).
Proof. reflexivity. Qed.

Theorem failed_dispatch p k tail children producers status te rb cfg :
  let ve := child_env children producers status in
  ProgramLink.linked = Some p -> call_cont tail = k -> PTree.get _run te = Some (ptr rb) ->
  PTree.get _config te = Some (ptr cfg) ->
  control_path (globalenv p) (State code (Sgoto _failed) tail ve te)
    (abort_request k ve te rb cfg children).
Proof.
  intros ve Link Target Run Cfg. subst k. pose proof abort_symbol as Sym. rewrite Link in Sym.
  next_control ltac:(eapply ClightLocal.step_goto; exact (abort_label _)). next_control ltac:(apply ClightLocal.step_seq).
  eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
  split; [intro m|split; intro; split; reflexivity].
  destruct (ProductionMainSignal.linked_function_value p ve te m abort_sym abort_types tbool cc_default _ eq_refl Sym)
    as (b & Expr & Fn).
  eapply ClightLocal.step_call with (vf := ptr b) (tyargs := abort_types) (tyres := tbool) (cconv := cc_default);
    [reflexivity|exact Expr| |exact Fn|reflexivity].
  eapply eval_Econs with (v1 := ptr rb); [now apply eval_Etempvar|reflexivity|].
  eapply eval_Econs with (v1 := ptr cfg); [now apply eval_Etempvar|reflexivity|].
  eapply eval_Econs with (v1 := ptr children); [|reflexivity|constructor].
  eapply eval_Elvalue with (loc := children) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_local. reflexivity.
  - apply deref_loc_reference. reflexivity.
Qed.

Theorem fork_warning_abort p k children producers status te rb cfg :
  let ve := child_env children producers status in
  ProgramLink.linked = Some p -> call_cont k = k -> PTree.get _run te = Some (ptr rb) ->
  PTree.get _config te = Some (ptr cfg) ->
  control_path (globalenv p) (Returnstate Vundef (fork_warning_cont (Kseq reap_tail k) ve te))
    (abort_request k ve (fork_temps te Int.mone) rb cfg children).
Proof.
  intros ve Link Tail Run Cfg. next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  eapply failed_dispatch; [exact Link|exact Tail| |]; unfold fork_temps; rewrite !PTree.gso by discriminate; assumption.
Qed.
