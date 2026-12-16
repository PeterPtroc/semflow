From Coq Require Import List Relation_Operators ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Integers Maps Memory Values.
From SemFlow Require Import MainClight MainUnusedCleanup ProcessCore ProcessLinuxFile ProductionMainReject
  ProductionUnmapPath ProductionMapClose ProductionOutputFile ProductionReportSites.
From SemFlow Require ClightLocal MainMmap ProductionClosePath ProductionMainRead ProductionMainSignal
  ProductionMainOutput ProgramLink.
Import ListNotations.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation code := MainMmap.linked_main.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Definition close_tail := Kseq after_unmap outer.
Definition tested_unmap te b v := PTree.set _t'13 (Val.of_bool (Int.eq v Int.mone))
  (PTree.set _t'14 (Vint v) (PTree.set _t'18 (ptr b) te)).
Definition check_warning id len v := if Int.eq v Int.mone then Ssequence (error_site id len) reset_result else Sskip.

Local Lemma unmap_branch : unmap_warning = Sifthenelse (Etempvar _t'13 tint)
  (Ssequence (error_site ___stringlit_25 7) reset_result) Sskip.
Proof. vm_compute. reflexivity. Qed.

Local Ltac test_return v :=
  control ltac:(apply ClightLocal.step_returnstate); skip;
  control ltac:(eapply ClightLocal.step_set with (v := Val.of_bool (Int.eq v Int.mone));
    eapply eval_Ecast with (v1 := Val.of_bool (Int.eq v Int.mone));
    [apply ProductionMainOutput.eval_failed_fd, PTree.gss | destruct (Int.eq v Int.mone); reflexivity]); skip;
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := Int.eq v Int.mone) (v1 := Val.of_bool (Int.eq v Int.mone));
    [apply eval_Etempvar, PTree.gss|destruct (Int.eq v Int.mone); reflexivity]); apply Relation_Operators.rt1n_refl.

Lemma unmap_checked ge le regs b m v :
  unchanged_c_steps ge (Returnstate (Vint v) (unmap_reply le regs b) m)
    (State code (check_warning ___stringlit_25 7 v) close_tail le (tested_unmap regs b v) m).
Proof.
  unfold unmap_reply,unmap_tail,unmap_test,close_tail,tested_unmap,check_warning. rewrite unmap_branch. test_return v.
Qed.
Lemma close_checked ge le regs m v :
  unchanged_c_steps ge (Returnstate (Vint v) (final_close le regs) m)
    (State code (check_warning ___stringlit_8 13 v) destroy_tail le (tested_close regs v) m).
Proof. unfold final_close, tested_close, ProductionClosePath.close_test, close_check, check_warning. test_return v. Qed.

Lemma reset_exit_status ge le te k m :
  unchanged_c_steps ge (Returnstate Vundef (Kcall None code le te (Kseq reset_result k)) m)
    (State code Sskip k le (PTree.set _result (Vint Int.one) te) m).
Proof.
  control ltac:(apply ClightLocal.step_returnstate). skip. control ltac:(apply ClightLocal.step_set;constructor).
  apply Relation_Operators.rt1n_refl.
Qed.

Lemma request_final_close p le te m fd :
  ProgramLink.linked = Some p -> PTree.get _close le = None -> PTree.get _output_fd te = Some (Vint fd) -> fd <> Int.mone ->
  unchanged_c_steps (globalenv p) (State code Sskip close_tail le te m) (close_request fd (final_close le te) m).
Proof.
  intros Link Global Out Valid. pose proof ProductionClosePath.linked_close as Fn. rewrite Link in Fn.
  destruct (ProductionMainSignal.linked_function_value p le te m _close [tint] tint cc_default _ Global Fn)
    as (fn & Expr & Function).
  unfold close_tail. skip. do 2 seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint fd) (v2 := Vint Int.mone);
      [apply eval_Etempvar; exact Out | eapply eval_Eunop; [constructor | reflexivity]
      | change (Some (Val.of_bool (negb (Int.eq fd Int.mone))) = Some (Vint Int.one)); now rewrite (Int.eq_false _ _ Valid)]
    | reflexivity]). seq.
  unfold close_request, syscall, final_close. eapply Relation_Operators.rt1n_trans; [split|apply Relation_Operators.rt1n_refl]; [|reflexivity].
  eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := [tint]) (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - exact Expr.
  - eapply eval_Econs with (v1 := Vint fd); [apply eval_Etempvar; exact Out |reflexivity|constructor].
  - exact Function.
  - reflexivity.
Qed.
