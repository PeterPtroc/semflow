From Coq Require Import List Relation_Operators ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Integers Maps Memory Values.
From SemFlow Require Import MainClight MainCleanupEntry MainCleanupTrace MainCleanupReplies ProcessCore ProcessLinuxFile
  ProductionMapClose ProductionReportSites.
From SemFlow Require ClightLocal MainMmap ProductionMainRead ProductionMainOutput.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation code := MainMmap.linked_main.
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Definition trace_tail := Kseq after_remove_cleanup outer.
Definition unmap_tail := Kseq after_trace_cleanup outer.
Definition tested_remove te sid v := PTree.set _t'9 (Val.of_bool (Int.eq v Int.mone))
  (PTree.set _t'10 (Vint v) (PTree.set _t'22 (Vint sid) (PTree.set _t'21 (Vint sid) te))).
Definition tested_trace te b v := PTree.set _t'11 (Val.of_bool (Int.eq v Int.mone))
  (PTree.set _t'12 (Vint v) (cleanup_trace_regs te b)).

Local Lemma remove_branch : MainCleanupEntry.check_remove_error = Sifthenelse (Etempvar _t'9 tint)
  (Ssequence (error_site ___stringlit_23 18) reset_result) Sskip.
Proof. vm_compute. reflexivity. Qed.
Local Lemma trace_branch : MainCleanupTrace.trace_error_guard = Sifthenelse (Etempvar _t'11 tint)
  (Ssequence (error_site ___stringlit_24 13) reset_result) Sskip.
Proof. vm_compute. reflexivity. Qed.

Local Ltac check_reply v :=
  control ltac:(apply ClightLocal.step_returnstate); skip;
  control ltac:(eapply ClightLocal.step_set with (v := Val.of_bool (Int.eq v Int.mone));
    eapply eval_Ecast with (v1 := Val.of_bool (Int.eq v Int.mone));
    [apply ProductionMainOutput.eval_failed_fd, PTree.gss | destruct (Int.eq v Int.mone); reflexivity]); skip;
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := Int.eq v Int.mone) (v1 := Val.of_bool (Int.eq v Int.mone));
    [apply eval_Etempvar, PTree.gss|destruct (Int.eq v Int.mone); reflexivity]); apply Relation_Operators.rt1n_refl.

Lemma remove_checked ge le regs sid m v :
  unchanged_c_steps ge (Returnstate (Vint v) (remove_kernel_cont (cleanup_remove_cont outer le regs sid) sid) m)
    (State code (check_warning ___stringlit_23 18 v) trace_tail le (tested_remove regs sid v) m).
Proof.
  unfold remove_kernel_cont, MainCleanupEntry.remove_return. control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_return_1 with (v := Vint v);
    [apply eval_Etempvar, PTree.gss | reflexivity | reflexivity]).
  unfold cleanup_remove_cont, trace_tail, tested_remove, check_warning. rewrite remove_branch. check_reply v.
Qed.
Lemma trace_checked ge le regs b m v :
  unchanged_c_steps ge (Returnstate (Vint v) (cleanup_trace_cont outer le regs b) m)
    (State code (check_warning ___stringlit_24 13 v) unmap_tail le (tested_trace regs b v) m).
Proof.
  unfold cleanup_trace_cont, unmap_tail, tested_trace, check_warning. rewrite trace_branch. check_reply v.
Qed.
Lemma resume_cleanup ge le regs k stmt m :
  unchanged_c_steps ge (State code Sskip (Kseq stmt k) le regs m) (State code stmt k le regs m).
Proof. skip. apply Relation_Operators.rt1n_refl. Qed.
