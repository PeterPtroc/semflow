From Coq Require Import Lia List ZArith Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainWait MainForkEntry MainAbortCall MainAbortScan ProcessLinuxFile.
From SemFlow Require ClightLocal ProgramLink.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac append_path path := apply clos_rt_rt1n; eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact path|].
Definition kill_seq := match fn_body abort_code with Ssequence _ t => t | _ => Sskip end.
Definition reap_seq := match kill_seq with Ssequence _ t => t | _ => Sskip end.
Definition check_seq := match reap_seq with Ssequence _ t => t | _ => Sskip end.
Definition log_seq := match check_seq with Ssequence _ t => t | _ => Sskip end.
Definition scan_body s := match s with
  Ssequence (Ssequence _ (Sloop (Ssequence _ b) _)) _ => b | _ => Sskip end.
Definition abort_yes := Sreturn (Some (Econst_int Int.one tint)).
Definition abort_no := Sreturn (Some (Econst_int Int.zero tint)).
Definition abort_check := Sifthenelse (Eunop Onotbool (Etempvar _all_reaped tbool) tint) abort_no Sskip.

Local Ltac zero := control ltac:(apply ClightLocal.step_set; constructor).
Local Ltac false_flag := control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
  [apply eval_Etempvar,PTree.gss|reflexivity]).
Local Ltac slot_false := control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
  [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.zero);
    [apply eval_Etempvar,PTree.gss|constructor|reflexivity]|reflexivity]).
Local Ltac vacant gen :=
  intros k ve te m cfg children i Regs Index Range Read;
  pose proof (eval_scan_cell gen ve te m children _ i Range (proj1 (proj2 Regs)) Index Read) as Cell;
  eexists; split; [repeat seq; control ltac:(eapply ClightLocal.step_set; exact Cell); skip; slot_false; zero; skip; false_flag|].
Local Ltac keep := split; [repeat (apply scan_set; [unfold fresh_tmp; repeat split; discriminate|]); assumption|
  rewrite !PTree.gso by discriminate; assumption].

Lemma skip_kill ge : empty_iteration ge _i (scan_body kill_seq).
Proof. vacant ge. zero. skip. false_flag. apply rt1n_refl. keep. Qed.
Lemma skip_reap ge : empty_iteration ge _i__1 (scan_body reap_seq).
Proof. vacant ge. apply rt1n_refl. keep. Qed.
Lemma skip_log ge : empty_iteration ge _i__2 (scan_body log_seq).
Proof. vacant ge. apply rt1n_refl. keep. Qed.

Theorem empty_abort_body program k ve te m cfg children count :
  ProgramLink.linked = Some program -> 0 <= count <= 32 -> count_loaded cfg count m ->
  scan_empty m children count -> te ! _config = Some (ptr cfg) -> te ! _children = Some (ptr children) ->
  exists regs, unchanged_c_steps (globalenv program) (State abort_code (fn_body abort_code) k ve te m)
    (State abort_code abort_yes k ve regs m) /\ scan_regs cfg children regs.
Proof.
  intros Link Bound Count Empty Cfg Children.
  set (init := PTree.set _all_reaped (Vint Int.one) te).
  assert (Ready : scan_regs cfg children init).
  { unfold scan_regs,init. rewrite PTree.gss,!PTree.gso by discriminate. auto. }
  destruct (empty_scan program (Kseq reap_seq k) ve init m cfg children count _i _t'20 _ Link
    ltac:(repeat split; discriminate) ltac:(repeat split; discriminate) ltac:(discriminate) Bound Count Empty Ready (skip_kill _))
    as (r1 & Kill & Keep1).
  destruct (empty_scan program (Kseq check_seq k) ve r1 m cfg children count _i__1 _t'16 _ Link
    ltac:(repeat split; discriminate) ltac:(repeat split; discriminate) ltac:(discriminate) Bound Count Empty Keep1 (skip_reap _))
    as (r2 & Reap & Keep2).
  destruct (empty_scan program (Kseq abort_yes k) ve r2 m cfg children count _i__2 _t'13 _ Link
    ltac:(repeat split; discriminate) ltac:(repeat split; discriminate) ltac:(discriminate) Bound Count Empty Keep2 (skip_log _))
    as (r3 & Log & Keep3).
  exists r3. split; [|exact Keep3].
  change (fn_body abort_code) with (Ssequence (Sset _all_reaped (Ecast (Econst_int Int.one tint) tbool)) kill_seq).
  seq. control ltac:(eapply ClightLocal.step_set with (v := Vint Int.one);
    eapply eval_Ecast with (v1 := Vint Int.one); [constructor|reflexivity]). skip.
  change kill_seq with (Ssequence (scan_for _i _t'20 (scan_body kill_seq)) reap_seq) at 1.
  seq. append_path Kill. skip.
  change reap_seq with (Ssequence (scan_for _i__1 _t'16 (scan_body reap_seq)) check_seq) at 1.
  seq. append_path Reap. skip. change check_seq with (Ssequence abort_check log_seq) at 1. seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Eunop with (v1 := Vint Int.one); [apply eval_Etempvar; exact (proj2 (proj2 Keep2))|reflexivity]|reflexivity]). skip.
  change log_seq with (Ssequence (scan_for _i__2 _t'13 (scan_body log_seq)) abort_yes) at 1.
  seq. append_path Log. skip. apply rt1n_refl.
Qed.
