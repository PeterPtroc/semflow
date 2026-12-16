From Coq Require Import List Relation_Operators Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Integers Maps Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionMainReject ProductionClosePath ProductionReportSites
  ProductionMainOutput ProductionOutputFile.
From SemFlow Require ProcessLinuxFile ClightLocal ClightStackInit Input MainBufferEntry MainCleanupEntry MainCleanupTrace MainInput
  MainIpcEntry MainIpcReturn MainMmap MainTraceInit MainClose MmapGuard MainReadParser ProductionConfigDestroy ProductionMainRead ProductionMainSignal ProgramLink.
Import ListNotations.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation code := MainMmap.linked_main.
Definition destroy_tail := Kseq (Ssequence ProductionMainReject.destroy_call ProductionMainReject.return_result) outer.
Definition reset_result := Sset _result (Econst_int Int.one tint).
Definition close_check := Sifthenelse (Etempvar _t'15 tint) (Ssequence (error_site ___stringlit_8 13) reset_result) Sskip.
Definition final_close le te := Kcall (Some _t'16) code le te (Kseq ProductionClosePath.close_test (Kseq close_check destroy_tail)).
Definition tested_close te v := PTree.set _t'15 (Val.of_bool (Int.eq v Int.mone)) (PTree.set _t'16 (Vint v) te).
Definition ready_destroy le te m := State code Sskip destroy_tail le te m.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.
Local Ltac control step := eapply next; [step |].
Local Ltac sequence := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac disabled step :=
  eapply ProductionMainRead.ordinary_steps_trans; [apply ProductionMainReject.disabled_cleanup_steps; step |].

Local Lemma generated_close_tail :
  exists remove remove_warn trace trace_warn unmap unmap_warn,
    find_label _cleanup (fn_body code) Kstop =
      Some (ProductionMainReject.skip_remove remove remove_warn, Kseq MainCleanupEntry.after_remove_cleanup outer) /\
    MainCleanupEntry.after_remove_cleanup =
      Ssequence (ProductionMainReject.skip_trace trace trace_warn)
        (Ssequence (ProductionMainReject.skip_unmap unmap unmap_warn)
          (Ssequence (Ssequence (Sifthenelse (ProductionMainReject.not_minus_one _output_fd) ProductionClosePath.close_action
            (ProductionMainReject.reset_flag _t'15)) close_check)
            (Ssequence ProductionMainReject.destroy_call ProductionMainReject.return_result))).
Proof. vm_compute. do 6 eexists. split; reflexivity. Qed.

Lemma map_error_closes_file p le te m run reaped k fd :
  call_cont k = Kstop -> ProgramLink.linked = Some p ->
  PTree.get _run le = Some (run, MainClose.t_run) -> PTree.get _all_reaped le = Some (reaped, tbool) ->
  PTree.get _close le = None -> PTree.get _output_fd te = Some (Vint fd) -> fd <> Int.mone ->
  PTree.get _result te = Some (Vint Int.one) ->
  Mem.load Mint32 m run 8 = Some (Vint Int.mone) -> Mem.load Mptr m run 0 = Some MmapGuard.map_failed_value ->
  Mem.load Mbool m reaped 0 = Some (Vint Int.zero) ->
  exists ts, PTree.get _result ts = Some (Vint Int.one) /\
    ClightStackInit.ordinary_steps (globalenv p) (State code (Sgoto _cleanup) k le te m)
      (close_request fd (final_close le ts) m).
Proof.
  intros K Linked Run Reaped Global Output Valid Result Semid Shared AllReaped.
  destruct generated_close_tail as (remove & remove_warn & trace & trace_warn & unmap & unmap_warn & Label & Cleanup).
  eexists. split; [shelve |].
  control ltac:(eapply ClightLocal.step_goto; rewrite K; exact Label).
  unfold ProductionMainReject.skip_remove, ProductionMainReject.loaded_cleanup at 1. do 2 sequence.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.mone);
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.repr 8) (bf := Full);
    [now apply MainIpcReturn.eval_semid_lhs | apply deref_loc_value with (chunk := Mint32); [reflexivity | exact Semid]]).
  skip. disabled ltac:(apply ProductionMainReject.minus_one_guard_false, PTree.gss). skip.
  rewrite Cleanup. sequence. unfold ProductionMainReject.skip_trace, ProductionMainReject.loaded_cleanup at 1. do 2 sequence.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Elvalue with (loc := reaped) (ofs := Ptrofs.zero) (bf := Full);
    [now apply eval_Evar_local | apply deref_loc_value with (chunk := Mbool); [reflexivity | exact AllReaped]]).
  skip. disabled ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]). skip.
  sequence. unfold ProductionMainReject.skip_unmap, ProductionMainReject.loaded_cleanup at 1. do 2 sequence.
  control ltac:(eapply ClightLocal.step_set with (v := MmapGuard.map_failed_value);
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full);
    [now apply MainMmap.eval_run_shared | apply deref_loc_value with (chunk := Mptr); [reflexivity | exact Shared]]).
  skip. disabled ltac:(apply MmapGuard.failed_guard_uses_stock_step, PTree.gss). skip.
  do 2 sequence. pose proof ProductionClosePath.linked_close as Fn. rewrite Linked in Fn.
  match goal with |- _ _ (State _ _ _ _ ?ts _) _ =>
    assert (Out : PTree.get _output_fd ts = Some (Vint fd)) by (repeat rewrite PTree.gso by discriminate; exact Output);
    destruct (ProductionMainSignal.linked_function_value p le ts m _close [tint] tint cc_default _ Global Fn)
      as (fn & Expr & Function) end.
    control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
      [eapply eval_Ebinop with (v1 := Vint fd) (v2 := Vint Int.mone);
        [apply eval_Etempvar; exact Out | eapply eval_Eunop; [constructor | reflexivity]
        | change (Some (Val.of_bool (negb (Int.eq fd Int.mone))) = Some (Vint Int.one)); now rewrite (Int.eq_false _ _ Valid)]
      | reflexivity]). sequence.
    unfold close_request, syscall, final_close. eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [tint]) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + exact Expr.
    + eapply eval_Econs with (v1 := Vint fd); [apply eval_Etempvar; exact Out |reflexivity|constructor].
    + exact Function.
    + reflexivity.
  Unshelve. repeat rewrite PTree.gso by discriminate. exact Result.
Qed.

Lemma close_result_path p le te m v :
  ClightStackInit.ordinary_steps (globalenv p) (Returnstate (Vint v) (final_close le te) m)
    (State code (if Int.eq v Int.mone then Ssequence (error_site ___stringlit_8 13) reset_result else Sskip)
      destroy_tail le (tested_close te v) m).
Proof.
  unfold final_close, tested_close, ProductionClosePath.close_test, close_check.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_set with (v := Val.of_bool (Int.eq v Int.mone));
    eapply eval_Ecast with (v1 := Val.of_bool (Int.eq v Int.mone));
    [apply ProductionMainOutput.eval_failed_fd, PTree.gss | destruct (Int.eq v Int.mone); reflexivity]). skip.
  eapply next; [|apply done]. eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq v Int.mone));
    [apply eval_Etempvar, PTree.gss|destruct (Int.eq v Int.mone); reflexivity].
Qed.

Lemma close_destroy_path p le te m cfg :
  ProgramLink.linked = Some p -> PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get ProductionConfigDestroy.destroy_symbol le = None ->
  ProcessLinuxFile.unchanged_c_steps (globalenv p) (ready_destroy le te m) (main_destroy_request le te cfg m).
Proof.
  intros Link Config Global. destruct ProductionConfigDestroy.generated_config_destroy_sites as [_ Sites]. rewrite Link in Sites.
  destruct (ProductionMainSignal.linked_function_value p le te m ProductionConfigDestroy.destroy_symbol ProductionMainReject.destroy_args tvoid cc_default _
    Global (proj1 Sites)) as (fn & Expr & Function).
  unfold ready_destroy, destroy_tail.
  eapply next; [split; [apply ClightLocal.step_skip_seq|reflexivity]|].
  eapply next; [split; [apply ClightLocal.step_seq|reflexivity]|]. unfold main_destroy_request, main_destroy_cont, ProductionMainReject.destroy_call.
    eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
    split; [|reflexivity]. eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := ProductionMainReject.destroy_args) (tyres := tvoid) (cconv := cc_default).
    + reflexivity.
    + exact Expr.
    + eapply eval_Econs with (v1 := Vptr cfg Ptrofs.zero);
        [apply eval_Eaddrof, eval_Evar_local; exact Config |reflexivity|constructor].
    + exact Function.
    + reflexivity.
Qed.

Lemma after_close_destroy p le te m cfg :
  ProgramLink.linked = Some p -> PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get ProductionConfigDestroy.destroy_symbol le = None ->
  ClightStackInit.ordinary_steps (globalenv p) (ready_destroy le te m) (main_destroy_request le te cfg m).
Proof. intros Link Config Global. exact (ProductionConfigDestroy.destroy_ordinary _ _ _ (close_destroy_path _ _ _ _ _ Link Config Global)). Qed.
