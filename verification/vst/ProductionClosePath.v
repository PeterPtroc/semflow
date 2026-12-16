From Coq Require Import List Relation_Operators Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Integers Maps Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionCollectLoop ProductionMainReturn ProductionMainReject
  ProductionUnmapPath ProductionOutputFile.
From SemFlow Require ClightLocal ClightStackInit Input MainBufferEntry MainCleanupEntry MainCleanupTrace MainInput
  MainIpcEntry MainIpcReturn MainMmap MainTraceInit ProductionConfigDestroy ProductionMainRead ProductionMainSignal ProgramLink.
Import ListNotations.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation code := MainMmap.linked_main.
Local Definition close_fn : Clight.fundef := External (EF_external "close"%string
  (mksignature [AST.Xint] AST.Xint cc_default)) [tint] tint cc_default.
Local Definition close_test := Sset _t'15 (Ecast (Ebinop Oeq (Etempvar _t'16 tint) ProductionMainReject.minus_one tint) tbool).
Local Definition close_action := Ssequence (Scall (Some _t'16) (Evar _close (Tfunction [tint] tint cc_default))
  [Etempvar _output_fd tint]) close_test.
Local Definition close_warning := match after_unmap with Ssequence (Ssequence _ w) _ => w | _ => Sskip end.
Local Definition close_regs le te b cap sid := PTree.set _t'13 (Vint Int.zero) (PTree.set _t'14 (Vint Int.zero)
  (PTree.set _t'18 (Vptr b Ptrofs.zero) (guard_regs le te b cap sid))).
Definition close_cont le te b cap sid := Kcall (Some _t'16) code le (close_regs le te b cap sid)
  (Kseq close_test (Kseq close_warning (Kseq (Ssequence ProductionMainReject.destroy_call ProductionMainReject.return_result) outer))).
Definition destroy_regs le te b cap sid := PTree.set _t'15 (Vint Int.zero) (PTree.set _t'16 (Vint Int.zero)
  (close_regs le te b cap sid)).
Local Lemma linked_close : match ProgramLink.linked with Some p =>
  PTree.get _close (prog_defmap p) = Some (Gfun close_fn) | None => False end.
Proof. vm_compute. reflexivity. Qed.
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [finish |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac success :=
  control ltac:(apply ClightLocal.step_returnstate); skip;
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Ecast with (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity]
    | reflexivity]); skip;
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]); skip.
Local Ltac regs :=
  cbv beta iota delta [destroy_regs close_regs guard_regs MainCleanupTrace.trace_regs MainCleanupTrace.cleanup_regs
    MainCleanupEntry.main_after_remove MainCleanupEntry.main_cleanup_temps MainIpcReturn.returned_temps
    MainIpcEntry.create_cont MainTraceInit.trace_init_temps MainBufferEntry.captured_init_temps
    MainMmap.tested_temp MainMmap.saved_temp]; rewrite !PTree.gso by discriminate.

Theorem close_paths p c le te fd conf sid :
  ProgramLink.linked = Some p -> saved_caller c le te fd conf sid -> fd <> Int.mone ->
  let b := shared_addr c in let cap := Input.capacity conf in let ts := destroy_regs le te b cap sid in
  let path := ClightStackInit.ordinary_steps (globalenv p) in
  (forall m, path (Returnstate (int_arg 0) (unmap_cont le te b cap sid) m)
    (close_request fd (close_cont le te b cap sid) m)) /\
  (forall m, path (Returnstate (int_arg 0) (close_cont le te b cap sid) m)
    (main_destroy_request le ts (config_addr c) m)) /\ PTree.get _result ts = Some (Vint Int.zero).
Proof.
  intros Link (_ & Fd & _ & Layout & _ & Config & _) Valid b cap ts path.
  assert (Out : PTree.get _output_fd (close_regs le te b cap sid) = Some (Vint fd)) by (regs; exact Fd).
  split; [|split].
  - intro m. pose proof linked_close as Fn. rewrite Link in Fn.
    destruct (ProductionMainSignal.linked_function_value p le (close_regs le te b cap sid) m _close [tint] tint cc_default _
      (ProductionMainSignal.main_global_slot le _close Layout eq_refl) Fn) as (fn & Expr & Function).
    unfold unmap_cont, unmap_tail. success. do 2 seq.
    control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
      [eapply eval_Ebinop with (v1 := Vint fd) (v2 := Vint Int.mone);
        [apply eval_Etempvar; exact Out | eapply eval_Eunop; [constructor | reflexivity]
        | change (Some (Val.of_bool (negb (Int.eq fd Int.mone))) = Some (Vint Int.one)); now rewrite (Int.eq_false _ _ Valid)]
      | reflexivity]). seq.
    unfold close_request, syscall, close_cont. eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [tint]) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + exact Expr.
    + eapply eval_Econs with (v1 := Vint fd); [apply eval_Etempvar; exact Out |reflexivity|constructor].
    + exact Function.
    + reflexivity.
  - intro m. destruct ProductionConfigDestroy.generated_config_destroy_sites as [_ Sites]. rewrite Link in Sites.
    destruct (ProductionMainSignal.linked_function_value p le ts m ProductionConfigDestroy.destroy_symbol ProductionMainReject.destroy_args tvoid cc_default _
      (ProductionMainSignal.main_global_slot le ProductionConfigDestroy.destroy_symbol Layout eq_refl) (proj1 Sites)) as (fn & Expr & Function).
    unfold close_cont. success. seq. unfold main_destroy_request, main_destroy_cont, ProductionMainReject.destroy_call.
    eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := ProductionMainReject.destroy_args) (tyres := tvoid) (cconv := cc_default).
    + reflexivity.
    + exact Expr.
    + eapply eval_Econs with (v1 := Vptr (config_addr c) Ptrofs.zero);
        [apply eval_Eaddrof, eval_Evar_local; exact Config |reflexivity|constructor].
    + exact Function.
    + reflexivity.
  - unfold ts. cbv beta iota delta [destroy_regs close_regs guard_regs MainCleanupTrace.trace_regs
      MainCleanupTrace.cleanup_regs MainCleanupEntry.main_after_remove MainCleanupEntry.main_cleanup_temps].
    repeat first [rewrite PTree.gss; reflexivity | rewrite PTree.gso by discriminate].
Qed.
