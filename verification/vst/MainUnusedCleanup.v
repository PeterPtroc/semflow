From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainWait MainCreateFailure ProcessCore ProcessLinuxFile
  ProductionExecution ProductionUnmap ProductionUnmapPath.
From SemFlow Require ClightLocal MainCleanupEntry MainClose MainIpcReturn MainMapOwnership MainMmap MainReapFinish
  ProductionMainRead ProductionMainReject ProductionMainSignal ProgramLink ScalarStore WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation code := MainMmap.linked_main.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation reject := ProductionMainReject.reset_flag.
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).
Local Ltac disabled branch :=
  control branch; control ltac:(apply ClightLocal.step_set; constructor); skip;
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]); skip.

Definition unused_regs te b := PTree.set _t'17 (ptr b)
  (PTree.set _t'11 (Vint Int.zero) (PTree.set _t'19 (Vint Int.zero)
    (PTree.set _t'9 (Vint Int.zero) (PTree.set _t'21 (Vint Int.mone) te)))).
Definition unmap_reply le regs b := Kcall (Some _t'14) code le (PTree.set _t'18 (ptr b) regs) (Kseq unmap_test unmap_tail).
Local Lemma unused_tail : exists remove remove_warn trace trace_warn,
  find_label _cleanup (fn_body code) Kstop = Some (ProductionMainReject.skip_remove remove remove_warn,
    Kseq MainCleanupEntry.after_remove_cleanup outer) /\
  MainCleanupEntry.after_remove_cleanup = Ssequence (ProductionMainReject.skip_trace trace trace_warn)
    (Ssequence (Ssequence (Ssequence (Sset _t'17 MainMmap.run_shared) unmap_guard) unmap_warning) after_unmap).
Proof. vm_compute. do 4 eexists. split; reflexivity. Qed.

Lemma skip_unused_cleanup p le te m rb flag b :
  ProgramLink.linked = Some p -> PTree.get _run le = Some (rb,MainClose.t_run) ->
  PTree.get _all_reaped le = Some (flag,tbool) -> Mem.load Mint32 m rb 8 = Some (Vint Int.mone) ->
  Mem.load Mbool m flag 0 = Some (Vint Int.zero) -> Mem.load Mptr m rb 0 = Some (ptr b) ->
  unchanged_c_steps (globalenv p) (State code (Sgoto _cleanup) denied_tail le te m)
    (State code unmap_guard unmap_tail le (unused_regs te b) m).
Proof.
  intros Link Run Reaped Semid Flag Shared.
  destruct unused_tail as (remove & remove_warn & trace & trace_warn & Label & Cleanup).
  control ltac:(eapply ClightLocal.step_goto; exact Label).
  unfold ProductionMainReject.skip_remove, ProductionMainReject.loaded_cleanup at 1. do 2 seq.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.mone);
    eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.repr 8) (bf := Full);
    [now apply MainIpcReturn.eval_semid_lhs|apply deref_loc_value with (chunk := Mint32); [reflexivity|exact Semid]]).
  skip. disabled ltac:(apply ProductionMainReject.minus_one_guard_false, PTree.gss).
  rewrite Cleanup. seq. unfold ProductionMainReject.skip_trace, ProductionMainReject.loaded_cleanup at 1. do 2 seq.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Elvalue with (loc := flag) (ofs := Ptrofs.zero) (bf := Full);
    [now apply eval_Evar_local|apply deref_loc_value with (chunk := Mbool); [reflexivity|exact Flag]]).
  skip. disabled ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity]).
  do 3 seq. control ltac:(eapply ClightLocal.step_set with (v := ptr b);
    eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.zero) (bf := Full);
    [now apply MainMmap.eval_run_shared|apply deref_loc_value with (chunk := Mptr); [reflexivity|exact Shared]]).
  skip. apply Relation_Operators.rt1n_refl.
Qed.

Lemma unmap_action_path p le regs m rb view :
  let b := shared_block view in ProgramLink.linked = Some p -> PTree.get _run le = Some (rb,MainClose.t_run) ->
  PTree.get _munmap le = None -> Mem.load Mptr m rb 0 = Some (ptr b) ->
  unchanged_c_steps (globalenv p) (State code unmap_action unmap_tail le regs m)
    (munmap_request view unmap_size (unmap_reply le regs b) m).
Proof.
  intros b Link Run Global Shared.
  pose proof ProductionUnmapPath.linked_unmap as Found. rewrite Link in Found. destruct Found as [Fn Size].
  destruct (ProductionMainSignal.linked_function_value p le (PTree.set _t'18 (ptr b) regs) m _munmap unmap_types tint cc_default _
    Global Fn) as (fn & Expr & Function).
  unfold unmap_action. do 2 seq. control ltac:(eapply ClightLocal.step_set with (v := ptr b);
    eapply eval_Elvalue with (loc := rb) (ofs := Ptrofs.zero) (bf := Full);
    [now apply MainMmap.eval_run_shared|apply deref_loc_value with (chunk := Mptr); [reflexivity|exact Shared]]). skip.
  unfold unmap_call, munmap_request, unmap_reply. eapply Relation_Operators.rt1n_trans; [split|apply Relation_Operators.rt1n_refl]; [|reflexivity].
  eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := unmap_types) (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - exact Expr.
  - unfold unmap_types. eapply eval_Econs with (v1 := ptr b); [apply eval_Etempvar, PTree.gss|reflexivity|].
    eapply eval_Econs; [apply eval_Esizeof|rewrite Size; reflexivity|constructor].
  - exact Function.
  - reflexivity.
Qed.
