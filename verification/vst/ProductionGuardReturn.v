From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionLiteralSchedule ProductionReportSites ProductionGuardReport ProductionGuardClose ProductionOutputMemory.
From SemFlow Require ClightLocal ClightStackInit MainInput ProductionDiagnostics ProductionOutputGuard ProductionReadStat ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.
Local Notation code := ProductionOutputGuard.output_code.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Ltac advance proof := eapply next; [proof|].
Local Ltac skip_sequence := advance ltac:(apply ClightLocal.step_skip_seq).

Lemma after_guard_close program slot te k m result :
  ClightStackInit.ordinary_steps (globalenv program) (Returnstate (Vint result) (close_k slot te k) m)
    (State code (if Int.eq result Int.mone then error_site ___stringlit_8 13 else Sskip) (Kseq bad_return k)
      (output_env slot) (PTree.set _t'5 (Vint result) te) m).
Proof.
  unfold close_k. advance ltac:(apply ClightLocal.step_returnstate). skip_sequence. unfold bad_close_test.
  eapply next; [|apply done]. eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq result Int.mone)).
  - apply ProductionMainOutput.eval_failed_fd, PTree.gss.
  - now destruct (Int.eq result Int.mone).
Qed.

Lemma failed_guard_return program slot te k m :
  ProgramLink.linked = Some program -> is_call_cont k -> Mem.range_perm m slot 0 128 Cur Freeable ->
  exists after, ClightStackInit.ordinary_steps (globalenv program)
    (State code Sskip (Kseq bad_return k) (output_env slot) te m) (Returnstate (Vint Int.mone) k after) /\
    Mem.free m slot 0 128 = Some after.
Proof.
  intros Link Call Perm. destruct (Mem.range_perm_free m slot 0 128 Perm) as (after & Freed).
  assert (Stack : blocks_of_env (globalenv program) (output_env slot) = [(slot, 0, 128)]).
  { change ([(slot, 0, @Ctypes.sizeof (globalenv program) MainInput.t_stat)] = [(slot, 0, 128)]).
    now rewrite (ProductionReadStat.private_input_stat_size _ Link). }
  exists after. split; [|exact Freed]. skip_sequence.
  eapply next with (y := Returnstate (Vint Int.mone) (call_cont k) after).
  - eapply ClightLocal.step_return_1 with (v := Vint Int.mone).
    + eapply eval_Eunop with (v1 := Vint Int.one); [constructor|reflexivity].
    + reflexivity.
    + rewrite Stack. cbn [Mem.free_list]. now rewrite Freed.
  - destruct k; try contradiction; apply done.
Qed.

Theorem fair_guard_return points program call run ep slot te k m result n :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_root call ep (Returnstate (Vint result) (close_k slot te k) m) (at_state run n) ->
  output_diagnostics program run ep m -> is_call_cont k -> Mem.range_perm m slot 0 128 Cur Freeable ->
  exists finish last after, (n <= finish)%nat /\ output_root call ep (Returnstate (Vint Int.mone) k after) (at_state run finish) /\
    report_frame (at_state run n) (at_state run finish) /\ errno_effect ep m last /\ Mem.free last slot 0 128 = Some after.
Proof.
  intros Link Exec Fair Root Diag Call Perm.
  pose proof (after_guard_close program slot te k m result) as Steps.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Steps n Root) as (j & Later & At & Frame).
  set (regs := PTree.set _t'5 (Vint result) te) in *.
  assert (Join : exists i last, (j <= i)%nat /\
    output_root call ep (State code Sskip (Kseq bad_return k) (output_env slot) regs last) (at_state run i) /\
    report_frame (at_state run j) (at_state run i) /\ errno_effect ep m last).
  { destruct (Int.eq result Int.mone).
    - destruct (fair_error_site _ _ _ _ _ _ _ _ _ _ _ ___stringlit_8 13 "close output"%string Link Exec Fair At Diag
        eq_refl eq_refl ltac:(do 4 right; left; reflexivity)) as (q & ret & last & L & Report & F & Effect & _).
      assert (Path : ClightStackInit.ordinary_steps (globalenv program)
        (Returnstate ret (Kcall None code (output_env slot) regs (Kseq bad_return k)) last)
        (State code Sskip (Kseq bad_return k) (output_env slot) regs last)).
      { eapply next; [apply ClightLocal.step_returnstate|apply done]. }
      destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Path q Report) as (i & End & Skip & Fr).
      exists i,last. split; [lia|]. exact (conj Skip (conj (join_report_frame _ _ _ F (ordinary_report_frame _ _ Fr)) Effect)).
    - exists j,m. split; [lia|]. split; [exact At|]. split; [repeat split|].
      split; [reflexivity|]. split; [now intros d b Before|apply Mem.unchanged_on_refl]. }
  destruct Join as (i & last & End & Skip & Fr & Effect).
  assert (Free : Mem.range_perm last slot 0 128 Cur Freeable).
  { unfold Mem.range_perm, Mem.perm in *. rewrite (proj1 Effect). exact Perm. }
  destruct (failed_guard_return program slot regs k last Link Call Free) as (after & Path & Freed).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Path i Skip) as (finish & L & Done & F).
  exists finish,last,after. split; [lia|]. exact (conj Done (conj (join_report_frame _ _ _ (ordinary_report_frame _ _ Frame)
    (join_report_frame _ _ _ Fr (ordinary_report_frame _ _ F))) (conj Effect Freed))).
Qed.
