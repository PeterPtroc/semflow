From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot ProductionMainOutput
  ProductionLiteralSchedule ProductionReportSites ProductionGuardReport ProductionGuardClose ProductionOutputMemory
  ProductionMapClose ProductionOutputFile.
From SemFlow Require ClightLocal ClightStackInit MainClose MainMmap MmapGuard ProductionDiagnostics ProductionMainSignal
  ProductionMainRead ProgramLink.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.
Local Notation code := MainMmap.linked_main.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Definition main_layout le := forall slot, option_map (@snd block type) (PTree.get slot le) = PTree.get slot ProductionMainRead.main_types.
Local Ltac global_var layout := eapply ProductionMainSignal.main_global_slot; [exact layout|reflexivity].

Lemma fair_close_warning points program call run ep le te m result n :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_root call ep (Returnstate (Vint result) (final_close le te) m) (at_state run n) ->
  main_layout le -> PTree.get _result te = Some (Vint Int.one) -> output_diagnostics program run ep m ->
  exists finish last regs, (n <= finish)%nat /\ output_root call ep (ready_destroy le regs last) (at_state run finish) /\
    report_frame (at_state run n) (at_state run finish) /\ errno_effect ep m last /\ PTree.get _result regs = Some (Vint Int.one).
Proof.
  intros Link Exec Fair Root Layout Status Diag.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair (close_result_path _ _ _ _ _) n Root)
    as (j & Later & At & Frame).
  set (regs := tested_close te result) in *.
  destruct (Int.eq result Int.mone).
  - set (k := Kseq reset_result destroy_tail).
    assert (First : ClightStackInit.ordinary_steps (globalenv program)
      (State code (Ssequence (error_site ___stringlit_8 13) reset_result) destroy_tail le regs m)
      (State code (error_site ___stringlit_8 13) k le regs m)).
    { eapply next; [apply ClightLocal.step_seq|apply done]. }
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair First j At) as (h & L & Site & Before).
    destruct (fair_error_site _ _ _ _ _ _ _ _ _ _ _ ___stringlit_8 13 "close output"%string Link Exec Fair Site Diag
      ltac:(global_var Layout) ltac:(global_var Layout) ltac:(do 4 right; left; reflexivity))
      as (q & ret & last & More & Report & F & Effect & _).
    assert (Path : ClightStackInit.ordinary_steps (globalenv program)
      (Returnstate ret (Kcall None code le regs k) last) (ready_destroy le (PTree.set _result (Vint Int.one) regs) last)).
    { unfold k, ready_destroy, reset_result. eapply next; [apply ClightLocal.step_returnstate|].
      eapply next; [apply ClightLocal.step_skip_seq|]. eapply next; [eapply ClightLocal.step_set; constructor|apply done]. }
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Path q Report) as (i & End & Skip & Fr).
    do 3 eexists. split; [|split; [exact Skip|]]; [lia|].
    refine (conj _ (conj Effect (PTree.gss _ _ _))). eapply join_report_frame;
      [exact (ordinary_report_frame _ _ (single_root_resources_trans _ _ _ Frame Before))|].
    exact (join_report_frame _ _ _ F (ordinary_report_frame _ _ Fr)).
  - exists j,m,regs. refine (conj Later (conj At (conj (ordinary_report_frame _ _ Frame) (conj _ _)))).
    + split; [reflexivity|]. split; [now intros d b Before|apply Mem.unchanged_on_refl].
    + unfold regs, tested_close. repeat rewrite PTree.gso by discriminate. exact Status.
Qed.

Lemma fair_map_warning {writer} points program call run ep le te m n :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  single_root_with_writer output_phase_ledger writer call ep (MainMmap.at_mmap_error outer le te m) (at_state run n) ->
  main_layout le -> output_diagnostics program run ep m ->
  let ts := MainMmap.tested_temp te MmapGuard.map_failed_value in
  exists j last, (n <= j)%nat /\ single_root_with_writer output_phase_ledger writer call ep
    (State code (Sgoto _cleanup) (Kseq MainMmap.after_check outer) le ts last) (at_state run j) /\
    report_frame (at_state run n) (at_state run j) /\ errno_effect ep m last /\ output_diagnostics program run ep last.
Proof.
  intros Link Exec Fair Root Layout Diag ts.
  set (k := Kseq (Sgoto _cleanup) (Kseq MainMmap.after_check outer)).
  assert (First : ClightStackInit.ordinary_steps (globalenv program) (MainMmap.at_mmap_error outer le te m)
    (State code (error_site ___stringlit_21 5) k le ts m)).
  { eapply next; [apply ClightLocal.step_seq|apply done]. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair First n Root) as (h & L & Site & Before).
  destruct (fair_error_site _ _ _ _ _ _ _ _ _ _ _ ___stringlit_21 5 "mmap"%string Link Exec Fair Site Diag
    ltac:(global_var Layout) ltac:(global_var Layout) ltac:(do 17 right; left; reflexivity))
    as (q & ret & last & More & Report & F & Effect & Saved).
  assert (Path : ClightStackInit.ordinary_steps (globalenv program) (Returnstate ret (Kcall None code le ts k) last)
    (State code (Sgoto _cleanup) (Kseq MainMmap.after_check outer) le ts last)).
  { unfold k. eapply next; [apply ClightLocal.step_returnstate|]. eapply next; [apply ClightLocal.step_skip_seq|apply done]. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Path q Report) as (i & End & Goto & Fr).
  exists i,last. split; [lia|]. refine (conj Goto (conj _ (conj Effect Saved))).
  exact (join_report_frame _ _ _ (ordinary_report_frame _ _ Before) (join_report_frame _ _ _ F (ordinary_report_frame _ _ Fr))).
Qed.

Theorem fair_map_close {writer} points program call run ep le te m n rb flag fd :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  single_root_with_writer output_phase_ledger writer call ep (MainMmap.at_mmap_error outer le te m) (at_state run n) ->
  main_layout le -> output_diagnostics program run ep m ->
  PTree.get _run le = Some (rb, MainClose.t_run) -> PTree.get _all_reaped le = Some (flag, tbool) ->
  PTree.get _output_fd te = Some (Vint fd) -> fd <> Int.mone -> PTree.get _result te = Some (Vint Int.one) ->
  (forall z, ep <> Vptr rb z) -> (forall z, ep <> Vptr flag z) ->
  Mem.load Mint32 m rb 8 = Some (Vint Int.mone) -> Mem.load Mptr m rb 0 = Some MmapGuard.map_failed_value ->
  Mem.load Mbool m flag 0 = Some (Vint Int.zero) ->
  input_stream (libc (at_state run n)) = None -> output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  exists finish last regs, (n <= finish)%nat /\ output_root call ep (ready_destroy le regs last) (at_state run finish) /\
    closed_frame (at_state run n) (at_state run finish) /\ errno_effect ep m last /\ PTree.get _result regs = Some (Vint Int.one).
Proof.
  intros Link Exec Fair Root Layout Diag Run Flag Fd Valid Result R B Sid Shared All Shut Handle.
  destruct (fair_map_warning _ _ _ _ _ _ _ _ _ Link Exec Fair Root Layout Diag)
    as (i & last & L & At & Frame & Eff & Saved).
  pose proof (proj2 (proj2 Eff)) as Memory.
  destruct (map_error_closes_file program le (MainMmap.tested_temp te MmapGuard.map_failed_value) last rb flag
    (Kseq MainMmap.after_check outer) fd eq_refl Link Run Flag ltac:(global_var Layout)
    ltac:(unfold MainMmap.tested_temp, MainMmap.saved_temp; repeat rewrite PTree.gso by discriminate; exact Fd) Valid
    ltac:(unfold MainMmap.tested_temp, MainMmap.saved_temp; repeat rewrite PTree.gso by discriminate; exact Result)
    ltac:(eapply Mem.load_unchanged_on; [exact Memory|intros z _ ofs Ptr; contradiction (R ofs)|exact Sid])
    ltac:(eapply Mem.load_unchanged_on; [exact Memory|intros z _ ofs Ptr; contradiction (R ofs)|exact Shared])
    ltac:(eapply Mem.load_unchanged_on; [exact Memory|intros z _ ofs Ptr; contradiction (B ofs)|exact All]))
    as (ts & Status & Steps).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec Fair Steps i At) as (q & More & Site & Before).
  pose proof (join_report_frame _ _ _ Frame (ordinary_report_frame _ _ Before)) as Joined.
  pose proof Joined as (_ & _ & Input & _ & _ & Desc & _).
  destruct (fair_guard_close points program call run ep fd (final_close le ts) last q Link Exec Fair Site
    (eq_trans Input Shut) (eq_trans Desc Handle) Saved) as (j & v & post & End & _ & _ & _ & _ & Return & Closed & Mem & Next).
  destruct (fair_close_warning _ _ _ _ _ _ _ _ _ _ Link Exec Fair Return Layout Status Next)
    as (finish & after & regs & Final & Done & Post & Update & Code).
  exists finish,after,regs. split; [lia|]. exact (conj Done (conj (close_suffix _ _ _ (close_prefix _ _ _ Joined Closed) Post)
    (conj (errno_join _ _ _ _ Eff (errno_join _ _ _ _ Mem Update)) Code))).
Qed.
