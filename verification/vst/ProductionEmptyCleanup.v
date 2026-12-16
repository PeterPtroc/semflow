From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigActors ConfigHeapCalls ConfigOwned ConfigReadCaller
  ConfigReadPrefix ConfigReadState ConfigTask ConfigWords InitialMemoryFrame MainCleanupEntry MainCleanupTrace MainClose MainInput
  MainIpcReturn MainMmap MainReadParser MmapGuard ProductionComposition ProductionConfigDestroy ProductionConfigStorage ProductionDiagnostics
  ProductionMainRead ProductionReadOpen ProductionReaderBindings ProductionReaderClose ProductionReaderEnd ProductionReaderLine
  ProductionReaderStart ProgramLink WritevMemory.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope logic_derives.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
From SemFlow Require Import ProductionMainReject ProductionMainOutput ProductionOpenChoice.
From SemFlow Require MainMapRequest ProductionStartupFrame ProductionSignalSetup ProductionMainSignal ProductionMainMap
  ConfigNumber ConfigLibc ProcessInputClose ProductionTraceStorage.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation dry := InitialMemoryFrame.dry_slice.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Ltac advance proof := eapply next; [proof|].
Local Ltac sequence := advance ltac:(apply ClightLocal.step_seq).
Local Ltac skip_sequence := advance ltac:(apply ClightLocal.step_skip_seq).

Lemma main_output_failure_calls_destroy program le te m cfg run reaped :
  ProgramLink.linked = Some program ->
  PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _run le = Some (run, MainClose.t_run) ->
  PTree.get _all_reaped le = Some (reaped, tbool) ->
  PTree.get ProductionConfigDestroy.destroy_symbol le = None -> PTree.get _result te = Some (Vint Int.one) ->
  Mem.load Mint32 m run 8 = Some (Vint Int.mone) ->
  Mem.load Mptr m run 0 = Some MmapGuard.map_failed_value ->
  Mem.load Mbool m reaped 0 = Some (Vint Int.zero) ->
  exists regs, PTree.get _result regs = Some (Vint Int.one) /\
    ClightStackInit.ordinary_steps (globalenv program)
      (Returnstate (Vint Int.mone) (main_output_cont le te) m) (main_destroy_request le regs cfg m).
Proof.
  intros Link Config Run Reaped Global Result Semid Shared All.
  destruct (ProductionMainReject.main_empty_cleanup_calls_destroy program le (main_output_regs te Int.mone) m cfg run reaped
    (Kseq (Ssequence (Ssequence MainMapRequest.map_call MainMmap.save_reply)
      (Ssequence MainMmap.check_mapping MainMmap.after_check)) (Kseq ProductionMainRead.main_tail Kstop)) eq_refl
    Link Config Run Reaped Global (PTree.gss _ _ _)
    ltac:(unfold main_output_regs; repeat rewrite PTree.gso by discriminate; exact Result) Semid Shared All)
    as (regs & Status & Path).
  exists regs. split; [exact Status|]. unfold main_output_cont. advance ltac:(apply ClightLocal.step_returnstate).
  skip_sequence. unfold ProductionMainOutput.save_fd.
  advance ltac:(eapply ClightLocal.step_set with (v := Vint Int.mone); apply eval_Etempvar, PTree.gss).
  skip_sequence. rewrite linked_main_output_check. sequence. unfold ProductionMainOutput.main_output_check.
  advance ltac:(eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool (Int.eq Int.mone Int.mone)) (b := true);
    [apply ProductionMainOutput.eval_failed_fd, PTree.gss|reflexivity]).
  exact Path.
Qed.

Definition retained_stack snap original action rb flag info :=
  (memory_block Tsh 152 (ptr action) * (dry snap Tsh (rb,0) 16 *
    (dry original Tsh (flag,0) 1 * (dry original Tsh (info,0) 128 * TT))))%logic.
Local Lemma room : (TT * TT)%logic = (TT : mpred).
Proof. apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _). Qed.
Local Ltac discard := cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).

Local Lemma dry_range jm original b n :
  (dry original Tsh (b,0) n * TT)%logic (m_phi jm) -> Mem.range_perm (m_dry jm) b 0 n Cur Freeable.
Proof.
  intros (w & rest & J & Slice & _).
  exact (proj1 (InitialMemoryFrame.full_dry_slice_agrees _ jm _ _ _ _ (ex_intro _ rest J) Slice)).
Qed.
Local Lemma full_range jm b n : 0 <= n ->
  (memory_block Tsh n (ptr b) * TT)%logic (m_phi jm) -> Mem.range_perm (m_dry jm) b 0 n Cur Freeable.
Proof.
  intros Pos (w & rest & J & Block & _).
  exact (InitialMemoryFrame.full_memory_block_range_perm jm w b Ptrofs.zero n (ex_intro _ rest J) Pos Block).
Qed.

Lemma retained_stack_freeable program le cfg action rb flag info snap original jm :
  ProgramLink.linked = Some program -> PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  PTree.get _action le = Some (action, ProductionSignalSetup.action_type) ->
  PTree.get _run le = Some (rb, MainClose.t_run) -> PTree.get _all_reaped le = Some (flag,tbool) ->
  (memory_block Tsh 3080 (ptr cfg) * retained_stack snap original action rb flag info)%logic (m_phi jm) ->
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le Mem.empty (m_dry jm).
Proof.
  intros Link Config Info Action Run Flag Own id ty Found.
  assert (Types : PTree.elements ProductionMainRead.main_types =
    [(_config, MainInput.t_config); (_input_info, MainInput.t_stat); (_action, ProductionSignalSetup.action_type);
      (_all_reaped, tbool); (_run, MainClose.t_run)]) by (vm_compute; reflexivity).
  apply PTree.elements_correct in Found. rewrite Types in Found.
  assert (Fresh : forall x, ~ Mem.valid_block Mem.empty x) by (intro x; change (~ (x < 1)%positive); lia).
  destruct (linked_main_cleanup_sizes _ Link) as (C & R & F).
  destruct (linked_open_output_entry _ Link) as (_ & _ & S).
  destruct (ProductionMainSignal.linked_main_signal_sites _ Link) as (_ & _ & _ & _ & A & _).
  destruct Found as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as <- <-.
  - exists cfg. split; [exact Config|]. split; [apply Fresh|]. rewrite C. apply full_range; [lia|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold retained_stack. discard.
  - exists info. split; [exact Info|]. split; [apply Fresh|]. rewrite S. apply (dry_range _ original).
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold retained_stack. discard.
  - exists action. split; [exact Action|]. split; [apply Fresh|]. rewrite A. apply full_range; [lia|].
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold retained_stack. discard.
  - exists flag. split; [exact Flag|]. split; [apply Fresh|]. rewrite F. apply (dry_range _ original).
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold retained_stack. discard.
  - exists rb. split; [exact Run|]. split; [apply Fresh|]. rewrite R. apply (dry_range _ snap).
    rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold retained_stack. discard.
Qed.

Definition failure_caller program cfg action rb flag info snap original phase :=
  (ConfigOwned.heap_ids (ConfigReadState.phase_ids phase) *
    (fold_right_sepcon (ProductionReaderLine.reader_result_cells (ptr cfg)
      (ProductionReaderBindings.parser_globals program) phase None) *
      (ProductionConfigStorage.initial_config_padding cfg * retained_stack snap original action rb flag info)))%logic.

Lemma retained_cleanup_loads program cfg action rb flag info original phase jm :
  failure_caller program cfg action rb flag info original original phase (m_phi jm) ->
  Mem.load Mint32 original rb 8 = Some (Vint Int.mone) ->
  Mem.load Mptr original rb 0 = Some MmapGuard.map_failed_value ->
  Mem.load Mbool original flag 0 = Some (Vint Int.zero) ->
  Mem.load Mint32 (m_dry jm) rb 8 = Some (Vint Int.mone) /\
  Mem.load Mptr (m_dry jm) rb 0 = Some MmapGuard.map_failed_value /\
  Mem.load Mbool (m_dry jm) flag 0 = Some (Vint Int.zero).
Proof.
  intros Own Semid Shared All.
  assert (Run : (dry original Tsh (rb,0) 16 * TT)%logic (m_phi jm)).
  { rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold failure_caller, retained_stack. discard. }
  assert (Flag : (dry original Tsh (flag,0) 1 * TT)%logic (m_phi jm)).
  { rewrite <- room. eapply WritevMemory.use_derives; [|exact Own]. unfold failure_caller, retained_stack. discard. }
  destruct Run as (w & rest & J & Slice & _). destruct Flag as (f & other & K & Cell & _).
  split; [|split].
  - exact (InitialMemoryFrame.full_dry_slice_load original jm w rb 0 16 Mint32 8 _
      (ex_intro _ rest J) Slice ltac:(lia) ltac:(cbn; lia) Semid).
  - exact (InitialMemoryFrame.full_dry_slice_load original jm w rb 0 16 Mptr 0 _
      (ex_intro _ rest J) Slice ltac:(lia) ltac:(cbn; lia) Shared).
  - exact (InitialMemoryFrame.full_dry_slice_load original jm f flag 0 1 Mbool 0 _
      (ex_intro _ other K) Cell ltac:(lia) ltac:(cbn; lia) All).
Qed.

Definition empty_output_exit ledger call run ep j := exists finish final,
  (j <= finish)%nat /\ main_return call (at_state run finish) Int.one /\
  single_root_with ledger call ep (Returnstate (Vint Int.one) Kstop final) (at_state run finish) /\
  disk_input (at_state run finish) = input_image call /\ disk_output (at_state run finish) = disk_output (at_state run j) /\
  input_stream (libc (at_state run finish)) = None /\ output_handle (at_state run finish) = None /\
  allocations (libc (at_state run finish)) = [] /\ ProductionReadOpen.input_open_observed call run /\
  acquired_resources (at_state run finish) = acquired_resources (at_state run j).

Theorem failed_main_destroys_config {ledger} points program call run ep le te st cfg action rb flag info before original snap phase jm j :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  PTree.get _config le = Some (cfg, MainInput.t_config) -> PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  PTree.get _action le = Some (action, ProductionSignalSetup.action_type) ->
  PTree.get _run le = Some (rb, MainClose.t_run) -> PTree.get _all_reaped le = Some (flag,tbool) ->
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original ->
  ClightStackInit.stack_blocks_disjoint le -> ProductionMainRead.main_cleanup_initialized le te original ->
  (exists regs, PTree.get _result regs = Some (Vint Int.one) /\
    ClightStackInit.ordinary_steps (globalenv program) st (main_destroy_request le regs cfg (m_dry jm))) ->
  failure_caller program cfg action rb flag info snap original phase (m_phi jm) ->
  ConfigHeapCalls.heap_matches (ConfigReadState.phase_ids phase) jm ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase ->
  ProductionReadOpen.input_open_observed call run ->
  single_root_with ledger call ep st (at_state run j) ->
  allocations (libc (at_state run j)) = ConfigReadState.phase_ids phase ->
  disk_input (at_state run j) = input_image call ->
  input_stream (libc (at_state run j)) = None -> output_handle (at_state run j) = None -> empty_output_exit ledger call run ep j.
Proof.
  intros Link Exec Fair Config Info Action Run Flag Stack Distinct Cleanup Path Own Heap Prefix Opened At Ledger In Closed NoFd.
  set (extra := retained_stack snap original action rb flag info) in *.
  set (frame := (ProductionConfigStorage.initial_config_padding cfg * extra)%logic) in *.
  destruct (ProductionMainReject.fair_failure_destroys_config points program call run ep le _ cfg
    (ProductionReaderBindings.parser_globals program) phase None jm frame j Link Exec Fair At Closed NoFd Ledger Heap
    (ex_intro (fun text => ConfigReadPrefix.prefix_matches text phase) _ Prefix) Own Path)
    as (done_at & ts & destroyed & cap & counts & actors & Later & Result & Destroyed & Shut & Clear & Empty & _ & Kept & In' & Out' & Acq).
  cbn zeta in Kept. rewrite Zlength_map in Kept.
  assert (Cells : (memory_block Tsh 3080 (ptr cfg) * extra)%logic (m_phi destroyed)).
  { eapply WritevMemory.use_derives; [|exact Kept].
    eapply VST.msl.seplog.derives_trans;
      [|exact (ProductionConfigStorage.config_fields_own_stack cfg cap counts actors (ConfigReadState.phase_tasks phase) extra)].
    unfold ProductionReaderClose.other_config_cells, ConfigActors.actor_table, ConfigTask.table_used, frame, extra, retained_stack.
    rewrite <- room at 2. discard. }
  pose proof (retained_stack_freeable _ _ _ _ _ _ _ _ _ _ Link Config Info Action Run Flag Cells) as After.
  destruct (ProductionMainReject.fair_main_releases_stack _ _ _ _ _ _ _ _ _ _ Link Exec Fair Destroyed Result
    (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup) Distinct After)
    as (finish & End & Returned & (FinalIn & FinalOut & FinalLib & FinalAcq & FinalHandle & _) & final & Final).
  exists finish,final. split; [lia|]. rewrite FinalIn, In', FinalOut, Out', FinalLib, FinalHandle, FinalAcq, Acq.
  exact (conj Returned (conj Final (conj In (conj eq_refl (conj Shut (conj Clear (conj Empty (conj Opened eq_refl)))))))).
Qed.

Theorem failed_output_destroys_config {ledger} points program call run ep le te regs cfg action rb flag info before original phase jm j :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  PTree.get _config le = Some (cfg, MainInput.t_config) -> PTree.get _input_info le = Some (info, MainInput.t_stat) ->
  PTree.get _action le = Some (action, ProductionSignalSetup.action_type) ->
  PTree.get _run le = Some (rb, MainClose.t_run) -> PTree.get _all_reaped le = Some (flag,tbool) ->
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original ->
  ClightStackInit.stack_blocks_disjoint le -> ProductionMainRead.main_cleanup_initialized le te original ->
  PTree.get _result regs = Some (Vint Int.one) ->
  failure_caller program cfg action rb flag info original original phase (m_phi jm) ->
  ConfigHeapCalls.heap_matches (ConfigReadState.phase_ids phase) jm ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase ->
  ProductionReadOpen.input_open_observed call run ->
  single_root_with ledger call ep (Returnstate (Vint Int.mone) (main_output_cont le regs) (m_dry jm)) (at_state run j) ->
  allocations (libc (at_state run j)) = ConfigReadState.phase_ids phase ->
  disk_input (at_state run j) = input_image call ->
  input_stream (libc (at_state run j)) = None -> output_handle (at_state run j) = None -> empty_output_exit ledger call run ep j.
Proof.
  intros Link Exec Fair Config Info Action Run Flag Stack Distinct Cleanup Status Own Heap Prefix Opened At Ledger In Closed NoFd.
  destruct (ProductionMainReject.main_cleanup_registers _ _ _ _ _ Stack Cleanup) as
    (r & b & Run' & Flag' & Global & Semid & Shared & All).
  rewrite Run in Run'. rewrite Flag in Flag'. injection Run' as <-. injection Flag' as <-.
  destruct (retained_cleanup_loads _ _ _ _ _ _ _ _ _ Own Semid Shared All) as (Sid & Map & Zero).
  pose proof (main_output_failure_calls_destroy _ _ _ _ _ _ _ Link Config Run Flag Global Status Sid Map Zero) as Path.
  exact (failed_main_destroys_config points program call run ep le te _ cfg action rb flag info before original original phase jm j
    Link Exec Fair Config Info Action Run Flag Stack Distinct Cleanup Path Own Heap Prefix Opened At Ledger In Closed NoFd).
Qed.
