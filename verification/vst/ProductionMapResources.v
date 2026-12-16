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
From SemFlow Require Import ProductionEmptyCleanup ProductionFailureInput ProductionMainSignal.
From SemFlow Require ConfigReadEOF ProcessDiagnostics ProductionPublicText ProductionOutputGuard ProductionSignalSetup.

From SemFlow Require Import ProductionFailureOpen ProductionOutputMemory ProductionMapFrame ProductionMapClose
  ProductionMapSchedule ProductionTraceStorage.

Definition map_cleanup_ready call run ep le n m :=
  forall j last ts, errno_effect ep m last -> PTree.get _result ts = Some (Vint Int.one) ->
  output_root call ep (ready_destroy le ts last) (at_state run j) ->
  disk_input (at_state run j) = disk_input (at_state run n) -> input_stream (libc (at_state run j)) = None ->
  allocations (libc (at_state run j)) = allocations (libc (at_state run n)) -> output_handle (at_state run j) = None ->
  empty_output_exit output_phase_ledger call run ep j.

Theorem failed_map_resources points program call conf records run ep le regs ready info n after :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_context program call conf records run ep le regs ready info n ->
  Mem.unchanged_on (outside_errno_bytes ep) ready after ->
  (forall b pos kind, PMap.get b (Mem.mem_access after) pos kind = PMap.get b (Mem.mem_access ready) pos kind) ->
  ProductionFileOpen.errno_initialized after ep ->
  exists rb flag m, PTree.get _run le = Some (rb, MainClose.t_run) /\ PTree.get _all_reaped le = Some (flag, tbool) /\
    Mem.store Mptr after rb 0 MmapGuard.map_failed_value = Some m /\ main_layout le /\
    PTree.get _result regs = Some (Vint Int.one) /\ (forall z, ep <> Vptr rb z) /\ (forall z, ep <> Vptr flag z) /\
    Mem.load Mint32 m rb 8 = Some (Vint Int.mone) /\ Mem.load Mptr m rb 0 = Some MmapGuard.map_failed_value /\
    Mem.load Mbool m flag 0 = Some (Vint Int.zero) /\ output_diagnostics program run ep m /\
    map_cleanup_ready call run ep le n m.
Proof.
  intros Link Exec Fair Context Frame Perm Initialized.
  destruct (signal_diagnostics _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Context)
    as ((_ & (_ & eb' & eo' & Address & Write) & cell & stream & Symbol & Apart & Read & Channel) & _).
  destruct Context as (te & cfg & action & before & original & parsed & errno & actors & tasks & Config & Info & Action &
    Stack & Distinct & Cleanup & Signal & Access & Memory & Status & Input & Output & Closed & NoOutput & Ledger & Heap & Prefix &
    Owned & Image & Stat & ErrOld & Opened & Channel0).
  destruct (ProductionMainReject.main_cleanup_registers _ _ _ _ _ Stack Cleanup) as
    (rb & flag & Run & Flag & Global & Sid & Map & All).
  destruct (ProductionStartupFrame.caller_startup_slices program le original action rb flag info Link Action Run Flag Info)
    as (tail & Slices).
  assert (Separate : forall ofs, ep <> Vptr action ofs).
  { destruct (Stack _action ProductionSignalSetup.action_type eq_refl) as (a & Found & Fresh & _).
    rewrite Action in Found. injection Found as <-. intros pos Ptr. exact (Fresh (ErrOld _ _ Ptr)). }
  assert (Kept : Mem.unchanged_on (ProductionMainMap.startup_untouched action ep) (m_dry parsed) after).
  { eapply Mem.unchanged_on_trans with (m2 := ready).
    - eapply Mem.unchanged_on_implies; [exact Memory|]. intros b pos [Safe _] _. exact Safe.
    - eapply Mem.unchanged_on_implies; [exact Frame|]. intros b pos [_ Safe] _. exact Safe. }
  rewrite Access in Perm.
  set (phase := ConfigReadPrefix.AfterHeader conf records actors tasks) in *.
  set (ids := ConfigReadState.phase_ids phase) in *.
  set (gv := ProductionReaderBindings.parser_globals program) in *.
  set (rest := (trace_storage ep * (ConfigOwned.heap_ids ids * (fold_right_sepcon (ProductionReaderLine.reader_result_cells (ptr cfg) gv phase None) *
    (ProductionConfigStorage.initial_config_padding cfg * (dry original Tsh (rb,0) 16 *
      (dry original Tsh (flag,0) 1 * (dry original Tsh (info,0) 128 * TT)))))))%logic).
  assert (Preserve : ((ConfigNumber.errno_at ep errno * dry original Tsh (action,0) 152) * rest)%logic (m_phi parsed)).
  { unfold rest. rewrite <- ProductionEmptyCleanup.room. eapply WritevMemory.use_derives; [|exact Owned].
    rewrite Slices. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (ProductionStartupFrame.startup_preserves_resources _ _ _ _ _ _ _ Separate Kept Perm Preserve)
    as (jm & eb & eo & Dry & _ & Ghost & Ptr & _ & Saved). subst after.
  assert (Caller : failure_caller program cfg action rb flag info original original phase (m_phi jm)).
  { unfold failure_caller, retained_stack. rewrite <- ProductionEmptyCleanup.room. rewrite <- ProductionEmptyCleanup.room at 1.
    eapply WritevMemory.use_derives; [|exact Saved]. unfold rest, ids, gv.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (retained_cleanup_loads _ _ _ _ _ _ _ _ _ Caller Sid Map All) as (Semid & Shared & Zero).
  assert (Range : Mem.range_perm (m_dry jm) rb 0 16 Cur Freeable).
  { apply (ProductionEmptyCleanup.dry_range _ original). rewrite <- ProductionEmptyCleanup.room.
    eapply WritevMemory.use_derives; [|exact Caller]. unfold failure_caller, retained_stack.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Valid : Mem.valid_access (m_dry jm) Mptr rb 0 Writable).
  { split; [|exact (proj2 (Mem.load_valid_access _ _ _ _ _ Shared))].
    intros z R. eapply Mem.perm_implies; [apply Range; cbn in R; lia|constructor]. }
  destruct (Mem.valid_access_store _ _ _ _ MmapGuard.map_failed_value Valid) as (m & Store).
  destruct (Stack _run MainClose.t_run eq_refl) as (r & Found & Fresh & _). rewrite Run in Found. injection Found as <-.
  destruct (Stack _all_reaped tbool eq_refl) as (f & Found & FlagFresh & _). rewrite Flag in Found. injection Found as <-.
  assert (Diff : flag <> rb) by exact (Distinct _ _ _ _ _ _ Flag Run ltac:(discriminate)).
  assert (R : forall z, ep <> Vptr rb z) by (intros z Eq; exact (Fresh (ErrOld _ _ Eq))).
  assert (F : forall z, ep <> Vptr flag z) by (intros z Eq; exact (FlagFresh (ErrOld _ _ Eq))).
  set (keep := (trace_storage ep * (ConfigOwned.heap_ids ids * (fold_right_sepcon (ProductionReaderLine.reader_result_cells (ptr cfg) gv phase None) *
    (ProductionConfigStorage.initial_config_padding cfg * (memory_block Tsh 152 (ptr action) *
      (dry original Tsh (flag,0) 1 * (dry original Tsh (info,0) 128 * TT)))))))%logic).
  assert (Priv : ((ProductionStartupFrame.errno_bytes eb eo * dry original Tsh (rb,0) 16) * keep)%logic (m_phi jm)).
  { unfold keep. rewrite <- ProductionEmptyCleanup.room. eapply WritevMemory.use_derives; [|exact Saved]. unfold rest.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (StoreFrame : Mem.unchanged_on (outside_run rb ep) (m_dry jm) m).
  { eapply Mem.store_unchanged_on; [exact Store|]. intros z Bound [Away _]. apply (Away eq_refl). cbn in Bound; lia. }
  assert (Refresh : forall last, errno_effect ep m last -> exists post, m_dry post = last /\
    ghost_of (m_phi post) = ghost_of (m_phi jm) /\ (keep * (dry last Tsh (rb,0) 16 * TT))%logic (m_phi post)).
  { intros last (Access' & _ & Same). eapply refresh_run_frame; [exact Priv| |now rewrite Access', (Mem.store_access _ _ _ _ _ _ Store)].
    rewrite <- Ptr. eapply Mem.unchanged_on_trans; [exact StoreFrame|].
    eapply Mem.unchanged_on_implies; [exact Same|intros b z [_ Outside] _; exact Outside]. }
  exists rb,flag,m. refine (conj Run (conj Flag (conj Store (conj (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup)
    (conj Status (conj R (conj F (conj _ (conj _ (conj _ (conj _ _))))))))))).
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Store); [exact Semid|cbn; lia].
  - rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Store); [exact Zero|left; congruence].
  - split.
    + destruct (Refresh m ltac:(split; [reflexivity|]; split; [now intros d b Before|apply Mem.unchanged_on_refl]))
        as (post & Dry & _ & Own). rewrite <- Dry. eapply storage_image with (F := TT); [exact Link|].
      rewrite <- ProductionEmptyCleanup.room. rewrite <- ProductionEmptyCleanup.room at 1.
      eapply WritevMemory.use_derives; [|exact Own]. unfold keep. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
    + split.
      * split.
        -- destruct Initialized as (err & E). exists err. rewrite Address in E |- *. cbn [Mem.loadv] in E |- *.
           rewrite (Mem.load_store_other _ _ _ _ _ _ Store); [exact E|left; intro Eq; subst eb'; exact (R _ Address)].
        -- exists eb',eo'. split; [exact Address|]. split; [|exact (proj2 Write)].
           intros z H. unfold Mem.perm. rewrite (Mem.store_access _ _ _ _ _ _ Store), Perm, <- Access. exact (proj1 Write _ H).
      * exists cell,stream. refine (conj Symbol (conj Apart (conj _ Channel))).
        destruct Channel0 as (log & (_ & c & Sym & Live & _) & _). rewrite Symbol in Sym. injection Sym as <-.
        rewrite (Mem.load_store_other _ _ _ _ _ _ Store); [|left; intro Eq; subst cell; exact (Fresh Live)].
        eapply Mem.load_unchanged_on; [exact Frame| |exact Read]. intros z _ ofs Eq. contradiction (Apart ofs).
  - intros j last ts Effect Code At In Shut Ids Clear.
    destruct (Refresh _ Effect) as (post & Dry & Ghost' & Own). subst last.
    assert (Final : failure_caller program cfg action rb flag info (m_dry post) original phase (m_phi post)).
    { unfold failure_caller, retained_stack. rewrite <- ProductionEmptyCleanup.room. rewrite <- ProductionEmptyCleanup.room at 1.
      eapply WritevMemory.use_derives; [|exact Own]. unfold keep, ids, gv. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    refine (failed_main_destroys_config points program call run ep le te _ cfg action rb flag info before original (m_dry post) phase post j
      Link Exec Fair Config Info Action Run Flag Stack Distinct Cleanup _ Final _ Prefix Opened At (eq_trans Ids Ledger) (eq_trans In Input) Shut Clear).
    + exists ts. exact (conj Code (after_close_destroy _ _ _ _ _ Link Config Global)).
    + eapply (ProductionFailureOpen.heap_frame _ _ _ (fun _ _ => False) Heap (eq_trans Ghost' Ghost)).
      eapply Mem.unchanged_on_trans with (P := fun _ _ => False); [|eapply Mem.unchanged_on_implies; [exact (proj2 (proj2 Effect))|tauto]].
      eapply Mem.unchanged_on_trans; [eapply Mem.unchanged_on_implies; [exact Kept|tauto]|].
      eapply Mem.unchanged_on_implies; [exact StoreFrame|tauto].
Qed.
