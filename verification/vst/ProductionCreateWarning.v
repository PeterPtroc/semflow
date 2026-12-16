From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCreateFailure ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionReportReturn ProductionMainLiterals ProductionTraceStorage ProductionSoloPath.
From SemFlow Require ConfigWords MainClose MainIpcEntry MainMmap ProcessLinuxFile ProductionMainChildren
  ProductionDiagnostics ProductionMainRead ProductionMainSignal ProgramLink WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainMmap.linked_main.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation label := "initialize semaphores"%string.

Definition warning_frame view rb eb eo F :=
  (errno_bytes eb eo * (reserved_trace (shared_block view) (Vptr eb eo) *
    (MainClose.run_args Tsh (ptr rb) (ptr (shared_block view)) Int.mone * F)))%logic.
Lemma warning_image program view rb eb eo F jm : ProgramLink.linked = Some program ->
  warning_frame view rb eb eo F (m_phi jm) -> trace_image program (Vptr eb eo) (m_dry jm).
Proof.
  intros Link Owned. eapply (storage_image program _ jm (errno_bytes eb eo *
    (MainClose.run_args Tsh (ptr rb) (ptr (shared_block view)) Int.mone * F))%logic Link).
  eapply WritevMemory.use_derives; [|exact Owned]. unfold warning_frame,reserved_trace. entailer!.
Qed.

Theorem fair_creation_warning points program call run n w view rb eb eo le te cap jm old F :
  let b := shared_block view in let ep := Vptr eb eo in let regs := denied_regs le te b cap in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> attached_root call w (at_state run n) ->
  root_alone call ep (Returnstate (Vint Int.mone) (MainIpcEntry.create_cont outer le te b cap) (m_dry jm)) w ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  rb <> b -> eb <> b -> PTree.get _run le = Some (rb,MainClose.t_run) -> ProductionMainChildren.main_layout le ->
  Mem.loadv Mint32 (m_dry jm) ep = Some (Vint old) -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  warning_frame view rb eb eo F (m_phi jm) ->
  exists j after ready, (n < j)%nat /\ attached_root call after (at_state run j) /\
    root_alone call ep (State code (Sgoto _cleanup) denied_tail le regs (m_dry ready)) after /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\ warning_frame view rb eb eo F (m_phi ready) /\
    writer_frame (at_state run n) (at_state run j).
Proof.
  intros b ep regs Link Exec Fair At Alone Map Sync RunPrivate Private Run Layout Load Align Frame.
  assert (Listed : In (___stringlit_22,ConfigWords.bytes label) main_texts) by (do 18 right; left; reflexivity).
  pose proof (warning_image _ _ _ _ _ _ _ Link Frame) as Image.
  pose proof (proj1 (main_literal _ _ _ _ _ Link Image Listed)) as Symbol.
  set (owner := reserved_trace b ep).
  set (rest := (errno_bytes eb eo * (owner * F))%logic).
  destruct (failed_create_path program le te rb cap jm view eb eo old rest Link Run
    ltac:(eapply ProductionMainSignal.main_global_slot; [exact Layout|reflexivity])
    ltac:(eapply ProductionMainSignal.main_global_slot; [exact Layout|reflexivity]) Symbol RunPrivate Sync Load Align)
    as (mid & err & Import & Read & Kept & Path).
  { eapply WritevMemory.use_derives; [|exact Frame]. unfold warning_frame,rest,owner,ep,b. cancel. }
  assert (Owned : warning_frame view rb eb eo F (m_phi mid)).
  { eapply WritevMemory.use_derives; [|exact Kept]. unfold warning_frame,rest,owner,ep,b. cancel. }
  destruct (main_literal _ _ _ _ _ Link (warning_image _ _ _ _ _ _ _ Link Owned) Listed) as (_ & Text & _).
  destruct (fair_solo_path _ _ _ _ _ _ (denied_message program le regs (m_dry mid)) _ _ Link Exec Fair At Alone
    ltac:(rewrite Map; exact Path)) as (t & here & _ & Le & Root & Site & R1 & M1 & S1 & _).
  destruct (fair_mapped_perror points program call run here eb eo _ _ mid view label err t _ Exec Fair Root Site
    (eq_trans M1 Map) Private Import Text Read Align Owned)
    as (i & replied & ready & Lt & Here & Only & M2 & S2 & Fresh & Keep & R2).
  assert (Tail : ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate Vundef (denied_cont le regs) (m_dry ready))
    (State code (Sgoto _cleanup) denied_tail le regs (m_dry ready))).
  { eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_returnstate|reflexivity]|].
    eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq|reflexivity]|apply Relation_Operators.rt1n_refl]. }
  destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair Here Only
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping replied) Tail ltac:(rewrite M2; exact Fresh)))
    as (j & after & _ & End & Final & Goto & R3 & M3 & S3 & _).
  exists j,after,ready. split; [lia|]. refine (conj Final (conj Goto (conj (eq_trans M3 M2)
    (conj (eq_trans S3 (eq_trans S2 S1)) (conj Fresh (conj Keep _)))))).
  exact (join_writer_frame _ _ _ (attached_writer_frame _ _ R1) (join_writer_frame _ _ _ R2 (attached_writer_frame _ _ R3))).
Qed.
