From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainForkEntry MainForkReturn MainAbortCall ProductionExecution
  ProductionRootKernel ProductionStartupFrame ProductionTraceStorage ProductionMainLiterals ProductionReportReturn
  ProductionCleanupWarning ProductionSoloPath.
From SemFlow Require ConfigWords MainChildEntry ProcessLinuxFile ProductionDiagnostics ProgramLink WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Theorem fair_fork_warning points program call run n w view rb cfg eb eo k children producers status te jm old F :
  let b := shared_block view in let ep := Vptr eb eo in let ve := MainChildEntry.child_env children producers status in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> attached_root call w (at_state run n) ->
  root_alone call ep (Returnstate (Vint Int.mone) (fork_cont (Kseq reap_tail k) ve te) (m_dry jm)) w ->
  call_cont k = k -> PTree.get _run te = Some (ptr rb) -> PTree.get _config te = Some (ptr cfg) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> eb <> b ->
  Mem.load Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) = Some (Vint old) -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  cleanup_owned b eb eo F (m_phi jm) ->
  exists j after ready, (n < j)%nat /\ attached_root call after (at_state run j) /\
    root_alone call ep (abort_request k ve (fork_temps te Int.mone) rb cfg children (m_dry ready)) after /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\ cleanup_owned b eb eo F (m_phi ready) /\
    writer_frame (at_state run n) (at_state run j).
Proof.
  intros b ep ve Link Exec Fair At Alone Tail Run Cfg Map Sync Private Load Align Own.
  assert (Listed : In (___stringlit_12,ConfigWords.bytes "fork"%string) main_texts) by (do 8 right; left; reflexivity).
  assert (Image : trace_image program ep (m_dry jm)).
  { eapply (storage_image program ep jm (errno_bytes eb eo * F)%logic Link).
    eapply WritevMemory.use_derives; [|exact Own]. unfold cleanup_owned,reserved_trace,ep. entailer!. }
  destruct (main_literal _ _ _ _ _ Link Image Listed) as (Symbol & Text & _).
  pose proof (fork_warning_path _ (Kseq reap_tail k) children producers status te Link Symbol) as Steps.
  pose proof (ClightControl.control_path_at _ _ _ (m_dry jm) Steps) as Path.
  destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair At Alone
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping w) Path ltac:(rewrite Map; exact Sync)))
    as (t & here & _ & Le & Root & Site & R1 & M1 & S1 & _).
  destruct (fair_mapped_perror points program call run here eb eo _ _ jm view "fork"%string old t _ Exec Fair Root Site
    (eq_trans M1 Map) Private Sync Text Load Align Own)
    as (i & replied & ready & Lt & Here & Only & M2 & S2 & Fresh & Keep & R2).
  pose proof (fork_warning_abort _ k children producers status te rb cfg Link Tail Run Cfg) as Dispatch.
  pose proof (ClightControl.control_path_at _ _ _ (m_dry ready) Dispatch) as Abort.
  destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair Here Only
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping replied) Abort ltac:(rewrite M2; exact Fresh)))
    as (j & after & _ & End & Final & Called & R3 & M3 & S3 & _).
  exists j,after,ready. split; [lia|]. refine (conj Final (conj Called (conj (eq_trans M3 M2)
    (conj (eq_trans S3 (eq_trans S2 S1)) (conj Fresh (conj Keep _)))))).
  exact (join_writer_frame _ _ _ (attached_writer_frame _ _ R1) (join_writer_frame _ _ _ R2 (attached_writer_frame _ _ R3))).
Qed.
