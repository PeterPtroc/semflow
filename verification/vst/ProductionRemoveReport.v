From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionRootKernel ProductionStartupFrame
  ProductionReportReturn ProductionMainInitialize ProductionDeniedReply IpcRemoveReturn IpcSetallFailure
  ProductionTraceStorage ProductionCreateReturn ProductionRestoreErrno.
From SemFlow Require ConfigLibc ConfigOwned ConfigWords IpcCreateReturn MainCleanupEntry ProcessLinuxFile
  ProductionDiagnostics ProductionReaderLiterals ProductionStoredLiteral ProductionSoloPath ProgramLink WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation slots v a := (ConfigOwned.owned (IpcCreateReturn.stack_slots v a)).
Local Notation message := "semctl IPC_RMID after SETALL failure"%string.
Local Notation block_at p := (ProductionReaderLiterals.reader_literal_block p IpcRemoveReturn.label).

Lemma ipc_report_text program ep m : ProgramLink.linked = Some program -> trace_image program ep m ->
  Genv.find_symbol (globalenv program) IpcRemoveReturn.label = Some (block_at program) /\
  ConfigLibc.dry_cstring m (Vptr (block_at program) Ptrofs.zero) (ConfigWords.bytes message).
Proof.
  intros Link Image. apply (ProductionStoredLiteral.stored_literal _ _ _ _ _ Image).
  - apply in_or_app. right. apply in_or_app. right. now left.
  - assert (Check : match ProgramLink.linked with Some p =>
      ProductionReaderLiterals.reader_literal_initialized p (IpcRemoveReturn.label, ConfigWords.bytes message) = true
      | None => False end) by (vm_compute; reflexivity).
    rewrite Link in Check. exact Check.
Qed.

Theorem denied_remove_reports points program call run eb eo n w k values arg cap sid err jm view F :
  let ep := Vptr eb eo in let owner := reserved_trace (shared_block view) ep in
  let caller := remove_cont k values arg cap sid ep err in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  denied_request points program call run ep n w (MainCleanupEntry.at_remove_request caller sid (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  eb <> shared_block view -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  values <> shared_block view -> arg <> shared_block view ->
  (errno_bytes eb eo * (slots values arg * (owner * F)))%logic (m_phi jm) ->
  exists i, (n < i)%nat /\ writer_frame (at_state run n) (at_state run i) /\
    error_return call run ep i k view (semaphore_set w) (errno_bytes eb eo * (owner * F))%logic.
Proof.
  intros ep owner caller Link Exec Fair Denied Map Sync Private Align V A Frame.
  destruct (denied_call_reply points program call run eb eo n w _ _ _ _ _ _ jm view _ Denied Map Sync Private Frame)
    as (replied & ready & code & At & Alone & Mapped & Same & _ & Import & Load & Kept & Resources).
  assert (Image : trace_image program ep (m_dry ready)).
  { eapply (storage_image program ep ready (errno_bytes eb eo * (slots values arg * F))%logic Link).
    eapply WritevMemory.use_derives; [|exact Kept]. unfold owner,reserved_trace. entailer!. }
  destruct (ipc_report_text _ _ _ Link Image) as [Symbol String].
  pose proof (denied_requests_perror program k values arg cap sid ep err (m_dry ready) _ Link Symbol) as Path.
  destruct (ProductionSoloPath.fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair At Alone
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping replied) Path ltac:(rewrite Mapped; exact Import)))
    as (t & mid & _ & Le & Here & Only & R1 & M1 & S1 & _).
  destruct (fair_mapped_perror points program call run mid eb eo _ _ ready view message (Int.repr code) t _
    Exec Fair Here Only (eq_trans M1 Mapped) Private Import String Load Align Kept)
    as (i & after & final & Later & End & Final & M2 & S2 & Fresh & Owned & R2).
  exists i. split; [lia|]. split.
  - exact (join_writer_frame _ _ _ (attached_writer_frame _ _ (ProductionRootKernel.attached_trans _ _ _ Resources R1)) R2).
  - rewrite <- Same, <- S1, <- S2. exact (fair_restore_and_release points program call run eb eo i after _ k values arg
      cap sid err Int.mone final view _ Link Exec Fair End Final M2 Fresh Private Align V A
      (reported_requests_errno _ _ _ _ _ _ Link) Owned).
Qed.
