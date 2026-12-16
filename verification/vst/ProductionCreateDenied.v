From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel ProductionStartupFrame
  ProductionReportReturn ProductionMainInitialize IpcRemoveReturn IpcSetallFailure ProductionTraceStorage
  ProductionCreateReturn ProductionRestoreErrno ProductionSetallFailure ProductionRemoveChoice ProductionRemoveReport.
From SemFlow Require IpcCreateInit IpcCreateScheduled ProductionDiagnostics ProductionLiteralSchedule ProgramLink.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Theorem setall_failure_returns points program call run eb eo n w k values arg cap sid jm view F :
  let owner := reserved_trace (shared_block view) (Vptr eb eo) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  denied_request points program call run (Vptr eb eo) n w (IpcCreateInit.setall_request sid (Vptr arg Ptrofs.zero)
    (IpcCreateScheduled.setall_reply k values arg cap sid) (m_dry jm)) ->
  mapping w = Some view -> semaphore_set w = Some (sid,zero_adj) -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  eb <> shared_block view -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  values <> shared_block view -> arg <> shared_block view ->
  (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) *
    (errno_bytes eb eo * (owner * F)))%logic (m_phi jm) ->
  exists i sem, (n < i)%nat /\ writer_frame (at_state run n) (at_state run i) /\
    (cleanup_available run -> sem = None) /\
    error_return call run (Vptr eb eo) i k view sem (errno_bytes eb eo * (owner * F))%logic.
Proof.
  intros owner Link Exec Fair Denied Map SetAt Sync Private Align V A Frame.
  destruct (setall_failure_reaches_remove points program call run eb eo n w k values arg cap sid jm view _
    Link Exec Fair Denied Map SetAt Sync Private Frame)
    as (t & mid & ready & err & Later & At & Alone & Mapped & SemAt & Import & Owned & R1 & Moves).
  destruct (fair_remove_choice points program call run mid _ _ sid _ _ t Link Exec Fair At Alone
    ltac:(rewrite Mapped; exact Import) SemAt) as (j & Steps & Le & R2 & Choice).
  pose proof (attached_writer_frame _ _ (ProductionRootKernel.attached_trans _ _ _ R1 R2)) as R.
  destruct Choice as [[Failed Unavailable]|(after & Event & Here & Only & M & Empty & Adj & Project)].
  - destruct (denied_remove_reports points program call run eb eo j mid k values arg cap sid err ready view F
      Link Exec Fair Failed Mapped Import Private Align V A Owned) as (i & Lt & Keep & Return).
    exists i, (semaphore_set mid). split; [lia|]. exact (conj (join_writer_frame _ _ _ R Keep)
      (conj (fun Clean => False_rect _ (Unavailable Clean)) Return)).
  - exists (S j), (semaphore_set after). split; [lia|]. split.
    + eapply join_writer_frame; [exact R|]. unfold writer_frame, ProductionLiteralSchedule.report_frame.
      rewrite Project. repeat split; try reflexivity. cbn [project_kernel acquired_resources]. now rewrite app_nil_r.
    + split; [exact (fun _ => Empty)|].
      exact (fair_restore_and_release points program call run eb eo (S j) after _ k values arg cap sid err Int.zero ready view _
        Link Exec Fair Here Only (eq_trans M Mapped) Import Private Align V A
        (removed_requests_errno _ _ _ _ _ _ _ _ _ Link) Owned).
Qed.
