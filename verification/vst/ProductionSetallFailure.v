From Coq Require Import Arith Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  ProductionMainInitialize ProductionStartupFrame ProductionDeniedReply IpcSetallFailure ProductionAttachedErrno.
From SemFlow Require ConfigOwned IpcCreateInit IpcCreateReturn IpcCreateScheduled MainCleanupEntry
  ProcessLinuxFile ProductionDiagnostics ProductionSoloPath ProgramLink WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation slots v a := (ConfigOwned.owned (IpcCreateReturn.stack_slots v a)).

Theorem setall_failure_reaches_remove points program call run eb eo n w k values arg cap sid jm view F :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  denied_request points program call run (Vptr eb eo) n w (IpcCreateInit.setall_request sid (Vptr arg Ptrofs.zero)
    (IpcCreateScheduled.setall_reply k values arg cap sid) (m_dry jm)) ->
  mapping w = Some view -> semaphore_set w = Some (sid,zero_adj) -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  eb <> shared_block view ->
  (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) * (errno_bytes eb eo * F))%logic (m_phi jm) ->
  exists j after ready err, (S n <= j)%nat /\ attached_root call after (at_state run j) /\
    root_alone call (Vptr eb eo) (MainCleanupEntry.at_remove_request
      (remove_cont k values arg cap sid (Vptr eb eo) err) sid (m_dry ready)) after /\
    mapping after = Some view /\ semaphore_set after = Some (sid,zero_adj) /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    (errno_bytes eb eo * (slots values arg * F))%logic (m_phi ready) /\
    attached_resources (at_state run n) (at_state run j) /\ root_moves call run (S n) j.
Proof.
  intros Link Exec Fair Denied Map SetAt Sync Private Owned.
  assert (Frame : (errno_bytes eb eo * (slots values arg * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. sep_apply (IpcCreateReturn.setall_args_own_stack values arg cap). cancel. }
  destruct (denied_call_reply points program call run eb eo n w _ _ _ _ _ _ jm view _ Denied Map Sync Private Frame)
    as (replied & ready & err & At & Alone & Mapped & Same & _ & Import & Load & Kept & Resources).
  destruct (fair_attached_errno _ _ _ _ _ _ _ _ _ _ Link Exec Fair At Alone ltac:(rewrite Mapped; exact Import)
    (setall_failure_requests_errno _ _ _ _ _ _ _ Link)) as (i & mid & Pre & Later & Here & Only & R1 & M1 & S1 & _).
  pose proof (saved_errno_requests_remove program k values arg cap sid eb eo (Int.repr err) (m_dry ready) Link Load) as Path.
  destruct (ProductionSoloPath.fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair Here Only
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping mid) Path ltac:(rewrite M1,Mapped; exact Import)))
    as (j & after & Post & Le & End & Final & R2 & M2 & S2 & _).
  exists j,after,ready,(Int.repr err). split; [lia|]. refine (conj End (conj Final (conj _ (conj _ (conj Import (conj Kept (conj _ _))))))).
  - now rewrite M2,M1,Mapped.
  - now rewrite S2,S1,Same,SetAt.
  - exact (ProductionRootKernel.attached_trans _ _ _ Resources (ProductionRootKernel.attached_trans _ _ _ R1 R2)).
  - intros l Bounds. destruct (lt_dec l i); [apply Pre|apply Post]; lia.
Qed.
