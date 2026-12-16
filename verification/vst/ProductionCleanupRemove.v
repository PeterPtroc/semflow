From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCleanupEntry MainRemoveReplies ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionCleanupRoot ProductionCleanupReport ProductionCleanupWarning
  ProductionRemoveChoice ProductionDeniedReply ProductionReportReturn.
From SemFlow Require IpcCreateInit MainMmap ProductionMainRead ProductionDiagnostics ProgramLink.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation code := MainMmap.linked_main.

Lemma attached_cleanup call ep view st s w : attached_root call w s -> root_alone call ep st w -> mapping w = Some view ->
  cleanup_root call ep (Some view) st s.
Proof.
  intros [Host Call Idle Det Closed] Alone Map. unfold cleanup_root. rewrite Host. exact (conj Call (conj Alone (conj Map (conj Idle (conj Det Closed))))).
Qed.

Theorem fair_remove_reply points program call run view eb eo k sid values jm F n :
  let ep := Vptr eb eo in let b := shared_block view in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> eb <> b ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> cleanup_owned b eb eo F (m_phi jm) ->
  cleanup_root call ep (Some view) (at_remove_request k sid (m_dry jm)) (at_state run n) ->
  semaphore_set (host_of (at_state run n)) = Some (sid,values) ->
  exists j ready v, (n < j)%nat /\ cleanup_root call ep (Some view)
    (Returnstate (Vint v) (remove_kernel_cont k sid) (m_dry ready)) (at_state run j) /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\ cleanup_owned b eb eo F (m_phi ready) /\
    cleanup_reply v ready eb eo /\ writer_frame (at_state run n) (at_state run j) /\
    (cleanup_available run -> semaphore_set (host_of (at_state run j)) = None).
Proof.
  intros ep b Link Exec Fair Private Sync Own (Call & Only & Map & Idle & Det & Closed) Sem.
  assert (At : attached_root call (host_of (at_state run n)) (at_state run n)) by (now constructor).
  destruct (fair_remove_choice _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair At Only ltac:(rewrite Map; exact Sync) Sem)
    as (i & _ & Le & Frame & [(Denied & Fault)|(after & _ & Root & Alone & M & Empty & _ & Project)]).
  - unfold at_remove_request in Denied. unfold ep in Denied.
    destruct (denied_call_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ jm view _ Denied Map Sync Private Own)
      as (after & ready & err & Root & Alone & M & _ & _ & Import & Load & Kept & Step).
    exists (S i),ready,Int.mone. split; [lia|].
    refine (conj (attached_cleanup _ _ _ _ _ _ Root Alone M) (conj Import (conj Kept (conj _ (conj _ _))))).
    + right. split; [reflexivity|]. exists (Int.repr err). exact Load.
    + exact (join_writer_frame _ _ _ (attached_writer_frame _ _ Frame) (attached_writer_frame _ _ Step)).
    + intro Good. contradiction.
  - exists (S i),jm,Int.zero. split; [lia|].
    refine (conj (attached_cleanup _ _ _ _ _ _ Root Alone (eq_trans M Map))
      (conj Sync (conj Own (conj (or_introl eq_refl) (conj _ _))))).
    + eapply join_writer_frame; [exact (attached_writer_frame _ _ Frame)|].
      rewrite Project. unfold writer_frame,ProductionLiteralSchedule.report_frame. cbn. rewrite app_nil_r. repeat split.
    + intro Good. rewrite (attached_host _ _ _ Root). exact Empty.
Qed.

Theorem fair_failed_remove points program call run view eb eo le te sid values jm F n :
  let ep := Vptr eb eo in let b := shared_block view in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le -> failed_result te ->
  eb <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> cleanup_owned b eb eo F (m_phi jm) ->
  cleanup_root call ep (Some view) (at_remove_request (cleanup_remove_cont outer le te sid) sid (m_dry jm)) (at_state run n) ->
  semaphore_set (host_of (at_state run n)) = Some (sid,values) ->
  exists j ready regs, (n < j)%nat /\ cleanup_root call ep (Some view)
    (State code after_remove_cleanup outer le regs (m_dry ready)) (at_state run j) /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\ cleanup_owned b eb eo F (m_phi ready) /\
    failed_result regs /\ PTree.get _output_fd regs = PTree.get _output_fd te /\
    writer_frame (at_state run n) (at_state run j) /\
    (cleanup_available run -> semaphore_set (host_of (at_state run j)) = None).
Proof.
  intros ep b Link Exec Fair Layout Status Private Align Sync Own At Sem.
  destruct (fair_remove_reply _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Private Sync Own At Sem)
    as (i & mid & v & I & Root & Import & Cells & Reply & Writer & Removed).
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Root Import (remove_checked _ _ _ _ _ _)) as (h & H & Here & First).
  destruct (fair_cleanup_warning points program call run (Some view) b eb eo le _ _ _ _ "remove semaphores"%string v mid F h
    Link Exec Fair Layout ltac:(do 19 right; left;reflexivity) eq_refl ltac:(intros z [= <-]; exact Private) Align Import Cells Here Reply)
    as (t & ready & regs & T & Skip & Refresh & Kept & Result & Out & Middle).
  { intro Ok. unfold failed_result,tested_remove. repeat rewrite PTree.gso by discriminate. exact Status. }
  unfold tested_remove in Out. repeat rewrite PTree.gso in Out by discriminate.
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Skip Refresh (resume_cleanup _ _ _ _ _ _)) as (j & J & End & Last).
  destruct (cleanup_join _ _ _ (cleanup_control _ _ First) (cleanup_join _ _ _ Middle (cleanup_control _ _ Last))) as (Frame & Same).
  exists j,ready,regs. split; [lia|]. exact (conj End (conj Refresh (conj Kept (conj Result
    (conj Out (conj (join_writer_frame _ _ _ Writer Frame) (fun Good => eq_trans Same (Removed Good)))))))).
Qed.
