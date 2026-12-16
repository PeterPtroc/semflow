From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCleanupReplies ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionCleanupRoot ProductionCleanupReport ProductionCleanupClose
  ProductionMapClose ProductionOutputFile ProductionCleanupWarning.
From SemFlow Require MainUnusedCleanup ProductionMainSignal ProductionDiagnostics ProgramLink.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Theorem fair_finish_unmap points program call run region b eb eo le te fd v jm F n :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le ->
  PTree.get _output_fd te = Some (Vint fd) -> fd <> Int.mone ->
  region_private region eb -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  import_shared region (m_dry jm) = Some (m_dry jm) -> cleanup_owned b eb eo F (m_phi jm) ->
  cleanup_root call ep region (Returnstate (Vint v) (MainUnusedCleanup.unmap_reply le te b) (m_dry jm)) (at_state run n) ->
  cleanup_reply v jm eb eo -> (v = Int.zero -> failed_result te) ->
  exists j ready regs, (n <= j)%nat /\ cleanup_root call ep region
    (close_request fd (final_close le regs) (m_dry ready)) (at_state run j) /\
    import_shared region (m_dry ready) = Some (m_dry ready) /\ cleanup_owned b eb eo F (m_phi ready) /\
    failed_result regs /\ cleanup_frame (at_state run n) (at_state run j).
Proof.
  intros ep Link Exec Fair Layout Fd Valid Private Align Sync Own Root Reply Status.
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Root Sync (unmap_checked _ _ _ _ _ _)) as (i & I & At & First).
  destruct (fair_cleanup_warning points program call run region b eb eo le _ _ _ _ "munmap"%string v jm F i
    Link Exec Fair Layout ltac:(do 21 right; left;reflexivity) eq_refl Private Align Sync Own At Reply)
    as (t & ready & regs & T & Skip & Import & Kept & Result & Out & Middle).
  { intro Ok. unfold failed_result,tested_unmap. repeat rewrite PTree.gso by discriminate. exact (Status Ok). }
  unfold tested_unmap in Out. repeat rewrite PTree.gso in Out by discriminate.
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Skip Import (request_final_close _ _ _ _ _ Link
    (ProductionMainSignal.main_global_slot le _close Layout eq_refl) (eq_trans Out Fd) Valid)) as (j & J & End & Last).
  exists j,ready,regs. split; [lia|]. exact (conj End (conj Import (conj Kept (conj Result
    (cleanup_join _ _ _ (cleanup_control _ _ First) (cleanup_join _ _ _ Middle (cleanup_control _ _ Last))))))).
Qed.

Definition closed_frame before after := active_output after = None /\ output_handle after = None /\
  allocations (libc after) = allocations (libc before) /\ acquired_resources after = acquired_resources before /\
  semaphore_set (host_of after) = semaphore_set (host_of before).

Theorem fair_finish_close points program call run region b eb eo le te fd jm F n :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  region_private region eb -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  import_shared region (m_dry jm) = Some (m_dry jm) -> cleanup_owned b eb eo F (m_phi jm) ->
  cleanup_root call ep region (close_request fd (final_close le te) (m_dry jm)) (at_state run n) ->
  failed_result te ->
  exists j ready regs, (n < j)%nat /\ cleanup_root call ep region (ready_destroy le regs (m_dry ready)) (at_state run j) /\
    import_shared region (m_dry ready) = Some (m_dry ready) /\ cleanup_owned b eb eo F (m_phi ready) /\
    failed_result regs /\ closed_frame (at_state run n) (at_state run j).
Proof.
  intros ep Link Exec Fair Layout Handle Private Align Sync Own Root Status.
  destruct (fair_cleanup_close _ _ _ _ _ _ _ _ _ jm n _ Link Exec Fair Root Handle Private Sync Own)
    as (i & mid & v & I & Here & Import & Kept & Active & Closed & Ids & Ledger & Sem & Choice).
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Here Import (close_checked _ _ _ _ _)) as (t & T & At & First).
  assert (Reply : cleanup_reply v mid eb eo) by (destruct Choice as [Ok|(Eq & _ & Load)]; [left|right;split];assumption).
  destruct (fair_cleanup_warning points program call run region b eb eo le _ _ _ _ "close output"%string v mid F t
    Link Exec Fair Layout ltac:(do 4 right; left;reflexivity) eq_refl Private Align Import Kept At Reply)
    as (j & ready & regs & J & End & Sync' & Own' & Result & _ & Last).
  { intro Ok. unfold failed_result,tested_close. repeat rewrite PTree.gso by discriminate. exact Status. }
  destruct (cleanup_join _ _ _ (cleanup_control _ _ First) Last) as ((A & _ & _ & _ & D & L & H & _) & S).
  exists j,ready,regs. split; [lia|]. refine (conj End (conj Sync' (conj Own' (conj Result _)))).
  unfold closed_frame. rewrite A,H,D,L,S. repeat split;assumption.
Qed.
