From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionRootKernel ProductionStartupFrame
  ProductionLiteralSchedule ProductionMappedReport ProductionSoloIO ProductionLibc.
From SemFlow Require ConfigLibc ConfigReadReportIO ConfigWords ProductionDiagnosticFrame ProductionDiagnostics
  ProductionReadStat ProductionWaitFrame.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition writer_frame before after := active_output after = active_output before /\ report_frame before after.
Lemma attached_writer_frame a b : attached_resources a b -> writer_frame a b.
Proof. intros [W R]. exact (conj W (ordinary_report_frame _ _ R)). Qed.
Lemma join_writer_frame a b c : writer_frame a b -> writer_frame b c -> writer_frame a c.
Proof. intros [W R] [W' R']. exact (conj (eq_trans W' W) (join_report_frame _ _ _ R R')). Qed.

Theorem fair_mapped_perror points program call run w eb eo msg k jm view label old n F :
  execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) ->
  root_alone call (Vptr eb eo) (Callstate ProductionReadStat.perror_external [msg] k (m_dry jm)) w ->
  mapping w = Some view -> eb <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  ConfigLibc.dry_cstring (m_dry jm) msg (ConfigWords.bytes label) ->
  Mem.load Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) = Some (Vint old) -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  (errno_bytes eb eo * F)%logic (m_phi jm) ->
  exists j after ready, (n < j)%nat /\ attached_root call after (at_state run j) /\
    root_alone call (Vptr eb eo) (Returnstate Vundef k (m_dry ready)) after /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    (errno_bytes eb eo * F)%logic (m_phi ready) /\ writer_frame (at_state run n) (at_state run j).
Proof.
  intros Exec Fair Root Alone Map Private Sync Label Load Align Owned.
  pose proof (ProductionDiagnosticFrame.reachable_report_ready _ _ _ _ (execution_reaches_states _ _ _ _ Exec n)) as Ready.
  pose proof (mapped_perror_enabled points program _ _ _ _ _ _ _ _ _ _ _ Root Alone Map Private Sync Ready Label Load
    (errno_bytes_access _ _ _ _ Align Owned)) as Enabled.
  destruct (fair_solo_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Fair Root Alone Enabled)
    as (t & e & Time & Here & Frame & _ & _ & Selected & Step).
  destruct (mapped_perror_selected _ _ _ _ _ _ _ _ _ _ _ _ _ Here Alone Map Private Sync Selected Step)
    as (out & error & log & attempt & emitted & _ & Update & Errno & Post).
  assert (Kept : exists ready, m_dry ready = out /\ (errno_bytes eb eo * F)%logic (m_phi ready)).
  { destruct error as [err|].
    - exact (ProductionWaitFrame.errno_bytes_store jm eb eo (int_arg err) out F Owned Errno).
    - exists jm. split; [symmetry; exact Errno|exact Owned]. }
  destruct Kept as (ready & Dry & Keep). subst out.
  exists (S t). rewrite Update. eexists _,ready. split; [lia|].
  split; [constructor; [reflexivity|exact (attached_launch _ _ _ Here)|exact (attached_idle _ _ _ Here)|
    exact (attached_view _ _ _ Here)|exact (attached_closed _ _ _ Here)]|].
  split.
  - unfold root_alone in *. cbn [host_of update_libc merge_runtime host_mapping runtime ProcessSleep.timed_process_host processes
      update_life replace_processes parent_pid errno_cell]. rewrite (attached_host _ _ _ Here), Alone, PTree.set2. reflexivity.
  - refine (conj _ (conj _ (conj Post (conj Keep _)))).
    + unfold host_of, update_libc, merge_runtime. rewrite (attached_view _ _ _ Here). reflexivity.
    + change (semaphore_set (host_of (at_state run t)) = semaphore_set w). now rewrite (attached_host _ _ _ Here).
    + eapply join_writer_frame; [exact (attached_writer_frame _ _ Frame)|]. unfold writer_frame, report_frame. repeat split.
Qed.
