From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionRootKernel ProductionStartupFrame
  ProductionLiteralSchedule ProductionMappedReport ProductionReportReturn ProductionLibc ProductionCleanupRoot
  ProductionCleanupDispatch ProductionReadStat.
From SemFlow Require ConfigEndDiagnostics ConfigHeap ConfigLibc ConfigReadReportIO ConfigWords ProcessDiagnostics
  ProductionDiagnosticFrame ProductionDiagnostics ProductionReadRequests ProductionWaitFrame ProgramLink.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation request msg k m := (Callstate perror_external [msg] k m).

Definition region_private region b := forall v, region = Some v -> b <> shared_block v.
Lemma region_errno_sync p eb eo m error out region : errno_cell p = Vptr eb eo -> region_private region eb ->
  import_shared region m = Some m -> ConfigReadReportIO.report_errno p m error out -> import_shared region out = Some out.
Proof.
  intros Ptr Private Sync Err. destruct region as [v|]; [|reflexivity].
  exact (private_report_sync _ _ _ _ _ _ _ Ptr (Private v eq_refl) Sync Err).
Qed.
Lemma region_errno_frame p eb eo jm error out F : errno_cell p = Vptr eb eo ->
  (errno_bytes eb eo * F)%logic (m_phi jm) -> ConfigReadReportIO.report_errno p (m_dry jm) error out ->
  exists ready, m_dry ready = out /\ (errno_bytes eb eo * F)%logic (m_phi ready).
Proof.
  intros Ptr Own Err. destruct error as [err|].
  - unfold ConfigReadReportIO.report_errno,set_errno in Err. rewrite Ptr in Err.
    exact (ProductionWaitFrame.errno_bytes_store jm eb eo (int_arg err) out F Own Err).
  - exists jm. split; [symmetry; exact Err|exact Own].
Qed.

Theorem fair_cleanup_perror points program call run region eb eo msg k jm label old n F :
  let ep := Vptr eb eo in let m := m_dry jm in let st := request msg k m in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> cleanup_root call ep region st (at_state run n) ->
  region_private region eb -> import_shared region m = Some m ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) ->
  Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (Vint old) -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  (errno_bytes eb eo * F)%logic (m_phi jm) ->
  exists j ready, (n < j)%nat /\ cleanup_root call ep region (Returnstate Vundef k (m_dry ready)) (at_state run j) /\
    import_shared region (m_dry ready) = Some (m_dry ready) /\ (errno_bytes eb eo * F)%logic (m_phi ready) /\
    writer_frame (at_state run n) (at_state run j) /\
    semaphore_set (host_of (at_state run j)) = semaphore_set (host_of (at_state run n)).
Proof.
  intros ep m st Link Exec Fair Root Private Sync Label Load Align Owned.
  set (p := process None ep (Running st)).
  destruct (ProductionDiagnosticFrame.reachable_report_ready _ _ _ _ (execution_reaches_states _ _ _ _ Exec n))
    as (log & Log & Owner & Stream).
  destruct (ProductionReadStat.produce_perror_reply p (ProcessDiagnostics.stderr_pointer log)
    (ProcessDiagnostics.stderr_error_text log) label msg k m old Stream Label Load
    (ex_intro _ eb (ex_intro _ eo (conj eq_refl (errno_bytes_access _ _ _ _ Align Owned))))) as (a & e & out & Report).
  assert (Post : import_shared region out = Some out).
  { destruct (ProductionReadRequests.end_report_returns_perror p _ _ _ msg k m _ _ _ Report)
      as (m' & error & Eq & Errno & _). injection Eq as <-.
    exact (region_errno_sync p eb eo _ _ _ _ eq_refl Private Sync Errno). }
  assert (Untimed : ~ timed_control st) by (unfold st,timed_control,kernel_control,perror_external; simpl; intuition discriminate).
  destruct (fair_cleanup_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root eq_refl Untimed Sync)
    as (t & reply & next & view & Le & Here & Frame & Action & Export & [[Ok [updated [Reply Update]]]|(effects & Bad & _)]).
  { intros s At (_ & _ & _ & Lib & _). eapply cleanup_libc_enabled with (next := Returnstate Vundef k out);
      [exact At|exact Sync| |exact Post].
    eapply (ReportError s (root_pid call) p st (Returnstate Vundef k out) log label a e); [rewrite Lib;exact Log|exact Owner|exact Report]. }
  2: { inversion Bad. }
  clear Report. inversion Reply; subst.
  - match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free end.
  - match goal with R : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
      destruct (ProductionReadRequests.end_report_returns_perror _ _ _ _ _ _ _ _ _ _ R) as (result & err & -> & Errno & _)
    end.
    pose proof (region_errno_sync p eb eo _ _ _ _ eq_refl Private Sync Errno) as Import.
    change (export_shared region result = Some view) in Export.
    rewrite (shared_snapshot_round_trip _ _ _ Import) in Export. injection Export as <-.
    destruct (region_errno_frame p eb eo jm _ _ F eq_refl Owned Errno) as (ready & Dry & Keep). subst result.
    exists (S t),ready. rewrite Update. split; [lia|]. split.
    + eapply cleanup_update; [exact Here|exact (proj2 (proj2 (proj2 (proj2 (proj2 Here)))))].
    + refine (conj Import (conj Keep (conj _ _))).
      * eapply join_writer_frame; [exact (attached_writer_frame _ _ Frame)|]. unfold writer_frame,report_frame. repeat split.
      * destruct Frame as (_ & _ & _ & _ & _ & _ & _ & Sem & _). exact Sem.
  - match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end.
Qed.
