From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionRootKernel ProductionStartupFrame
  ProductionCleanupReport ProductionOutputFile ProductionLibc ProductionCleanupRoot ProductionCleanupDispatch.
From SemFlow Require ConfigEndDiagnostics ConfigHeap ConfigReadReportIO ProductionFileOpen ProductionDiagnostics ProgramLink.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma cleanup_close_enabled points program call ep region fd k m s :
  cleanup_root call ep region (close_request fd k m) s -> import_shared region m = Some m ->
  output_handle s = Some (output_descriptor (root_pid call) fd) -> pid_enabled program (linux points) (root_pid call) s.
Proof.
  intros Root Import Handle. set (pid := root_pid call). set (p := process None ep (Running (close_request fd k m))).
  pose proof (cleanup_current _ _ _ _ _ Root) as At. pose proof (cleanup_visible _ _ _ _ _ (Some pid) Root) as Visible.
  destruct Root as (_ & _ & _ & Idle & _).
  exists (ExternalEvent pid ExternalOK), (publish_output s pid p (Returnstate (int_arg 0) k m) region (close_effects s)).
  split; [reflexivity|]. eapply ProductionExternal; [exact At|reflexivity|rewrite Idle;apply PTree.gempty|reflexivity|].
  do 5 right. left. eapply OutputManagement with (before := close_request fd k m) (imported := m).
  - exact At.
  - reflexivity.
  - rewrite Visible. exact Import.
  - apply OutputCloseSuccess with (err := None); [exact Handle|now split].
  - rewrite Visible. exact (shared_snapshot_round_trip _ _ _ Import).
Qed.

Lemma close_effect program s pid p fd k m reply next effects :
  output_reply program s pid p (close_request fd k m) reply next effects ->
  exists v err out, next = Returnstate (Vint v) k out /\ effects = close_effects s /\
    ConfigReadReportIO.report_errno p m err out /\
    (v = Int.zero \/ (v = Int.mone /\ reply = CleanupFailed /\ exists e, err = Some e)).
Proof.
  intro Reply. inversion Reply; subst.
  - exists Int.zero,err,m'. split; [reflexivity|]. split; [reflexivity|]. split; [|now left].
    match goal with H : ProductionFileOpen.errno_reply _ _ _ _ |- _ => exact (proj2 H) end.
  - exists Int.mone,(Some err),m'. split; [reflexivity|]. split; [reflexivity|]. split; [assumption|].
    right. split; [reflexivity|]. split; [reflexivity|]. now exists err.
Qed.

Theorem fair_cleanup_close points program call run region eb eo fd k jm n F :
  let ep := Vptr eb eo in let m := m_dry jm in let st := close_request fd k m in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> cleanup_root call ep region st (at_state run n) ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  region_private region eb -> import_shared region m = Some m -> (errno_bytes eb eo * F)%logic (m_phi jm) ->
  exists j ready v, let s := at_state run j in (n < j)%nat /\ cleanup_root call ep region (Returnstate (Vint v) k (m_dry ready)) s /\
    import_shared region (m_dry ready) = Some (m_dry ready) /\ (errno_bytes eb eo * F)%logic (m_phi ready) /\
    active_output s = None /\ output_handle s = None /\ allocations (libc s) = allocations (libc (at_state run n)) /\
    acquired_resources s = acquired_resources (at_state run n) /\ semaphore_set (host_of s) = semaphore_set (host_of (at_state run n)) /\
    (v = Int.zero \/ (v = Int.mone /\ ~ cleanup_available run /\ exists old,
      Mem.load Mint32 (m_dry ready) eb (Ptrofs.unsigned eo) = Some (Vint old))).
Proof.
  intros ep m st Link Exec Fair Root Handle Private Sync Own. set (p := process None ep (Running st)).
  assert (Untimed : ~ timed_control st) by (unfold st,timed_control,kernel_control,close_request,syscall; simpl; intuition discriminate).
  destruct (fair_cleanup_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root eq_refl Untimed Sync)
    as (t & reply & next & view & Le & Here & Frame & Action & Export & [[Ok [updated [Bad _]]]|(effects & Reply & Update)]).
  { intros s At (_ & _ & _ & _ & _ & H & _). exact (cleanup_close_enabled _ _ _ _ _ _ _ _ _ At Sync (eq_trans H Handle)). }
  { inversion Bad; subst.
    - match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free end.
    - match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ => inversion Report end.
    - match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end. }
  destruct (close_effect _ _ _ _ _ _ _ _ _ _ Reply) as (v & err & out & -> & -> & Errno & Result).
  pose proof (region_errno_sync p eb eo _ _ _ _ eq_refl Private Sync Errno) as Import.
  change (export_shared region out = Some view) in Export.
  rewrite (shared_snapshot_round_trip _ _ _ Import) in Export. injection Export as <-.
  destruct (region_errno_frame p eb eo jm _ _ F eq_refl Own Errno) as (ready & Dry & Keep). subst out.
  destruct Frame as (_ & _ & _ & Lib & Ledger & _ & _ & Sem & _).
  exists (S t),ready,v. rewrite Update. split; [lia|]. split.
  - exact (cleanup_update _ _ _ _ _ (Returnstate (Vint v) k (m_dry ready)) (libc (at_state run t)) Here
      (proj2 (proj2 (proj2 (proj2 (proj2 Here)))))).
  - refine (conj Import (conj Keep (conj eq_refl (conj eq_refl (conj (f_equal allocations Lib) (conj _ (conj Sem _))))))).
    + cbn [publish_output close_effects acquired_resources output_acquisitions]. rewrite app_nil_r. exact Ledger.
    + destruct Result as [Ok|(Fail & -> & e & ->)]; [left;exact Ok|]. right. split; [exact Fail|].
      split; [intro Good;exact (Good _ _ Action I)|]. exists (Int.repr e).
      change (Mem.store Mint32 m eb (Ptrofs.unsigned eo) (int_arg e) = Some (m_dry ready)) in Errno.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Errno). reflexivity.
Qed.
