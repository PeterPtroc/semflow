From Coq Require Import Lia List PArith Strings.String ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClockFrame ProductionExecution ProductionLibc
  ProductionRootKernel ProductionSoloIO ProductionSoloExternal ProductionReadRequests ProductionReadStat.
From SemFlow Require ConfigEndDiagnostics ConfigHeap ConfigLibc ConfigReadReportIO ConfigWords ProcessDiagnostics
  ProcessInputClose ProcessPrivateStore ProductionDiagnostics ProductionInput ProductionUnmap.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation request msg k m := (Callstate perror_external [msg] k m).

Local Ltac exclude_pending caller :=
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
    let C := fresh in pose proof (caller _ _ At Life) as C;
    first [discriminate C | match goal with Reply : context[with_mem st ?m] |- _ =>
      let Eq := fresh in assert (Eq : perror_call (with_mem st m) = perror_call st) by (destruct st; reflexivity);
      rewrite <- Eq in C; revert C; inversion Reply; subst; discriminate end]
  end.

(* The reader projection of an end report requires an unmapped host. *)
Lemma mapped_perror_libc points program pid reply s after view :
  mapping (host_of s) = Some view ->
  (forall p st, current_process s pid = Some p -> life p = Running st -> perror_call st = true) ->
  external_call (linux points) program pid reply s after -> reply = ExternalOK /\ scheduled_libc pid s after.
Proof.
  intros Map Caller.
  intros [Print | [Unmap | [Kill | [Signal | [Libc | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - inversion Print; subst. exclude_pending Caller.
  - destruct Unmap; match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
      pose proof (Caller _ _ At Life) as C; discriminate C end.
  - inversion Kill; subst. exclude_pending Caller.
  - inversion Signal; subst. exclude_pending Caller.
  - exact Libc.
  - inversion Output; subst. exclude_pending Caller.
  - inversion Input; subst; exclude_pending Caller.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    pose proof (ProductionInput.reader_host_projects _ _ Active) as Host.
    rewrite <- Host in Map. destruct Step.
    + match goal with D : ProcessInput.input_step _ _ _ _ |- _ => destruct D end;
        try match goal with D : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => destruct D end;
        cbn [ProductionInput.reader_host ProcessInput.input_diagnostics ProcessDiagnostics.diagnostic_processes] in Map;
        try discriminate Class; congruence.
    + cbn [ProductionInput.reader_host ProcessInput.input_diagnostics ProcessDiagnostics.diagnostic_processes] in Map. congruence.
    + match goal with D : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => destruct D end;
        cbn [ProductionInput.reader_host ProcessDiagnostics.diagnostic_processes] in Map;
        try discriminate Class; congruence.
  - contradiction.
Qed.

Lemma private_report_sync p eb eo m error out view : errno_cell p = Vptr eb eo ->
  eb <> shared_block view -> import_shared (Some view) m = Some m ->
  ConfigReadReportIO.report_errno p m error out -> import_shared (Some view) out = Some out.
Proof.
  intros Ptr Private Sync. destruct error as [err|].
  - unfold ConfigReadReportIO.report_errno, set_errno. rewrite Ptr. intro Store.
    exact (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Private Store).
  - intros ->. exact Sync.
Qed.

Lemma perror_reply_effect points program pid s eb eo msg k archived m view reply after :
  let p := process None (Vptr eb eo) (Running (request msg k archived)) in
  current_process s pid = Some p -> mapping (host_of s) = Some view -> visible_mapping s (Some pid) = Some view ->
  eb <> shared_block view -> import_shared (Some view) archived = Some m -> import_shared (Some view) m = Some m ->
  external_call (linux points) program pid reply s after ->
  exists out error log attempt emitted, reply = ExternalOK /\
    after = update_libc s pid p (Returnstate Vundef k out) (Some view)
      (libc_state (input_stream (libc s)) (Some (ProcessDiagnostics.after_end_report log attempt emitted))
        (allocations (libc s))) /\ ConfigReadReportIO.report_errno p m error out /\
    import_shared (Some view) out = Some out.
Proof.
  intros p At Map Visible Private Refresh Sync External.
  assert (Caller : forall q st, current_process s pid = Some q -> life q = Running st -> perror_call st = true).
  { intros q st Found Live. rewrite At in Found. injection Found as <-. injection Live as <-. reflexivity. }
  destruct (mapped_perror_libc _ _ _ _ _ _ _
    Map Caller External) as [-> Libc].
  inversion Libc as [before who q pending imported result region updated Found Life Imported Reply Exported]; subst.
  rewrite At in Found. injection Found as <-. injection Life as <-.
  rewrite Visible in Imported, Exported. change (import_shared (Some view) archived = Some imported) in Imported.
  rewrite Refresh in Imported. injection Imported as <-.
  change (libc_reply s pid p (perror_request msg k m) result updated) in Reply.
  inversion Reply; subst.
  - match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free end.
  - match goal with Report : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ =>
      destruct (ProductionReadRequests.end_report_returns_perror _ _ _ _ _ _ _ _ _ _ Report) as (out & error & -> & Errno & _)
    end.
    pose proof (private_report_sync p eb eo _ _ _ _ eq_refl Private Sync Errno) as Post.
    change (export_shared (Some view) out = Some region) in Exported.
    rewrite (shared_snapshot_round_trip _ _ _ Post) in Exported. injection Exported as <-.
    exists out,error,log,attempt,emitted. exact (conj eq_refl (conj eq_refl (conj Errno Post))).
  - match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end.
Qed.

Lemma perror_ready_enabled points program call s eb eo msg k archived m view label old :
  let pid := root_pid call in
  current_process s pid = Some (process None (Vptr eb eo) (Running (request msg k archived))) ->
  PTree.get pid (pending_sleeps (runtime s)) = None -> visible_mapping s (Some pid) = Some view ->
  eb <> shared_block view -> import_shared (Some view) archived = Some m ->
  import_shared (Some view) m = Some m -> report_ready call s ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) -> Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (Vint old) ->
  Mem.valid_access m Mint32 eb (Ptrofs.unsigned eo) Writable ->
  pid_enabled program (linux points) pid s.
Proof.
  intros pid Found Idle Visible Private Refresh Sync (log & Log & Owner & Stream) Label Loaded Writable.
  set (st := request msg k archived). set (p := process None (Vptr eb eo) (Running st)).
  destruct (ProductionReadStat.produce_perror_reply p (ProcessDiagnostics.stderr_pointer log)
    (ProcessDiagnostics.stderr_error_text log) label msg k m old Stream Label Loaded
    (ex_intro _ eb (ex_intro _ eo (conj eq_refl Writable)))) as (attempt & emitted & out & Report).
  assert (Post : import_shared (Some view) out = Some out).
  { destruct (ProductionReadRequests.end_report_returns_perror p _ _ _ msg k m _ _ _ Report)
      as (m' & error & Eq & Errno & _). injection Eq as <-.
    exact (private_report_sync p eb eo _ _ _ _ eq_refl Private Sync Errno). }
  set (updated := libc_state (input_stream (libc s)) (Some (ProcessDiagnostics.after_end_report log attempt emitted))
    (allocations (libc s))).
  exists (ExternalEvent pid ExternalOK), (update_libc s pid p (Returnstate Vundef k out) (Some view) updated).
  split; [reflexivity|]. eapply ProductionExternal; [exact Found|reflexivity| |reflexivity|].
  - exact Idle.
  - do 4 right. left. split; [reflexivity|]. eapply ScheduledLibc with (before := st) (imported := m).
    + exact Found.
    + reflexivity.
    + rewrite Visible. exact Refresh.
    + eapply (ReportError s pid p (request msg k m) (Returnstate Vundef k out) log label attempt emitted); [exact Log|exact Owner|exact Report].
    + rewrite Visible. exact (shared_snapshot_round_trip _ _ _ Post).
Qed.

Lemma mapped_perror_selected points program call w s eb eo msg k m view event after :
  let pid := root_pid call in let p := process None (Vptr eb eo) (Running (request msg k m)) in
  attached_root call w s -> root_alone call (Vptr eb eo) (request msg k m) w -> mapping w = Some view ->
  eb <> shared_block view -> import_shared (Some view) m = Some m -> event_process event = Some pid ->
  production_step program (linux points) s event after ->
  exists out error log attempt emitted, event = ExternalEvent pid ExternalOK /\
    after = update_libc s pid p (Returnstate Vundef k out) (Some view)
      (libc_state (input_stream (libc s)) (Some (ProcessDiagnostics.after_end_report log attempt emitted))
        (allocations (libc s))) /\ ConfigReadReportIO.report_errno p m error out /\
    import_shared (Some view) out = Some out.
Proof.
  intros pid p Phase Alone Map Private Sync Selected Step.
  assert (Untimed : ~ timed_control (request msg k m)).
  { unfold timed_control, kernel_control, perror_external. simpl. intuition discriminate. }
  destruct (solo_external_selected _ _ _ _ _ _ _ _ _ Phase Alone Untimed Selected Step) as (reply & -> & External).
  assert (At : current_process s pid = Some p).
  { unfold current_process. unfold root_alone in Alone. rewrite (attached_host _ _ _ Phase),Alone. apply PTree.gss. }
  assert (Visible : visible_mapping s (Some pid) = Some view).
  { unfold visible_mapping, uses_shared_view. rewrite (attached_view _ _ _ Phase), (attached_host _ _ _ Phase). exact Map. }
  destruct (perror_reply_effect _ _ _ _ _ _ _ _ _ _ _ _ _ At
    (eq_trans (f_equal mapping (attached_host _ _ _ Phase)) Map) Visible Private Sync Sync External)
    as (out & error & log & attempt & emitted & -> & Post).
  exists out,error,log,attempt,emitted. exact (conj eq_refl Post).
Qed.

Lemma mapped_perror_enabled points program call w s eb eo msg k m view label old :
  attached_root call w s -> root_alone call (Vptr eb eo) (request msg k m) w -> mapping w = Some view ->
  eb <> shared_block view -> import_shared (Some view) m = Some m -> report_ready call s ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) -> Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (Vint old) ->
  Mem.valid_access m Mint32 eb (Ptrofs.unsigned eo) Writable ->
  forall now, pid_enabled program (linux points) (root_pid call) (at_clock s now).
Proof.
  intros Phase Alone Map Private Sync (log & Log & Owner & Stream) Label Loaded Writable now.
  set (pid := root_pid call). set (st := request msg k m). set (p := process None (Vptr eb eo) (Running st)).
  assert (Found : current_process (at_clock s now) pid = Some p).
  { change (PTree.get pid (processes (host_of s)) = Some p). unfold root_alone in Alone.
    rewrite (attached_host _ _ _ Phase),Alone. apply PTree.gss. }
  assert (Visible : visible_mapping (at_clock s now) (Some pid) = Some view).
  { change (visible_mapping s (Some pid) = Some view). unfold visible_mapping,uses_shared_view.
    rewrite (attached_view _ _ _ Phase),(attached_host _ _ _ Phase). exact Map. }
  refine (perror_ready_enabled points program call _ _ _ _ _ _ _ _ label old Found _ Visible Private Sync Sync _ Label Loaded Writable).
  2: { exists log. exact (conj Log (conj Owner Stream)). }
  change (PTree.get pid (pending_sleeps (runtime s)) = None). rewrite (attached_idle _ _ _ Phase). apply PTree.gempty.
Qed.
