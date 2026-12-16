From Coq Require Import Lia List ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import AST Ctypes Clight Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessDiagnostics ProcessSleep ProductionExecution ProductionDiagnostics
  ProductionSingleRoot ProductionMainOutput ProductionLiteralReply ProductionOutputMemory.
From SemFlow Require ConfigLibc ConfigReadReportIO ProductionLibc ProductionReadStat ProductionDiagnosticFrame
  ProductionFileOpen ConfigWords ProgramLink.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation linux := linux_integration.

Definition report_frame before after := disk_input after = disk_input before /\ disk_output after = disk_output before /\
  input_stream (libc after) = input_stream (libc before) /\ allocations (libc after) = allocations (libc before) /\
  acquired_resources after = acquired_resources before /\ output_handle after = output_handle before /\
  sigchld_configured after = sigchld_configured before.
Lemma ordinary_report_frame before after : single_root_resources before after -> report_frame before after.
Proof. intros (In & Out & L & A & H & Sg & _). unfold report_frame. now rewrite L. Qed.
Lemma join_report_frame a b c : report_frame a b -> report_frame b c -> report_frame a c.
Proof. unfold report_frame. intros (? & ? & ? & ? & ? & ? & ?) (? & ? & ? & ? & ? & ? & ?). repeat split; congruence. Qed.

Local Lemma literal_unsupported (ge : genv) stream fmt k m : kernel_unsupported ge (literal_request stream fmt k m).
Proof.
  unfold kernel_unsupported, literal_request, fprintf_fn. split.
  - intros pid p w action next w' Step. inversion Step; subst; contradiction.
  - intros now req Sleep. inversion Sleep.
Qed.
Local Definition logging call stream s := input_stream (libc s) = None /\ exists log,
  diagnostics (libc s) = Some log /\ stderr_owner log = root_pid call /\ stderr_pointer log = Vptr stream Ptrofs.zero.
Local Lemma print_enabled points program call ep s stream fmt k m msg :
  output_root call ep (literal_request stream fmt k m) s -> logging call stream s ->
  Mem.valid_pointer m stream 0 = true -> ConfigLibc.dry_cstring m fmt (literal_bytes msg) ->
  pid_enabled program (linux points) (root_pid call) s.
Proof.
  intros Root (_ & log & Log & Owner & Ptr) Valid Label.
  set (pid := root_pid call). set (req := literal_request stream fmt k m). set (p := process None ep (Running req)).
  set (ret := Int.repr (Zlength (literal_bytes msg))).
  set (code := match msg with UnknownChild => ExternalFailed | _ => ExternalOK end).
  set (updated := libc_state (input_stream (libc s)) (Some (append_stderr log (literal_bytes msg))) (allocations (libc s))).
  assert (Invisible : visible_mapping s (Some pid) = None).
  { unfold visible_mapping. rewrite (root_no_mapping _ _ _ _ Root). now destruct (uses_shared_view s (Some pid)). }
  exists (ExternalEvent pid code),(ProductionLibc.update_libc s pid p (Returnstate (Vint ret) k m) None updated).
  split; [reflexivity|]. apply scheduled_diagnostic_projects.
  - unfold pid. rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty.
  - eapply ScheduleDiagnostic with (before := req) (imported := m).
    + exact (ProductionReadStat.single_root_current_present _ _ _ _ Root).
    + reflexivity.
    + now rewrite Invisible.
    + eapply PrintDiagnostic with (bytes := literal_bytes msg) (error := None).
      * exact Log.
      * left. exact Owner.
      * exact Ptr.
      * now rewrite Ptrofs.unsigned_zero.
      * exact (LiteralMessage _ _ _ Label).
      * apply ConfigReadReportIO.ReportWritten. destruct msg; vm_compute; congruence.
      * reflexivity.
    + now rewrite Invisible.
Qed.

Lemma report_update call ep st s next log : output_root call ep st s ->
  let after := ProductionLibc.update_libc s (root_pid call) (process None ep (Running st)) next None
    (libc_state (input_stream (libc s)) (Some log) (allocations (libc s))) in
  output_root call ep next after /\ report_frame s after.
Proof.
  intros Root. cbn zeta. split; [|repeat split]. unfold ProductionLibc.update_libc, merge_runtime.
  rewrite (root_not_detached _ _ _ _ Root).
  constructor; cbn [host_of runtime timed_process_host update_life replace_processes processes parent_pid errno_cell].
  - exact (root_invocation _ _ _ _ Root).
  - change (PTree.set (root_pid call) (process None ep (Running next)) (processes (host_of s)) =
      PTree.set (root_pid call) (process None ep (Running next)) (PTree.empty _)).
    now rewrite (root_processes _ _ _ _ Root), PTree.set2.
  - reflexivity.
  - exact (root_no_timer _ _ _ _ Root).
  - exact (root_no_output _ _ _ _ Root).
  - reflexivity.
  - exact (root_input_ledger _ _ _ _ Root).
Qed.

Definition reported_with writer program call run ep n k m := exists finish ret after,
  (n < finish)%nat /\ single_root_with_writer output_phase_ledger writer call ep (Returnstate ret k after) (at_state run finish) /\
  report_frame (at_state run n) (at_state run finish) /\ errno_effect ep m after /\ output_diagnostics program run ep after.

Definition reported := reported_with None.

Theorem fair_literal_print points program call run ep stream fmt k m msg n :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_root call ep (literal_request stream fmt k m) (at_state run n) ->
  input_stream (libc (at_state run n)) = None -> output_diagnostics program run ep m ->
  (exists log, diagnostics (libc (at_state run n)) = Some log /\ stderr_owner log = root_pid call /\
    stderr_pointer log = Vptr stream Ptrofs.zero) ->
  Mem.valid_pointer m stream 0 = true -> ConfigLibc.dry_cstring m fmt (literal_bytes msg) ->
  reported program call run ep n k m.
Proof.
  intros Link Exec Fair Root Closed Diag Log Valid Label.
  assert (Preserve : forall s s', logging call stream s -> single_root_resources s s' -> logging call stream s').
  { unfold logging. intros s s' Ready (_ & _ & L & _). now rewrite L. }
  destruct (fair_single_root_external_reply _ _ _ _ _ _ _ _ _ _ _ _ _ (logging call stream) Link Exec Fair
    (literal_unsupported _ _ _ _ _) Preserve (fun s At Ready => print_enabled _ _ _ _ _ _ _ _ _ _ At Ready Valid Label)
    Root (conj Closed Log)) as (j & reply & Later & At & [Shut _] & Frame & Action & External).
  pose proof (ProductionReadStat.single_root_current_present _ _ _ _ At) as Found.
  pose proof (root_no_mapping _ _ _ _ At) as Map.
  pose proof (linux_literal_reply _ _ _ _ _ _ _ stream fmt k m _ Found eq_refl Map Shut Label External) as Print.
  destruct (literal_return _ _ _ _ _ stream fmt k m Found eq_refl Map Print) as (ret & after & error & log & Next & Store).
  exists (S j),(Vint ret),after. split; [lia|]. rewrite Next.
  destruct (report_update _ _ _ _ (Returnstate (Vint ret) k after) log At) as [Done Fr].
  refine (conj Done (conj (join_report_frame _ _ _ (ordinary_report_frame _ _ Frame) Fr)
    (conj (ProductionMainOutput.errno_preserves_access _ _ _ _ Store) _))).
  exact (diagnostic_frame _ _ _ _ _ _ Diag (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ (fun _ => False) Store) ltac:(tauto)).
Qed.

Theorem fair_output_perror {writer} points program call run ep label msg k m n :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  single_root_with_writer output_phase_ledger writer call ep (Callstate ProductionReadStat.perror_external [msg] k m) (at_state run n) ->
  output_diagnostics program run ep m -> ConfigLibc.dry_cstring m msg (ConfigWords.bytes label) ->
  reported_with writer program call run ep n k m.
Proof.
  intros Link Exec Fair Root Diag Label. destruct (proj1 (proj2 Diag)) as [(old & Load) Write].
  pose proof (ProductionDiagnosticFrame.reachable_report_ready _ _ _ _ (execution_reaches_states _ _ _ _ Exec n)) as Ready.
  destruct (ProductionReadStat.fair_single_root_perror_returns _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root Ready Label Load Write)
    as (j & after & error & log & attempt & emitted & Later & Action & Done & Next & Frame & Log & Store).
  exists (S j),Vundef,after. split; [lia|]. refine (conj Done (conj _ (conj (ProductionMainOutput.errno_preserves_access _ _ _ _ Store) _))).
  - rewrite Next. eapply join_report_frame; [exact (ordinary_report_frame _ _ Frame)|repeat split].
  - exact (diagnostic_frame _ _ _ _ _ _ Diag (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ (fun _ => False) Store) ltac:(tauto)).
Qed.
