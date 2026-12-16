From Coq Require Import List ZArith Relations.Relation_Operators.
From compcert Require Import Clight Maps Integers Values.
From SemFlow Require Import ProcessCore ConfigReadEOF ConfigReadReport ConfigReadReportIO ConfigEndDiagnostics.

Import ListNotations.

Record LineAttempt := line_attempt {
  reported_line : int64;
  emitted_bytes : list byte
}.

Record DiagnosticStream := diagnostic_stream {
  stderr_owner : positive;
  stderr_pointer : val;
  stderr_bytes : list byte;
  stderr_lines : list LineAttempt;
  stderr_end_attempts : list DiagnosticAttempt;
  stderr_error_text : int -> list byte
}.

Definition after_line_report stream number emitted :=
  diagnostic_stream (stderr_owner stream) (stderr_pointer stream)
    (stderr_bytes stream ++ emitted) (stderr_lines stream ++ [line_attempt number emitted])
    (stderr_end_attempts stream) (stderr_error_text stream).

Definition after_end_report stream attempt emitted :=
  diagnostic_stream (stderr_owner stream) (stderr_pointer stream)
    (stderr_bytes stream ++ emitted) (stderr_lines stream)
    (stderr_end_attempts stream ++ [attempt]) (stderr_error_text stream).

Record DiagnosticHost := diagnostic_host {
  diagnostic_processes : Host;
  diagnostic_stderr : DiagnosticStream
}.

Inductive DiagnosticEvent := DiagnosticCore (pid : positive) (event : KernelEvent)
                           | DiagnosticLine (pid : positive) (attempt : LineAttempt)
                           | DiagnosticEnd (pid : positive) (attempt : DiagnosticAttempt) (emitted : list byte).

(* This extends the process scheduler for the parent's input phase, before
   the shared mapping is created. The binding selects the active stderr
   handle. The libc reply includes partial and failed writes. *)
Inductive diagnostic_step (ge : Clight.genv) : DiagnosticHost -> DiagnosticEvent -> DiagnosticHost -> Prop :=
| ScheduledDiagnosticCore w w' stream pid event :
    schedule clight_internal_step ge w pid event w' ->
    diagnostic_step ge (diagnostic_host w stream) (DiagnosticCore pid event) (diagnostic_host w' stream)
| ScheduledLineReport w stream pr fmt number pointer k m returned emitted :
    mapping w = None ->
    Maps.PTree.get (stderr_owner stream) (processes w) = Some pr ->
    let pending := Clight.Callstate report_external [stderr_pointer stream; fmt; Vlong number; pointer] k m in
    life pr = Running pending ->
    libc_line_report pr (stderr_pointer stream) (stderr_bytes stream) pending returned (stderr_bytes stream ++ emitted) ->
    diagnostic_step ge (diagnostic_host w stream) (DiagnosticLine (stderr_owner stream) (line_attempt number emitted))
      (diagnostic_host (update_life w (stderr_owner stream) pr (Running returned))
        (after_line_report stream number emitted))
| ScheduledEndReport w stream pr kind msg k m returned attempt emitted :
    mapping w = None ->
    Maps.PTree.get (stderr_owner stream) (processes w) = Some pr ->
    let pending := end_report_request kind (stderr_pointer stream) msg k m in
    life pr = Running pending ->
    libc_end_report pr (stderr_pointer stream) (stderr_error_text stream) kind pending attempt emitted returned ->
    diagnostic_step ge (diagnostic_host w stream) (DiagnosticEnd (stderr_owner stream) attempt emitted)
      (diagnostic_host (update_life w (stderr_owner stream) pr (Running returned))
        (after_end_report stream attempt emitted)).

Definition diagnostic_c_steps ge pid :=
  clos_refl_trans_1n _ (fun before after => diagnostic_step ge before (DiagnosticCore pid CStep) after).

Local Lemma rebase_c_step ge pid pr pr' w w' s t :
  errno_cell pr = errno_cell pr' ->
  reduce clight_internal_step ge pid pr w s CStep (Running t) w ->
  reduce clight_internal_step ge pid pr' w' s CStep (Running t) w'.
Proof.
  intros Errno Step. inversion Step; subst.
  - now apply ReduceC.
  - eapply ReduceVararg; eassumption.
  - apply ReducePID.
  - rewrite Errno. apply ReduceErrno.
  - now apply ReduceAcquireLoad.
  - now apply ReduceReleaseStore.
Qed.

Local Lemma update_current w pid pr :
  Maps.PTree.get pid (processes w) = Some pr -> update_life w pid pr (life pr) = w.
Proof.
  intros At. destruct w, pr. cbn in *. unfold update_life, replace_processes. cbn.
  now rewrite Maps.PTree.gsident.
Qed.

Lemma replace_current_life w pid pr first second :
  update_life (update_life w pid pr first) pid (process (parent_pid pr) (errno_cell pr) first) second =
  update_life w pid pr second.
Proof.
  unfold update_life, replace_processes. cbn. now rewrite Maps.PTree.set2.
Qed.

Theorem report_c_steps_schedule ge pid reference_pr reference s t stream :
  report_c_steps ge pid reference_pr reference s t ->
  forall w pr,
    errno_cell reference_pr = errno_cell pr ->
    mapping w = None -> Maps.PTree.get pid (processes w) = Some pr -> life pr = Running s ->
    diagnostic_c_steps ge pid (diagnostic_host w stream)
      (diagnostic_host (update_life w pid pr (Running t)) stream).
Proof.
  intro Steps. induction Steps as [s |s mid t Step Steps IH]; intros w pr Errno Map At Live.
  - rewrite <- Live, update_current by exact At. constructor.
  - eapply rt1n_trans with (y := diagnostic_host (update_life w pid pr (Running mid)) stream).
    + apply ScheduledDiagnosticCore.
      assert (Imported : import_shared (mapping w) (state_mem s) = Some (state_mem s)).
      { unfold import_shared. now rewrite Map. }
      assert (Reduces : reduce clight_internal_step ge pid pr w
          (with_mem s (state_mem s)) CStep (Running mid) w).
      { replace (with_mem s (state_mem s)) with s by now destruct s.
        eapply rebase_c_step; [exact Errno | exact Step]. }
      assert (Exported : reconcile (Running mid) w = Some (mapping w)).
      { unfold reconcile, export_shared. now rewrite Map. }
      pose proof (@Scheduled clight_internal_step ge w w pid pr s (state_mem s) CStep (Running mid) (mapping w)
        At Live Imported Reduces Exported) as ScheduledStep.
      now destruct w.
    + rewrite <- (replace_current_life w pid pr (Running mid) (Running t)).
      apply IH; cbn; [exact Errno | exact Map | apply Maps.PTree.gss | reflexivity].
Qed.

Theorem scheduled_line_report_refines_output ge pre pid attempt post :
  diagnostic_step ge pre (DiagnosticLine pid attempt) post ->
  stderr_lines (diagnostic_stderr post) = stderr_lines (diagnostic_stderr pre) ++ [attempt] /\
  stderr_bytes (diagnostic_stderr post) = stderr_bytes (diagnostic_stderr pre) ++ emitted_bytes attempt /\
  forall peer, peer <> pid ->
    Maps.PTree.get peer (processes (diagnostic_processes post)) =
    Maps.PTree.get peer (processes (diagnostic_processes pre)).
Proof.
  inversion 1; subst. cbn. split; [reflexivity |]. split; [reflexivity |].
  intros peer Other. now rewrite Maps.PTree.gso.
Qed.

Theorem scheduled_end_report_refines_output ge pre pid attempt emitted post :
  diagnostic_step ge pre (DiagnosticEnd pid attempt emitted) post ->
  stderr_end_attempts (diagnostic_stderr post) = stderr_end_attempts (diagnostic_stderr pre) ++ [attempt] /\
  stderr_bytes (diagnostic_stderr post) = stderr_bytes (diagnostic_stderr pre) ++ emitted /\
  stderr_lines (diagnostic_stderr post) = stderr_lines (diagnostic_stderr pre) /\
  forall peer, peer <> pid ->
    Maps.PTree.get peer (processes (diagnostic_processes post)) =
    Maps.PTree.get peer (processes (diagnostic_processes pre)).
Proof.
  inversion 1; subst. cbn. repeat split; try reflexivity.
  intros peer Other. now rewrite Maps.PTree.gso.
Qed.
