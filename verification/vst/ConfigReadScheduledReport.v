From Coq Require Import List.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigOwned ConfigReadEOF ConfigReadCleanup
  ConfigReadReport ConfigReadReportIO ConfigReadExit ConfigReadReportFrame ProcessCore ProcessDiagnostics StdioToken.
From SemFlow Require ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition stderr_at slot stream := stdio_at slot (stderr_pointer stream) stream.

Section ScheduledReport.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (base : list IdAllocation) (initial : InputStream).
Context (stream : DiagnosticStream) (slot : nat) (caller : mpred).

Local Definition ready ep rho current :=
  finished_with_report stream_at diagnostics_at f line cap ctx cfg ptr gv (stderr_pointer stream)
    base initial ep rho (stderr_at slot current * caller)%logic.

Local Lemma report_updates_stderr jm ep rho number emitted :
  ready ep rho stream (m_phi jm) ->
  exists jm', m_dry jm' = m_dry jm /\
    ready ep rho (after_line_report stream number emitted) (m_phi jm').
Proof.
  intro Owned. unfold ready, finished_with_report in *.
  set (Parser := (reader_loop_finished stream_at diagnostics_at f line cap ctx cfg ptr gv ep
    (stderr_pointer stream) base initial rho * (line_report_literal gv * caller))%logic).
  assert (Frame : (stderr_at slot stream * Parser)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold Parser. cancel. }
  destruct (stdio_update_preserves_frame _ slot (stderr_pointer stream) stream (after_line_report stream number emitted)
    Parser Frame) as (jm' & (Dry & _ & _) & After).
  exists jm'. split; [exact Dry |]. eapply WritevMemory.use_derives; [|exact After]. unfold Parser, stderr_at.
  change (stderr_pointer (after_line_report stream number emitted)) with (stderr_pointer stream). cancel.
Qed.

(* The incoming parser and caller frame are the postcondition of the Floyd
   prefix. Each libc reply to the scheduled diagnostic leads to the real
   cleanup statement and a token for the stream's new log and bytes. *)
Theorem config_read_scheduled_report (ge : Clight.genv) pr w k ve te jm sb so fb fn stream_cell :
  let pid := stderr_owner stream in
  let source := Clight.State f_config_read report_statement (Clight.Kseq reader_cleanup k) ve te (m_dry jm) in
  mapping w = None -> PTree.get pid (processes w) = Some pr -> life pr = Running source ->
  stderr_pointer stream = Vptr sb so ->
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some stream_cell ->
  PTree.get _fprintf ve = None -> Genv.find_symbol ge _fprintf = Some fn ->
  Genv.find_funct_ptr ge fn = Some report_external ->
  PTree.get ___stringlit_23 ve = None -> Genv.find_symbol ge ___stringlit_23 = Some fb ->
  ready (errno_cell pr) (construct_rho (filter_genv ge) ve te) stream (m_phi jm) ->
  diagnostic_c_steps ge pid (diagnostic_host w stream)
    (diagnostic_host (update_life w pid pr (Running (Clight.State f_config_read reader_cleanup k ve te (m_dry jm)))) stream) \/
  exists b ofs number message,
    let pending := pending_line_report k ve te (m_dry jm) (stderr_pointer stream) (Vptr fb Ptrofs.zero) number (Vptr b ofs) in
    let waiting := diagnostic_host (update_life w pid pr (Running pending)) stream in
    diagnostic_c_steps ge pid (diagnostic_host w stream) waiting /\
    forall returned emitted,
    libc_line_report pr (stderr_pointer stream) (stderr_bytes stream) pending returned (stderr_bytes stream ++ emitted) ->
    exists ret error jm',
      let updated := after_line_report stream number emitted in
      let resumed := diagnostic_host (update_life w pid pr (Running returned)) updated in
      let cleanup := Clight.State f_config_read reader_cleanup k ve (PTree.set _t'17 (stderr_pointer stream) te) (m_dry jm') in
      diagnostic_step ge waiting (DiagnosticLine pid (line_attempt number emitted)) resumed /\
      diagnostic_c_steps ge pid resumed (diagnostic_host (update_life w pid pr (Running cleanup)) updated) /\
      report_effect (report_bytes number message) ret error emitted /\
      ready (errno_cell pr) (construct_rho (filter_genv ge) ve (PTree.set _t'17 (stderr_pointer stream) te)) updated (m_phi jm').
Proof.
  cbn zeta. intros Map Current Live Stream StderrLocal StderrGlobal PrintLocal PrintGlobal Ext FmtLocal FmtGlobal Owned.
  destruct (config_read_report_to_cleanup stream_at diagnostics_at f line cap ctx cfg ptr gv (stderr_pointer stream)
    base initial ge (stderr_owner stream) pr w k ve te jm (stderr_bytes stream) _ sb so fb fn stream_cell
    Stream StderrLocal StderrGlobal PrintLocal PrintGlobal Ext FmtLocal FmtGlobal Owned)
    as [Skip | (b & ofs & number & message & Reaches & Responds)].
  - left. eapply report_c_steps_schedule; [exact Skip | reflexivity | exact Map | exact Current | exact Live].
  - right. exists b, ofs, number, message. cbn zeta. split.
    + eapply report_c_steps_schedule; [exact Reaches | reflexivity | exact Map | exact Current | exact Live].
    + intros returned emitted Call.
      destruct (Responds _ _ Call) as (ret & error & observed & jm1 & Resumes & Bytes & Effect & Ready).
      apply app_inv_head in Bytes. subst observed.
      destruct (report_updates_stderr jm1 (errno_cell pr)
        (construct_rho (filter_genv ge) ve (PTree.set _t'17 (stderr_pointer stream) te)) number emitted Ready)
        as (jm' & Dry & Post).
      exists ret, error, jm'. cbn zeta. rewrite Dry. split.
      * set (pending := pending_line_report k ve te (m_dry jm) (stderr_pointer stream)
          (Vptr fb Ptrofs.zero) number (Vptr b ofs)).
        rewrite <- (replace_current_life w (stderr_owner stream) pr (Running pending) (Running returned)).
        apply (@ScheduledLineReport ge _ stream
          (process (parent_pid pr) (errno_cell pr) (Running pending))
          (Vptr fb Ptrofs.zero) number (Vptr b ofs)
          (Clight.Kcall None f_config_read ve (PTree.set _t'17 (stderr_pointer stream) te) (Clight.Kseq reader_cleanup k))
          (m_dry jm) returned emitted);
          cbn; try exact Map; try apply PTree.gss; try reflexivity.
        inversion Call; subst. econstructor; eassumption.
      * split; [|auto]. rewrite <- (replace_current_life w (stderr_owner stream) pr (Running returned)
          (Running (Clight.State f_config_read reader_cleanup k ve
            (PTree.set _t'17 (stderr_pointer stream) te) (m_dry jm1)))).
        eapply report_c_steps_schedule; [exact Resumes | reflexivity | exact Map | apply PTree.gss | reflexivity].
Qed.
End ScheduledReport.
