From Coq Require Import Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadEOF ConfigOwned
  ConfigReadEnter ConfigReadOuter ConfigReadIteration ConfigReadExit ConfigReadReportFrame ConfigReadWordStep
  ConfigReadFields ConfigReadCleanup.
From SemFlow Require ConfigWords Input.

#[local] Existing Instance ConfigWords.CompSpecs.

Section Boundaries.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation).
Context (initial : InputStream) (past : list DiagnosticAttempt).

Local Definition reader_frame (R : mpred) : assert := SEPx [line_report_literal gv; R].
Local Definition finished := reader_loop_finished stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial.
Local Definition returned := reader_returned stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial.

(* The format string and caller resources survive the prefix proved with
   Floyd. The resulting assertion is the input of the report-step lemma. *)
Theorem config_read_prefix_establishes_report {Espec : OracleKind} err R :
  isptr f -> isptr stderr ->
  semax (reader_step_context stream_at diagnostics_at)
    (reader_entry stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial past err * reader_frame R)%logic
    reader_before_report (normal_ret_assert (finished * reader_frame R)%logic).
Proof.
  intros File Stderr.
  pose proof (@config_read_reaches_postloop stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr
    base initial past err Espec File Stderr) as Prefix.
  assert (Closed : closed_wrt_modvars reader_before_report (reader_frame R)) by (unfold reader_frame; auto with closed).
  pose proof (semax_frame _ _ _ _ _ Closed Prefix) as Framed.
  eapply semax_pre_post; [| | | | |exact Framed].
  - apply andp_left2, derives_refl.
  - cbn [frame_ret_assert RA_normal normal_ret_assert]. apply andp_left2, sepcon_derives; [|apply derives_refl].
    unfold finished. exact (reader_loop_exit_can_cleanup stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial past).
  - cbn [frame_ret_assert RA_break normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, derives_refl.
  - cbn [frame_ret_assert RA_continue normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, derives_refl.
  - intro v. cbn [frame_ret_assert RA_return normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, derives_refl.
Qed.

Definition grammar_receipt (result : option val) : Prop :=
  result = Some (Vint Int.zero) -> exists conf records, Input.valid_input (unread initial) conf records.

Local Lemma return_receipt v : returned v |-- !! grammar_receipt v.
Proof.
  unfold returned, reader_returned. Intros state phase saved slots buffer reason start e log context.
  assert (Evidence : reader_exit_evidence gv initial state phase saved reason) by assumption.
  assert (Reply : v = Some (Vint (stopped_result reason))) by assumption.
  apply prop_right.
  unfold grammar_receipt. intro Success. rewrite Reply in Success. injection Success as Success.
  destruct (complete_reader_exit_is_valid _ _ _ _ _ _ Evidence Success) as (conf & records & _ & _ & _ & _ & Valid & _).
  exists conf, records. exact Valid.
Qed.

Theorem config_read_cleanup_preserves_receipt {Espec : OracleKind} R :
  semax fields_context (finished * reader_frame R)%logic reader_cleanup
    {| RA_normal := VST.msl.seplog.FF; RA_break := VST.msl.seplog.FF;
       RA_continue := VST.msl.seplog.FF;
       RA_return := fun v => (!! grammar_receipt v && (returned v * reader_frame R))%logic |}.
Proof.
  pose proof (@config_read_cleans_finished_loop stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial Espec) as Cleanup.
  assert (Closed : closed_wrt_modvars reader_cleanup (reader_frame R)) by (unfold reader_frame; auto with closed).
  pose proof (semax_frame _ _ _ _ _ Closed Cleanup) as Framed.
  eapply semax_pre_post; [| | | | |exact Framed].
  - apply andp_left2, derives_refl.
  - cbn [frame_ret_assert RA_normal]. rewrite FF_sepcon. apply andp_left2, derives_refl.
  - cbn [frame_ret_assert RA_break]. rewrite FF_sepcon. apply andp_left2, derives_refl.
  - cbn [frame_ret_assert RA_continue]. rewrite FF_sepcon. apply andp_left2, derives_refl.
  - intro v. cbn [frame_ret_assert RA_return]. apply andp_left2. fold (returned v).
    rewrite <- corable_andp_sepcon1 by apply corable_prop.
    apply sepcon_derives; [|apply derives_refl].
    apply andp_right; [apply return_receipt | apply derives_refl].
Qed.
End Boundaries.
