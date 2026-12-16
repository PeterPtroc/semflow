From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigGetline ConfigLineInput ConfigReadStart
  ConfigReadIO ConfigReadIteration ConfigReadPrefix ConfigReadState ConfigReadWordStep ConfigReadAssembly
  ConfigReadCommit ConfigReadFields ConfigReadEOF ConfigReadInvariant ConfigReadLoop ConfigReadOuter
  ConfigReadCleanup ConfigReadAdvance ConfigReadWord ConfigScan ConfigReadLineScan ConfigTokenizer
  ConfigReadReject ConfigReadTokenLoop ConfigReadClose.
From SemFlow Require ConfigWords ConfigNumber ConfigLex Input.

#[local] Existing Instance ConfigWords.CompSpecs.

Inductive ReaderStop := StopRead (why : ReadEnd) | StopNul | StopToken (rejection : TokenRejection).

Definition stopped_result reason := match reason with StopRead CompleteInput => Int.zero | _ => Int.mone end.
Definition stopped_config cfg gv phase reason := match reason with
  | StopToken reject => rejection_phase_cells cfg gv phase reject
  | _ => phase_cells cfg gv phase
  end.
Definition stopped_error (gv : globals) phase reason := match reason with
  | StopRead PartialRecord => Some (gv ___stringlit_16, ConfigWords.bytes partial_record)
  | StopRead _ => None
  | StopNul => Some (gv ___stringlit_19, ConfigWords.bytes "embedded NUL"%string)
  | StopToken reject => token_report gv phase reject
  end.

(* Keep the history and the parser phase with the return code. In
   particular, failure to allocate a field is not a grammar decision. *)
Inductive reader_exit_evidence gv initial : InputStream -> ReaderPrefix -> list SavedField -> ReaderStop -> Prop :=
| StoppedAtRead before lines accepted state status phase saved expected :
    reader_history initial before lines -> getline_effect before None state status ->
    prefix_matches accepted phase -> pending_fields phase saved expected ->
    accepted ++ pending_words saved = read_tokens lines ->
    reader_exit_evidence gv initial state phase saved (StopRead (finish_read state (configured phase) (Zlength saved)))
| StoppedAtNul before lines accepted state status bytes phase saved expected :
    reader_history initial before lines -> getline_effect before (Some bytes) state status ->
    prefix_matches accepted phase -> pending_fields phase saved expected ->
    accepted ++ pending_words saved = read_tokens lines -> In ConfigLex.nul bytes ->
    reader_exit_evidence gv initial state phase saved StopNul
| StoppedAtToken before lines accepted state status bytes phase saved reject :
    reader_history initial before lines -> getline_effect before (Some bytes) state status ->
    ~ In ConfigLex.nul bytes -> prefix_matches accepted phase ->
    rejection_evidence gv (read_tokens lines ++ Input.lex [] bytes) accepted phase saved reject ->
    reader_exit_evidence gv initial state phase saved (StopToken reject).

Theorem complete_reader_exit_is_valid gv initial state phase saved reason :
  reader_exit_evidence gv initial state phase saved reason -> stopped_result reason = Int.zero ->
  exists conf records actors entries,
    phase = AfterHeader conf records actors entries /\ saved = [] /\
    Input.valid_input (unread initial) conf records /\ prefix_matches (Input.lex [] (unread initial)) phase.
Proof.
  intros Exit Success. destruct Exit as [before lines accepted final status p fields expected History Read Prefix Pending Tokens |
    |]; try discriminate.
  assert (Complete : end_result (finish_read final (configured p) (Zlength fields)) = Vint Int.zero).
  { destruct (finish_read final (configured p) (Zlength fields)); try discriminate; reflexivity. }
  pose proof (proj1 (successful_read_end before final status (configured p) (Zlength fields) Read) Complete)
    as (Empty & Clean & Header & Count).
  assert (EOF : at_eof final = true /\ has_error final = false).
  { apply (proj2 (getline_only_clean_eof _ _ _ Read)); auto. }
  destruct (reader_history_at_clean_eof _ _ _ _ _ History Read (proj1 EOF) (proj2 EOF)) as (Lex & NoNul).
  assert (NoNulInitial : ~ In ConfigLex.nul (unread initial)).
  { (* The read history reconstructs every byte on clean EOF. *)
    assert (Whole : normal_file_reads initial lines).
    { rewrite <- (app_nil_r lines). eapply history_adds_normal_prefix; [exact History |].
      constructor 1 with (last := final). inversion Read; subst; auto; discriminate. }
    apply (proj1 (ConfigLex.line_nul_scans_exact _ _ (normal_file_reads_refine_lines _ _ Whole))).
    exact NoNul. }
  assert (fields = []) as ->.
  { destruct fields as [|a rest]; [reflexivity |]. rewrite Zlength_cons in Count.
    pose proof (Zlength_nonneg rest). lia. }
  cbn [pending_words map] in Tokens. rewrite app_nil_r in Tokens.
  destruct p as [|conf records actors entries]; [discriminate |].
  exists conf, records, actors, entries. unfold Input.valid_input. rewrite Lex, <- Tokens.
  split; [reflexivity |]. split; [reflexivity |]. split; [|exact Prefix].
  split; [exact NoNulInitial | exact (proj1 Prefix)].
Qed.

Section Exit.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation).
Context (initial : InputStream) (past : list DiagnosticAttempt).

Definition reader_exit_frame state phase reason buffer start e log context :=
  (LOCALx [temp _input f; temp _config cfg; gvars gv; lvar _capacity tulong cap; lvar _context uchar_ptr ctx;
           temp _start_line (size_word start); temp _error (report_pointer (stopped_error gv phase reason))]
   (SEPx ([stream_at f state; data_at Tsh tulong (buffer_capacity buffer) cap; context_at ctx context;
           embedded_nul_literal gv; fold_right_sepcon (stopped_config cfg gv phase reason);
           delimiters_at (gv _whitespace); alloc_message_at gv; fold_right_sepcon (keyword_resources gv)] ++
          diagnostic_resources diagnostics_at gv stderr ep e log)))%assert.

Definition reader_loop_finished :=
  (EX state : InputStream, EX phase : ReaderPrefix, EX saved : list SavedField, EX slots : list val,
   EX buffer : LineBuffer, EX reason : ReaderStop, EX start : Z, EX e : int, EX log : list DiagnosticAttempt, EX context : val,
   !! (reader_exit_evidence gv initial state phase saved reason /\ fields_extent saved slots /\
       well_saved saved /\ buffer_extent buffer) &&
   (reader_cleanup_input ptr (map storage saved) slots line buffer base (phase_ids phase) (stopped_result reason) *
    reader_exit_frame state phase reason buffer start e log context))%logic.

Local Lemma heap_cleanup_split phase saved buffer :
  (((buffer_members buffer ++ base) ++ map storage saved) ++ phase_ids phase) =
  buffer_members buffer ++ phase_ledger phase base saved.
Proof. unfold phase_ledger. now rewrite !app_assoc. Qed.

Theorem reader_loop_exit_can_cleanup :
  (reader_outer_exit stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial past |--
   reader_loop_finished)%logic.
Proof.
  unfold reader_outer_exit. apply orp_left.
  - unfold reader_early_exit. Intros before lines accepted phase saved slots expected start err.
    unfold reader_line_early_stop. cbn [front_post RA_break]. rewrite distrib_orp_sepcon. apply orp_left.
    + unfold front_end, read_stopped. rewrite !exp_sepcon1. Intros state status buffer read_error e.
      unfold before_scan, reader_phase_frame. rewrite <- !frame_locals_and_resources.
      rewrite <- !insert_prop. repeat (apply derives_extract_prop; intro).
      unfold reader_loop_finished. set (why := finish_read state (configured phase) (Zlength saved)) in *.
      Exists state phase saved slots buffer (StopRead why) start e (past ++ end_attempt why read_error) Vundef.
      apply andp_right.
      * apply prop_right. split; [|tauto]. unfold why. eapply StoppedAtRead; eassumption.
      * unfold reader_cleanup_input, reader_exit_frame. rewrite <- frame_locals_and_resources.
        unfold io_locals, header_locals, end_locals, checked_read_cells, io_resources, diagnostic_resources, saved_slots.
        rewrite heap_cleanup_split, Zlength_map. cbn [getline_buffer_at stopped_config app].
        replace (Vint (stopped_result (StopRead why))) with (end_result why) by (destruct why; reflexivity).
        replace (report_pointer (stopped_error gv phase (StopRead why))) with (end_error gv why) by (destruct why; reflexivity).
        go_lowerx. apply andp_right; [apply prop_right; tauto |].
        sep_apply (saved_texts_can_be_released saved ltac:(now apply (proj1 (ltac:(assumption) : well_saved saved)))). cancel.
    + unfold front_nul. rewrite !exp_sepcon1. Intros bytes state status a current.
      unfold reader_phase_frame. rewrite <- frame_locals_and_resources.
      rewrite <- !insert_prop. repeat (apply derives_extract_prop; intro).
      unfold reader_loop_finished. Exists state phase saved slots (LiveBuffer a) StopNul
        (Zlength lines + 1) current past Vundef.
      apply andp_right.
      * apply prop_right. split; [|tauto]. eapply StoppedAtNul; eassumption.
      * unfold reader_cleanup_input, reader_exit_frame. rewrite <- frame_locals_and_resources.
        unfold scanned_line_locals, across_scan_locals, across_scan_cells, header_locals, diagnostic_resources, saved_slots.
        rewrite heap_cleanup_split, Zlength_map. cbn [buffer_at buffer_members buffer_pointer stopped_config stopped_error report_pointer app].
        go_lowerx. apply andp_right; [apply prop_right; tauto |].
        sep_apply (saved_texts_can_be_released saved ltac:(now apply (proj1 (ltac:(assumption) : well_saved saved)))). cancel.
  - unfold reader_token_exit. Intros before lines bytes state status a.
    unfold rejected_line. rewrite !exp_sepcon1. Intros accepted phase saved slots e reject start context.
    unfold line_pointer_frame, after_read_frame. rewrite <- sepcon_assoc, <- !frame_locals_and_resources.
    rewrite <- !insert_prop. repeat (apply derives_extract_prop; intro).
    unfold reader_loop_finished.
    Exists state phase saved slots (LiveBuffer a) (StopToken reject) start e past context.
    apply andp_right.
    + apply prop_right. split.
      * eapply StoppedAtToken; eassumption.
      * split; [assumption |]. split; [assumption |].
        cbn [buffer_extent]. pose proof (Zlength_nonneg bytes). lia.
    + unfold reader_cleanup_input, reader_exit_frame. rewrite <- frame_locals_and_resources.
      unfold rejected_line_cells, after_read_locals, after_read_cells, diagnostic_resources, saved_slots.
      rewrite heap_cleanup_split, Zlength_map. cbn [buffer_at buffer_members buffer_pointer stopped_config stopped_error app].
      change (phase_ledger phase (a :: base) saved) with (a :: phase_ledger phase base saved).
      go_lowerx. apply andp_right; [apply prop_right; tauto |]. cancel.
Qed.

Definition reader_returned v :=
  (EX state : InputStream, EX phase : ReaderPrefix, EX saved : list SavedField, EX slots : list val,
   EX buffer : LineBuffer, EX reason : ReaderStop, EX start : Z, EX e : int, EX log : list DiagnosticAttempt, EX context : val,
   !! (reader_exit_evidence gv initial state phase saved reason /\ v = Some (Vint (stopped_result reason))) &&
   (PROPx [] (LOCALx [] (SEPx [data_at Tsh field_array (field_slots (map storage saved) slots) ptr;
      data_at Tsh uchar_ptr (buffer_pointer buffer) line; heap_ids (base ++ phase_ids phase)])) *
     reader_exit_frame state phase reason buffer start e log context))%logic.

Theorem config_read_cleans_finished_loop {Espec : OracleKind} :
  semax fields_context reader_loop_finished reader_cleanup
    {| RA_normal := VST.msl.seplog.FF; RA_break := VST.msl.seplog.FF;
       RA_continue := VST.msl.seplog.FF; RA_return := reader_returned |}.
Proof.
  unfold reader_loop_finished. Intros state phase saved slots buffer reason start e log context.
  apply semax_extract_prop. intros (Evidence & Slots & [Sizes Spacing] & Extent).
  assert (Positive : Forall (fun a => 0 < id_size a) (map storage saved)).
  { apply Forall_map. eapply Forall_impl; [|exact Sizes]. intros x Size.
    change (0 < id_size (storage x)). rewrite (Size : saved_extent x).
    pose proof (Zlength_nonneg (ConfigNumber.token_bytes (text x))). lia. }
  pose proof (@config_read_cleanup_and_return Espec ptr (map storage saved) slots line buffer
    base (phase_ids phase) (stopped_result reason) Slots Positive Extent) as Cleanup.
  rewrite reader_cleanup_generated in Cleanup. cbn [hd] in Cleanup.
  assert (Closed : closed_wrt_modvars reader_cleanup (reader_exit_frame state phase reason buffer start e log context)).
  { unfold reader_cleanup, field_cleanup, line_cleanup, reader_return, reader_exit_frame. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Closed Cleanup) as Framed.
  eapply semax_pre_post; [| | | | |exact Framed].
  - apply andp_left2, derives_refl.
  - cbn [RA_normal frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - cbn [RA_break frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - intro v. cbn [RA_return frame_ret_assert]. apply andp_left2.
    unfold reader_exit_frame at 1.
    rewrite <- frame_locals_and_resources, <- !insert_prop. apply derives_extract_prop. intro Return.
    unfold reader_returned. Exists state phase saved slots buffer reason start e log context.
    rewrite prop_true_andp by tauto. unfold reader_exit_frame.
    rewrite <- frame_locals_and_resources. apply derives_refl.
Qed.
End Exit.
