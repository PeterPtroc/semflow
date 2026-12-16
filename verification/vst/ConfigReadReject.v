From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigGetline ConfigReadStart ConfigReadFields ConfigReadAssembly
  ConfigReadPrefix ConfigReadState ConfigReadOpen ConfigReadAdvance ConfigReadWord ConfigReadSave ConfigReadCommit
  ConfigReadClose ConfigReadWordStep ConfigReadFeed ConfigReadTokenStep ConfigReadTokenLoop ConfigReadIteration ConfigTokenWindow
  ConfigTokenizer ConfigReadTokenExit ConfigReadRecords ConfigReadInvariant ConfigDispatch ConfigReadEOF ConfigLineInput.
From SemFlow Require ConfigWords ConfigNumber ConfigLex ConfigTask Input InputPrefix ConfigInitRefinement.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Inductive TokenRejection :=
| RejectedBeforeStore (why : AdvanceFailure) (raw : list ascii)
| RejectedAfterStore (request : RecordRequest) (reply : RecordReply).

Definition rejection_phase_cells cfg gv phase failure := match failure with
  | RejectedBeforeStore _ _ => phase_cells cfg gv phase
  | RejectedAfterStore _ reply => setup_rejected_cells cfg phase reply ++ parser_literals gv
  end.

Definition advance_label gv phase why : val * list byte :=
  (advance_error gv phase why, ConfigWords.bytes
    (match why with
     | UnknownKeyword => bad_keyword_message (configured phase)
     | FieldAllocationFailed => field_allocation_message
     end)).

Definition token_report gv phase failure : option (val * list byte) := match failure with
  | RejectedBeforeStore why _ => Some (advance_label gv phase why)
  | RejectedAfterStore _ reply => record_report gv reply
  end.

Definition rejection_evidence gv tokens accepted phase saved failure := match failure with
  | RejectedBeforeStore why raw =>
      (exists remaining, tokens = accepted ++ pending_words saved ++ string_of_list_ascii raw :: remaining) /\
      (match why with
       | UnknownKeyword => saved = [] /\ InputPrefix.keyword_width (configured phase) (string_of_list_ascii raw) = O
       | FieldAllocationFailed => True
       end)
  | RejectedAfterStore req reply =>
      (exists remaining, tokens = accepted ++ pending_words saved ++ remaining) /\
      reader_request phase req /\ words req = map saved_word saved /\
      record_reply_ok req reply /\ reply_refines_prefix accepted phase req reply /\
      record_report gv reply <> None /\ rejects_record reply
  end.

Definition rejected_line_cells cfg ptr gv ep e ctx base a phase saved slots failure saved_context :=
  [saved_slots ptr saved slots; ConfigNumber.errno_at ep e; owned (map storage saved);
   fold_right_sepcon (rejection_phase_cells cfg gv phase failure);
   heap_ids (phase_ledger phase base saved); allocation_at a; context_at ctx saved_context;
   delimiters_at (gv _whitespace); alloc_message_at gv; fold_right_sepcon (keyword_resources gv)].

Definition rejected_line cfg ptr ep ctx gv base a current tokens :=
  (EX accepted : list string, EX phase : ReaderPrefix, EX saved : list SavedField,
   EX slots : list val, EX e : int, EX failure : TokenRejection, EX start : Z, EX saved_context : val,
   PROP (prefix_matches accepted phase; well_saved saved; fields_extent saved slots;
         rejection_evidence gv tokens accepted phase saved failure)
   LOCAL (temp _error (report_pointer (token_report gv phase failure)); temp _count (size_word (Zlength saved));
          lvar _fields field_array ptr; temp _config cfg; gvars gv; temp _start_line (size_word start);
          temp _line_no (size_word current); lvar _context uchar_ptr ctx)
   (SEPx (rejected_line_cells cfg ptr gv ep e ctx base a phase saved slots failure saved_context)))%assert.

Local Lemma use_word_resources a bytes i walked skip raw more :
  Zlength bytes + 1 <= id_size a < Ptrofs.modulus ->
  line_cursor bytes i walked (span_input skip raw more) ->
  (cstring Tsh (ConfigNumber.token_bytes raw) (line_address a (i + Zlength skip)) *
     (fold_right_sepcon (suffix_cells a i skip raw more) * (line_span a 0 i * line_slack bytes a))
  |-- allocation_at a)%logic.
Proof.
  intros Fits Cursor. eapply derives_trans; [|exact (rejected_cursor_can_release bytes a i walked skip raw more Fits Cursor)].
  unfold text_at, ConfigId.text_at. cancel.
Qed.

(* Join the live line segments and keep the exact prefix resources. A
   rejected CONFIG can have initialized part of the Config, so its frame
   uses setup_rejected_cells. A failed strdup does not add a saved field. *)
Theorem line_failed_can_exit cfg ptr ep ctx gv base a bytes current previous :
  Zlength bytes + 1 <= id_size a < Ptrofs.modulus ->
  (line_failed cfg ptr ep ctx gv base a bytes current previous |--
   rejected_line cfg ptr ep ctx gv base a current (previous ++ Input.lex [] bytes))%logic.
Proof.
  intro Fits. unfold line_failed.
  Intros i walked skip raw more accepted phase saved old tail expected start.
  rename H into Cursor, H0 into Token, H1 into Prefix, H3 into Saved, H4 into Slots, H5 into Spelling.
  assert (Stream : previous ++ Input.lex [] bytes =
      accepted ++ pending_words saved ++ string_of_list_ascii raw :: Input.lex [] (span_tail more)).
  { destruct Cursor as (_ & _ & _ & Lex). rewrite Lex, (ConfigLex.token_call_lex _ _ Token).
    rewrite app_assoc, <- Spelling, <- app_assoc.
    destruct more as [[sep rest] |]; reflexivity. }
  unfold word_failure. rewrite !distrib_orp_sepcon. apply orp_left.
  - unfold advance_break. rewrite !exp_sepcon1. Intros why e.
    unfold advance_frame, failed_word_frame, line_frame, line_fixed.
    rewrite <- !frame_locals_and_resources. unfold advance_resources, save_resources.
    cbn [app]. rewrite <- !insert_prop. apply derives_extract_prop. intro Why.
    unfold rejected_line. cbn [rejection_evidence rejection_phase_cells token_report report_pointer].
    set (opened := choose_new (Zlength saved) start current).
    set (context := line_address a (i + span_advance skip raw more)).
    set (first := match why with UnknownKeyword => old | FieldAllocationFailed => nullval end).
    Exists accepted phase saved (first :: tail) e (RejectedBeforeStore why raw) opened context.
    assert (NewSlots : fields_extent saved (first :: tail)).
    { unfold fields_extent, field_slots in *. rewrite !Zlength_app, !Zlength_cons in *. lia. }
    assert (Reason : rejection_evidence gv (previous ++ Input.lex [] bytes) accepted phase saved
                     (RejectedBeforeStore why raw)).
    { cbn [rejection_evidence]. split; [eexists; exact Stream |].
      destruct why; [|exact I]. destruct Why as [Empty Width]. subst saved. split; [reflexivity |].
      unfold selected_width, choose_new, grammar_width, ConfigInitRefinement.spelling in Width.
      cbn [Zlength ConfigTask.chars] in Width. change (Z.of_nat
        (InputPrefix.keyword_width (configured phase) (string_of_list_ascii raw)) = 0) in Width.
      lia. }
    unfold rejected_line_cells, advance_failed_slots, saved_slots. cbn.
    go_lowerx. repeat (apply andp_right; [apply prop_right; tauto |]).
    cancel. sep_apply (saved_texts_can_be_released saved (proj1 Saved)). cancel.
    eapply derives_trans; [|exact (use_word_resources a bytes i walked skip raw more Fits Cursor)]. unfold suffix_cells. destruct more as [[sep rest] |]; cbn [fold_right_sepcon]; cancel.
  - rewrite !exp_sepcon1. Intros a'. rewrite !corable_andp_sepcon1 by apply corable_prop. apply derives_extract_prop.
    intros (Filled & Slots').
    unfold word_exit, compare_break. rewrite !exp_sepcon1. Intros req reply e.
    unfold word_frame, failed_word_frame, line_frame, line_fixed.
    rewrite <- !frame_locals_and_resources. cbn [app].
    rewrite <- !insert_prop. repeat (apply derives_extract_prop; intro).
    unfold rejected_line.
    set (filled := saved ++ [saved_field a' raw]) in *.
    set (opened := choose_new (Zlength saved) start current).
    set (context := line_address a (i + span_advance skip raw more)).
    Exists accepted phase filled tail e (RejectedAfterStore req reply) opened context.
    assert (Seen : exists remaining, previous ++ Input.lex [] bytes = accepted ++ pending_words filled ++ remaining).
    { exists (Input.lex [] (span_tail more)). unfold filled. rewrite pending_words_push with (word := Vundef).
      rewrite <- !app_assoc. exact Stream. }
    unfold rejected_line_cells, rejection_evidence, rejection_phase_cells, token_report.
    rewrite record_report_pointer.
    go_lowerx. repeat (apply andp_right; [apply prop_right; tauto |]).
    cancel. eapply derives_trans; [|exact (use_word_resources a bytes i walked skip raw more Fits Cursor)]. unfold suffix_cells. destruct more as [[sep rest] |]; cbn [fold_right_sepcon]; cancel.
Qed.

Theorem token_rejection_report_owned cfg ptr gv ep e ctx base a phase saved slots failure saved_context tokens accepted :
  rejection_evidence gv tokens accepted phase saved failure ->
  exists pointer bytes sh rest,
    token_report gv phase failure = Some (pointer, bytes) /\ readable_share sh /\
    fold_right_sepcon (rejected_line_cells cfg ptr gv ep e ctx base a phase saved slots failure saved_context) =
      (cstring sh bytes pointer * rest)%logic.
Proof.
  intro Evidence. destruct failure as [why raw | req reply].
  - destruct why.
    + unfold token_report, advance_label, advance_error.
      unfold rejected_line_cells, keyword_resources.
      destruct (configured phase);
        (do 4 eexists; split; [reflexivity | split; [apply readable_Ers |]]).
      all: cbn [fold_right_sepcon]; unfold keyword_error_at; apply pred_ext; cancel; apply derives_refl.
    + exists (gv ___stringlit_22), (ConfigWords.bytes field_allocation_message), Ers.
      eexists. split; [reflexivity |]. split; [apply readable_Ers |].
      unfold rejected_line_cells, alloc_message_at. cbn [fold_right_sepcon].
      apply pred_ext; cancel; apply derives_refl.
  - destruct Evidence as (_ & Request & Words & Reply & Refines & HasReport & Rejected).
    destruct (record_report gv reply) as [[p bytes] |] eqn:Report; [|contradiction].
    destruct (record_partition_after_rejection cfg gv phase req reply base saved Request Reply) as (_ & Partition & _);
      [congruence |].
    destruct (report_partition cfg gv req reply Reply) as [frame Owns].
    exists p, bytes, Ers. eexists. cbn [token_report]. rewrite Report. split; [reflexivity |].
    split; [apply readable_Ers |].
    unfold rejected_line_cells. cbn [rejection_phase_cells fold_right_sepcon].
    rewrite <- Partition, app_assoc, fold_right_sepcon_app, Owns, Report.
    cbn [report_string]. apply pred_ext; cancel; apply derives_refl.
Qed.

Section RejectGuard.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).

Theorem config_read_breaks_after_rejected_token {Espec : OracleKind} cfg ptr ep ctx gv base a current tokens :
  semax (reader_step_context stream_at diagnostics_at) (rejected_line cfg ptr ep ctx gv base a current tokens)
    check_record
    {| RA_normal := VST.msl.seplog.FF; RA_break := rejected_line cfg ptr ep ctx gv base a current tokens;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  unfold rejected_line at 1. Intros accepted phase saved slots e failure start context.
  assert (Evidence : rejection_evidence gv tokens accepted phase saved failure) by assumption.
  destruct (token_rejection_report_owned cfg ptr gv ep e ctx base a phase saved slots failure context
    tokens accepted Evidence) as (p & bytes & sh & rest & Report & Readable & Resources).
  rewrite Report. cbn [report_pointer].
  set (cells := rejected_line_cells cfg ptr gv ep e ctx base a phase saved slots failure context) in *.
  set (locals := [temp _count (size_word (Zlength saved)); lvar _fields field_array ptr; temp _config cfg;
    gvars gv; temp _start_line (size_word start); temp _line_no (size_word current); lvar _context uchar_ptr ctx]).
  assert (Facts : (fold_right_sepcon cells |-- !! isptr p && weak_valid_pointer p)%logic).
  { rewrite Resources. apply andp_right.
    - eapply derives_trans; [apply sepcon_derives; [apply cstring_local_facts | apply derives_refl] |].
      rewrite <- (andp_TT (!! (isptr p /\ Zlength bytes + 1 < Ptrofs.modulus))) at 1.
      rewrite sepcon_comm, sepcon_andp_prop. apply andp_left1, prop_derives. tauto.
    - apply valid_pointer_weak', sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity; exact Readable. }
  eapply semax_pre with (P' := (!! isptr p && PROPx [] (LOCALx (temp _error p :: locals) (SEPx cells)))%logic).
  - apply andp_left2, andp_right; [|apply derives_refl]. go_lowerx.
    eapply derives_trans; [exact Facts | apply andp_left1, derives_refl].
  - apply semax_extract_prop. intro Pointer.
    assert (Valid : fold_right_sepcon cells |-- weak_valid_pointer p) by
      (eapply derives_trans; [exact Facts | apply andp_left2, derives_refl]).
    pose proof (@reader_guard_rejects stream_at diagnostics_at Espec p cells Pointer Valid) as Guard.
    set (keep := (LOCALx locals (SEPx []))%assert).
    pose proof (semax_frame _ _ _ _ _ (reader_guard_frame keep) Guard) as Framed.
    eapply semax_pre_post; [| | | | |exact Framed].
    + apply andp_left2. unfold error_guard_input, keep. rewrite <- frame_locals_and_resources, app_nil_r.
      apply derives_refl.
    + cbn [RA_normal frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_break frame_ret_assert]. apply andp_left2. unfold error_guard_input, keep.
      rewrite <- frame_locals_and_resources, app_nil_r. unfold rejected_line.
      Exists accepted phase saved slots e failure start context. rewrite Report. cbn [report_pointer].
      unfold locals. rewrite <- !insert_prop, !prop_true_andp by assumption. apply derives_refl.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
End RejectGuard.
