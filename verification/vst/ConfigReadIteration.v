From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadIO ConfigReadAdvance ConfigReadStart
  ConfigOwned ConfigReadEOF ConfigScan ConfigReadLineScan ConfigReadPrefix ConfigReadState ConfigReadWord ConfigReadCommit
  ConfigReadWordStep ConfigReadTokenLoop ConfigReadTokenStep ConfigTokenizer ConfigReadClose ConfigReadAssembly ConfigReadInvariant.
From SemFlow Require ConfigWords ConfigLex.

#[local] Existing Instance ConfigWords.CompSpecs.

(* Split the generated outer-loop body just before its first strtok_r.
   Keep the tail verbatim for the loop composition. *)
Fixpoint find_outer_iteration_parts (s : statement) : list (statement * statement) :=
  match s with
  | Ssequence (Ssequence (Scall _ (Evar read _) _) (Sset _ _) as call)
      (Ssequence (Sifthenelse (Ebinop Olt (Etempvar n _) _ _) _ _ as guard)
        (Ssequence (Sset i _ as inc) (Ssequence scan tail))) =>
      if andb (Pos.eqb read _getline) (andb (Pos.eqb n _length) (Pos.eqb i _line_no))
      then [(Ssequence (Ssequence call guard) (Ssequence inc scan), tail)] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_outer_iteration_parts p ++ find_outer_iteration_parts q
  | _ => []
  end.

Definition reader_front := fst (hd (Sskip, Sskip) (find_outer_iteration_parts (fn_body f_config_read))).
Theorem reader_front_generated : reader_front =
  Ssequence (Ssequence getline_fragment read_length_guard) (Ssequence increment_line (Ssequence scan_line nul_exit)).
Proof. reflexivity. Qed.

Section ReaderFront.
Context (stream_at : val -> InputStream -> mpred).
Context (diagnostics_at : val -> list DiagnosticAttempt -> mpred).

Definition read_scan_specs := reader_io_specs stream_at diagnostics_at ++ scan_environment.
Definition read_scan_context := func_tycontext f_config_read ConfigWords.Vprog read_scan_specs nil.

Local Lemma read_scan_names : list_norepet (map fst ConfigWords.Vprog ++ map fst read_scan_specs).
Proof. apply ids_distinct_norepet. vm_compute. reflexivity. Qed.

Local Lemma io_in_read_scan : tycontext_sub (reader_io_context stream_at diagnostics_at) read_scan_context.
Proof.
  apply tycontext_sub_Gprog_app1; [|exact read_scan_names].
  apply ids_distinct_norepet. vm_compute. reflexivity.
Qed.

Local Lemma scan_in_read_scan : tycontext_sub scan_context read_scan_context.
Proof.
  apply tycontext_sub_Gprog_app2; [|exact read_scan_names].
  apply ids_distinct_norepet. vm_compute. reflexivity.
Qed.

Context (f line cap : val) (before : InputStream) (other : list IdAllocation) (gv : globals)
  (stderr ep : val) (old : int) (past : list DiagnosticAttempt) (configured : bool) (count number start : Z).

Definition before_scan := (LOCALx [temp _line_no (size_word number); temp _start_line (size_word start)]
  (SEPx [embedded_nul_literal gv]))%assert.

Definition front_input buffer :=
  (PROP ()
   (LOCALx (io_locals f line cap ++ read_running gv configured count)
     (SEPx (checked_read_cells stream_at diagnostics_at f line cap before None buffer other gv stderr ep old past))) * before_scan)%logic.

Definition across_scan_locals := header_locals configured count ++
  [lvar _capacity tulong cap; temp _input f; temp _result (Vint Int.mone)].
Definition across_scan_cells state a current :=
  [data_at Tsh tulong (buffer_capacity (LiveBuffer a)) cap; stream_at f state; heap_ids (a :: other)] ++
  diagnostic_resources diagnostics_at gv stderr ep current past.
Definition across_scan state a current := (LOCALx across_scan_locals (SEPx (across_scan_cells state a current)))%assert.

Definition front_ready :=
  (EX bytes : list ascii, EX state : InputStream, EX status : ReadStatus, EX a : IdAllocation, EX current : int,
   PROP (getline_effect before (Some bytes) state status; ssize_line bytes;
         Zlength (line_bytes bytes) <= id_size a < Ptrofs.modulus; ~ In ConfigLex.nul bytes)
   (LOCALx (temp _error nullval :: temp _start_line (size_word start) ::
            scanned_line_locals line (number + 1) gv ++ across_scan_locals)
     (SEPx ([data_at Tsh uchar_ptr (id_pointer a) line; line_window bytes a; embedded_nul_literal gv] ++
           across_scan_cells state a current))))%assert.

Definition front_nul :=
  (EX bytes : list ascii, EX state : InputStream, EX status : ReadStatus, EX a : IdAllocation, EX current : int,
   PROP (getline_effect before (Some bytes) state status; buffer_extent (LiveBuffer a); In ConfigLex.nul bytes)
   (LOCALx (temp _start_line (size_word (number + 1)) :: temp _error (gv ___stringlit_19) ::
            scanned_line_locals line (number + 1) gv ++ across_scan_locals)
     (SEPx ([data_at Tsh uchar_ptr (id_pointer a) line; allocation_at a; embedded_nul_literal gv] ++
           across_scan_cells state a current))))%assert.

Definition front_end := (read_stopped stream_at diagnostics_at f line cap before other gv stderr ep old past configured count * before_scan)%logic.
Definition front_post :=
  {| RA_normal := front_ready; RA_break := orp front_end front_nul;
     RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.

Theorem config_read_gets_and_scans_line {Espec : OracleKind} buffer :
  isptr f -> isptr stderr -> 0 <= count <= 6 -> buffer_extent buffer ->
  semax read_scan_context (front_input buffer) reader_front front_post.
Proof.
  intros File Stderr Count Extent. rewrite reader_front_generated.
  pose proof (@config_read_checked_getline stream_at diagnostics_at Espec f line cap before buffer other
    gv stderr ep old past configured count File Stderr Count Extent) as Get.
  rewrite checked_reads_generated in Get. cbn [hd checked_read_statement] in Get.
  eapply semax_Delta_subsumption in Get; [|exact io_in_read_scan].
  assert (Kept : closed_wrt_modvars (Ssequence getline_fragment read_length_guard) before_scan).
  { unfold getline_fragment, read_length_guard, read_end_branch, file_status_fragment, file_indicator, handle_end, before_scan.
    auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Kept Get) as GetFramed.
  match type of GetFramed with semax _ _ _ ?post => eapply semax_seq with (Q := RA_normal post) end.
  - eapply semax_pre_post; [| | | | |exact GetFramed].
    + apply andp_left2, derives_refl.
    + apply andp_left2, derives_refl.
    + cbn [RA_break overridePost frame_ret_assert checked_read_post front_post].
      apply andp_left2, orp_right1, derives_refl.
    + cbn [RA_continue overridePost frame_ret_assert checked_read_post]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return overridePost frame_ret_assert checked_read_post]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - cbn [RA_normal frame_ret_assert checked_read_post]. unfold read_continues.
    rewrite !exp_sepcon1. Intros bytes state status buffer' current.
    unfold before_scan. rewrite <- frame_locals_and_resources.
    unfold checked_read_cells, io_locals, io_resources, read_running, header_locals, end_locals, diagnostic_resources.
    cbn [app]. Intros. destruct buffer' as [n | a].
    { match goal with Impossible : getline_buffer_fits (Some _) (NoBuffer _) |- _ => contradiction Impossible end. }
    assert (Read : getline_effect before (Some bytes) state status) by assumption.
    assert (Live : buffer_extent (LiveBuffer a)) by assumption.
    assert (Capacity : getline_buffer_fits (Some bytes) (LiveBuffer a)) by assumption.
    assert (Length : ssize_line bytes).
    { inversion Read; subst. all: assumption. }
    cbn [buffer_extent getline_buffer_fits] in Live, Capacity.
    assert (Fits : Zlength (line_bytes bytes) <= id_size a < Ptrofs.modulus) by lia.
    pose proof (@config_read_scans_and_checks_nul Espec line number start bytes a gv Length Fits) as Scan.
    rewrite outer_line_scan_generated in Scan. cbn [hd] in Scan.
    eapply semax_Delta_subsumption in Scan; [|exact scan_in_read_scan].
    assert (Frame : closed_wrt_modvars (Ssequence increment_line (Ssequence scan_line nul_exit)) (across_scan state a current)).
    { unfold increment_line, scan_line, nul_exit, across_scan, across_scan_locals, header_locals. cbn [app]. auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Frame Scan) as ScanFramed.
    eapply semax_pre_post; [| | | | |exact ScanFramed].
    + unfold across_scan, scanned_line_locals, across_scan_locals, across_scan_cells,
        header_locals, diagnostic_resources, end_literals.
      rewrite <- frame_locals_and_resources. cbn [app buffer_members getline_buffer_at]. entailer!.
    + cbn [RA_normal frame_ret_assert front_post].
      unfold front_ready. Exists bytes state status a current.
      unfold across_scan. rewrite <- frame_locals_and_resources.
      unfold scanned_line_locals, across_scan_locals, across_scan_cells, header_locals, diagnostic_resources.
      cbn [app]. entailer!.
    + cbn [RA_break frame_ret_assert front_post]. apply orp_right2.
      unfold front_nul. Exists bytes state status a current.
      unfold across_scan. rewrite <- frame_locals_and_resources.
      unfold scanned_line_locals, across_scan_locals, across_scan_cells, header_locals, diagnostic_resources.
      cbn [app]. entailer!.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
End ReaderFront.

Definition reader_tail := snd (hd (Sskip, Sskip) (find_outer_iteration_parts (fn_body f_config_read))).
Theorem reader_tail_generated : reader_tail =
  Ssequence (hd Sskip (find_line_words (fn_body f_config_read))) check_record.
Proof. reflexivity. Qed.

Section ReaderTokens.
Context (stream_at : val -> InputStream -> mpred).
Context (diagnostics_at : val -> list DiagnosticAttempt -> mpred).

Definition reader_step_specs := read_scan_specs stream_at diagnostics_at ++ token_loop_specs.
Definition reader_step_context := func_tycontext f_config_read ConfigWords.Vprog reader_step_specs nil.

Local Lemma reader_step_names : list_norepet (map fst ConfigWords.Vprog ++ map fst reader_step_specs).
Proof. apply ids_distinct_norepet. vm_compute. reflexivity. Qed.

Local Lemma scan_in_reader_step : tycontext_sub (read_scan_context stream_at diagnostics_at) reader_step_context.
Proof.
  apply tycontext_sub_Gprog_app1; [|exact reader_step_names].
  apply ids_distinct_norepet. vm_compute. reflexivity.
Qed.

Local Lemma tokens_in_reader_step : tycontext_sub token_loop_context reader_step_context.
Proof.
  apply tycontext_sub_Gprog_app2; [|exact reader_step_names].
  apply ids_distinct_norepet. vm_compute. reflexivity.
Qed.

Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation)
  (past : list DiagnosticAttempt) (before : InputStream) (number expected start : Z).
Context (accepted : list string) (prefix : ReaderPrefix) (saved : list SavedField) (slots : list val) (old : int).

Definition reader_phase_frame :=
  (LOCALx [temp _config cfg; lvar _fields field_array ptr; temp _expected (size_word expected); lvar _context uchar_ptr ctx]
   (SEPx [saved_slots ptr saved slots; saved_texts saved; fold_right_sepcon (phase_cells cfg gv prefix);
          context_at ctx Vundef; delimiters_at (gv _whitespace); alloc_message_at gv;
          fold_right_sepcon (keyword_resources gv)]))%assert.

Definition reader_line_input buffer :=
  (front_input stream_at diagnostics_at f line cap before (phase_ledger prefix base saved)
      gv stderr ep old past (configured prefix) (Zlength saved) number start buffer * reader_phase_frame)%logic.

Definition after_read_locals := [temp _input f; temp _result (Vint Int.mone); lvar _capacity tulong cap].
Definition after_read_cells state a :=
  [data_at Tsh tulong (buffer_capacity (LiveBuffer a)) cap; stream_at f state;
   stderr_cell gv stderr; diagnostics_at stderr past; embedded_nul_literal gv] ++ end_literals gv.
Definition after_read_frame state a := (LOCALx after_read_locals (SEPx (after_read_cells state a)))%assert.

Definition reader_line_tokenized :=
  (EX bytes : list ascii, EX state : InputStream, EX status : ReadStatus, EX a : IdAllocation,
   !! (getline_effect before (Some bytes) state status /\
       (Zlength bytes + 1 <= id_size a < Ptrofs.modulus) /\ ~ In ConfigLex.nul bytes) &&
   ((line_result cfg ptr ep ctx gv (a :: base) a bytes (number + 1) (accepted ++ pending_words saved) *
     line_pointer_frame a line) * after_read_frame state a))%logic.

Definition reader_line_early_stop :=
  (RA_break (front_post stream_at diagnostics_at f line cap before (phase_ledger prefix base saved)
    gv stderr ep old past (configured prefix) (Zlength saved) number start) * reader_phase_frame)%logic.

(* Combine the checked read and the actual tokenizer loop. A failed token
   still reaches the final error guard. The two early breaks bypass it. *)
Theorem config_read_reads_and_tokenizes {Espec : OracleKind} buffer :
  isptr f -> isptr stderr -> buffer_extent buffer ->
  prefix_matches accepted prefix -> pending_fields prefix saved expected -> well_saved saved -> fields_extent saved slots ->
  semax reader_step_context (reader_line_input buffer)
    (Ssequence reader_front (hd Sskip (find_line_words (fn_body f_config_read))))
    {| RA_normal := reader_line_tokenized;
       RA_break := reader_line_early_stop;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  intros File Stderr Buffer Prefix Pending Saved Slots.
  assert (Count : 0 <= Zlength saved <= 6).
  { pose proof (ConfigReadInvariant.pending_fields_fit _ _ _ Pending). lia. }
  pose proof (@config_read_gets_and_scans_line stream_at diagnostics_at f line cap before (phase_ledger prefix base saved)
    gv stderr ep old past (configured prefix) (Zlength saved) number start Espec buffer File Stderr Count Buffer) as Read.
  eapply semax_Delta_subsumption in Read; [|exact scan_in_reader_step].
  assert (Frame : closed_wrt_modvars reader_front reader_phase_frame).
  { rewrite reader_front_generated. unfold getline_fragment, read_length_guard, read_end_branch,
      file_status_fragment, file_indicator, handle_end, increment_line, scan_line, nul_exit, reader_phase_frame.
    auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Frame Read) as ReadFramed.
  match type of ReadFramed with semax _ _ _ ?post => eapply semax_seq with (Q := RA_normal post) end.
  - eapply semax_pre_post; [| | | | |exact ReadFramed].
    + apply andp_left2, derives_refl.
    + apply andp_left2, derives_refl.
    + apply andp_left2, derives_refl.
    + cbn [RA_continue overridePost frame_ret_assert front_post]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return overridePost frame_ret_assert front_post]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - cbn [RA_normal frame_ret_assert front_post]. unfold front_ready.
    rewrite !exp_sepcon1. Intros bytes state status a current.
    unfold reader_phase_frame. rewrite <- frame_locals_and_resources.
    unfold scanned_line_locals, across_scan_locals, across_scan_cells, header_locals, diagnostic_resources.
    cbn [app]. Intros.
    assert (Effect : getline_effect before (Some bytes) state status) by assumption.
    assert (Fit : Zlength (line_bytes bytes) <= id_size a < Ptrofs.modulus) by assumption.
    rewrite line_bytes_size in Fit.
    assert (NoNul : ~ In ConfigLex.nul bytes) by assumption.
    pose proof (@config_read_line_words cfg ptr ep ctx gv (a :: base) a bytes (number + 1)
      (accepted ++ pending_words saved) Espec line expected start Fit NoNul) as Tokens.
    eapply semax_Delta_subsumption in Tokens; [|exact tokens_in_reader_step].
    assert (Kept : closed_wrt_modvars (hd Sskip (find_line_words (fn_body f_config_read))) (after_read_frame state a)).
    { rewrite line_words_generated, token_loop_generated. cbn [hd].
      unfold first_word, token_guard, ConfigReadFeed.reader_word_body,
        ConfigReadOpen.open_record, ConfigReadOpen.check_width, ConfigReadRecords.select_width,
        ConfigReadOpen.bad_keyword_choice, capture_word, check_word, ConfigReadAssembly.increment_count,
        ConfigReadCommit.record_handler, ConfigReadRecords.commit_record, after_record_statement,
        check_record, accept_record, ConfigReadFields.field_cleanup, next_word, tok_call,
        after_read_frame, after_read_locals.
      auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Kept Tokens) as TokensFramed.
    eapply semax_pre_post; [| | | | |exact TokensFramed].
    + unfold line_input, compare_normal. rewrite !exp_sepcon1. Exists accepted prefix saved slots current.
      unfold line_fixed, word_cells, reader_locals, after_read_frame, after_read_locals, after_read_cells, line_pointer_frame.
      rewrite <- !frame_locals_and_resources. cbn [app]. entailer!.
      change (phase_ledger prefix (a :: base) saved) with (a :: phase_ledger prefix base saved).
      rewrite fold_right_sepcon_app. cbn [fold_right_sepcon]. cancel.
    + cbn [RA_normal frame_ret_assert normal_ret_assert]. unfold reader_line_tokenized.
      Exists bytes state status a. apply andp_right.
      * apply prop_right. exact (conj Effect (conj Fit NoNul)).
      * apply andp_left2, derives_refl.
    + cbn [RA_break frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_continue frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
End ReaderTokens.
