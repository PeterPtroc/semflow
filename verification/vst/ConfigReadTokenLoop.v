From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigReadAssembly
  ConfigReadPrefix ConfigReadOpen ConfigReadRecords ConfigReadCommit ConfigReadClose ConfigReadWord ConfigReadAdvance ConfigReadInvariant ConfigReadState ConfigReadWordStep
  ConfigReadFeed ConfigReadTokenStep ConfigTokenizer ConfigTokenWindow ConfigLex ConfigGetline.
From SemFlow Require ConfigWords ConfigNumber ConfigId ConfigScan Input.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Lemma reader_has_slot (prefix : ReaderPrefix) saved expected tail :
  pending_fields prefix saved expected -> fields_extent saved tail -> exists old rest, tail = old :: rest.
Proof.
  intros Pending Extent. destruct tail as [|old rest]; [|eauto].
  unfold fields_extent, field_slots in Extent. rewrite app_nil_r, !Zlength_map in Extent.
  pose proof (pending_fields_fit _ _ _ Pending). exfalso; lia.
Qed.

Lemma token_span_call skip raw more :
  Forall is_space skip -> Forall is_word raw -> raw <> [] ->
  (match more with None => True | Some (sep, _) => is_space sep end) ->
  token_call (span_input skip raw more) (span_reply skip raw more).
Proof. intros. destruct more as [[sep tail] |]; unfold span_input, span_reply; [|rewrite app_nil_r]; now constructor. Qed.

Fixpoint find_line_words (s : statement) : list statement :=
  match s with
  | Ssequence (Ssequence (Ssequence (Sset _ _) (Scall _ (Evar id _) _)) (Sset _ _) as first)
      (Sloop _ _ as loop) => if Pos.eqb id _strtok_r then [Ssequence first loop] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_line_words p ++ find_line_words q
  | _ => []
  end.

Theorem line_words_generated : find_line_words (fn_body f_config_read) =
  [Ssequence first_word (hd Sskip (find_token_loops (fn_body f_config_read)))].
Proof. reflexivity. Qed.

Section Line.
  Context (cfg ptr ep ctx : val) (gv : globals) (base : list IdAllocation)
    (a : IdAllocation) (line : list ascii) (current : Z) (previous : list string).

  Definition line_cursor i walked rest :=
    0 <= i /\ i + Zlength rest = Zlength line /\ ~ In ConfigLex.nul rest /\
    Input.lex [] line = walked ++ Input.lex [] rest.

  Lemma line_cursor_push i walked skip raw more :
    line_cursor i walked (span_input skip raw more) ->
    token_call (span_input skip raw more) (span_reply skip raw more) ->
    line_cursor (i + span_advance skip raw more) (walked ++ [string_of_list_ascii raw]) (span_tail more).
  Proof.
    intros (Nonneg & Length & NoNul & Lex) Call.
    rewrite word_span_length in Length. apply token_call_lex in Call. rewrite Call in Lex.
    pose proof (Zlength_nonneg skip). pose proof (Zlength_nonneg raw).
    unfold line_cursor, span_advance, span_tail, span_reply, token_words in *.
    destruct more as [[sep rest] |]; (split; [lia |]); (split; [lia |]); split.
    - unfold span_input in NoNul. rewrite !in_app_iff in NoNul. simpl in NoNul. tauto.
    - simpl. rewrite <- app_assoc. exact Lex.
    - cbn; tauto.
    - cbn [Input.lex]. rewrite app_nil_r. exact Lex.
  Qed.

  Definition line_fixed := [lvar _context (tptr tuchar) ctx].
  Definition line_frame i :=
    (LOCALx line_fixed (SEPx [line_span a 0 i; line_slack line a; delimiters_at (gv _whitespace)]))%assert.

  Definition line_token_resources i rest reply :=
    (LOCALx [temp _word (returned_word (line_address a i) reply); temp _line_no (size_word current)]
     (SEPx [token_storage rest (line_address a i) reply;
            context_at ctx (continuation rest (line_address a i) reply);
            alloc_message_at gv; fold_right_sepcon (keyword_resources gv)]))%assert.

  Definition line_head :=
    (EX i : Z, EX walked : list string, EX rest : list ascii, EX reply : TokenReply,
     EX expected : Z, EX start : Z,
     !! (line_cursor i walked rest /\ token_call rest reply) &&
     (compare_normal cfg ptr gv ep (previous ++ walked) base expected start *
      line_token_resources i rest reply * line_frame i))%logic.

  Definition line_next :=
    (EX i : Z, EX walked : list string, EX rest : list ascii, EX expected : Z, EX start : Z,
     !! line_cursor i walked rest &&
     (compare_normal cfg ptr gv ep (previous ++ walked) base expected start *
      LOCALx [temp _line_no (size_word current)]
       (SEPx [text_at rest (line_address a i); context_at ctx (line_address a i);
              alloc_message_at gv; fold_right_sepcon (keyword_resources gv)]) * line_frame i))%logic.

  Definition line_done :=
    (EX expected : Z, EX start : Z, EX saved_context : val,
     compare_normal cfg ptr gv ep (previous ++ Input.lex [] line) base expected start *
     LOCALx (temp _line_no (size_word current) :: line_fixed)
       (SEPx [allocation_at a; context_at ctx saved_context; delimiters_at (gv _whitespace);
              alloc_message_at gv; fold_right_sepcon (keyword_resources gv)]))%logic.

  (* A break from the parser is distinct from exhausting the line. Preserve
     the offending token, retained fields, and the remaining line allocation. *)
  Definition line_failed :=
    (EX i : Z, EX walked : list string, EX skip : list ascii, EX raw : list ascii,
     EX more : option (ascii * list ascii), EX accepted : list string, EX phase : ReaderPrefix,
     EX saved : list SavedField, EX old : val, EX tail : list val, EX expected : Z, EX start : Z,
     !! (line_cursor i walked (span_input skip raw more) /\
         token_call (span_input skip raw more) (span_reply skip raw more) /\
         prefix_matches accepted phase /\ pending_fields phase saved expected /\ well_saved saved /\
         fields_extent saved (old :: tail) /\ accepted ++ pending_words saved = previous ++ walked) &&
     (word_failure Tsh cfg ptr gv ep accepted phase saved old tail base expected start current
        (line_address a (i + Zlength skip)) raw * failed_word_frame a i skip raw more ctx * line_frame i))%logic.

  Definition line_result := orp line_done line_failed.

  Local Lemma line_token_fits i walked rest :
    Zlength line + 1 <= id_size a < Ptrofs.modulus -> line_cursor i walked rest ->
    i + Zlength rest + 1 < Ptrofs.modulus.
  Proof. unfold line_cursor. lia. Qed.

  Local Lemma line_next_rejoins {Espec : OracleKind} :
    semax token_loop_context line_next next_word (loop2_ret_assert line_head (normal_ret_assert line_result)).
  Proof.
    unfold line_next. Intros i walked rest expected start.
    apply semax_extract_prop. intros Cursor.
    unfold compare_normal. rewrite !exp_sepcon1. Intros accepted prefix saved tail e.
    unfold reader_locals, word_cells, line_frame, line_fixed.
    rewrite <- !frame_locals_and_resources. cbn [app]. Intros.
    set (frame_locals := reader_locals cfg ptr gv prefix (Zlength saved) expected start ++
      (temp _line_no (size_word current) :: line_fixed)).
    set (frame_cells := word_cells cfg ptr gv ep e prefix saved tail base ++
      [alloc_message_at gv; fold_right_sepcon (keyword_resources gv); line_span a 0 i; line_slack line a]).
    pose proof (@config_read_next_word Espec rest (line_address a i) ctx gv) as Next.
    rewrite tokenizer_sites_generated in Next. cbn [nth] in Next.
    eapply semax_Delta_subsumption in Next; [|exact tokenizer_in_token_loop].
    assert (Closed : closed_wrt_modvars next_word (LOCALx frame_locals (SEPx frame_cells))).
    { unfold next_word, tok_call, frame_locals, frame_cells, reader_locals, word_cells, line_fixed.
      cbn [app]. auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Closed Next) as NextFramed.
    eapply semax_pre_post; [| | | | |exact NextFramed].
    - rewrite <- frame_locals_and_resources.
      eapply derives_trans with (Q := (PROPx [] (LOCALx frame_locals
        (SEPx ([text_at rest (line_address a i); context_at ctx (line_address a i);
                delimiters_at (gv _whitespace)] ++ frame_cells))))%assert).
      + unfold frame_locals, frame_cells, reader_locals, word_cells, line_fixed. cbn [app]. entailer!.
      + apply LOCALx_shuffle_derives. unfold frame_locals, reader_locals, line_fixed. simpl. tauto.
    - cbn [RA_normal frame_ret_assert normal_ret_assert loop2_ret_assert].
      unfold token_finished. rewrite exp_sepcon1. Intros reply.
      rewrite <- frame_locals_and_resources. unfold frame_locals, frame_cells, reader_locals, word_cells, line_fixed.
      cbn [app]. Intros.
      unfold line_head. Exists i walked rest reply expected start.
      apply andp_right; [apply prop_right; auto |].
      unfold compare_normal, line_token_resources, line_frame, line_fixed.
      rewrite !exp_sepcon1. Exists accepted prefix saved tail e.
      rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app]. entailer!.
    - cbn [RA_break frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    - cbn [RA_continue frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    - intro v. cbn [RA_return frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  Qed.

  Local Lemma line_process_token {Espec : OracleKind} i walked skip raw more expected start :
    Zlength line + 1 <= id_size a < Ptrofs.modulus ->
    line_cursor i walked (span_input skip raw more) ->
    token_call (span_input skip raw more) (span_reply skip raw more) ->
    Forall is_word raw ->
    semax token_loop_context
      (compare_normal cfg ptr gv ep (previous ++ walked) base expected start *
       line_token_resources i (span_input skip raw more) (span_reply skip raw more) * line_frame i)%logic
      (Ssequence token_guard reader_word_body) (loop1_ret_assert line_next (normal_ret_assert line_result)).
  Proof.
    intros Fits Cursor Call Spacing.
    pose proof (line_token_fits _ _ _ Fits Cursor) as Room.
    pose proof (line_cursor_push _ _ _ _ _ Cursor Call) as Advanced.
    destruct Cursor as (Nonneg & Length & NoNul & Lex).
    assert (WordNul : ~ In Byte.zero (ConfigNumber.token_bytes raw)).
    { rewrite ConfigScan.zero_in_line_bytes. unfold span_input in NoNul.
      rewrite !in_app_iff in NoNul. tauto. }
    unfold line_token_resources, compare_normal at 1.
    rewrite word_span_layout, word_span_pointer, word_span_saved_cursor.
    rewrite !exp_sepcon1. Intros accepted prefix saved tail e.
    unfold line_frame, line_fixed. rewrite <- !frame_locals_and_resources.
    unfold reader_locals, word_cells. cbn [app]. Intros.
    assert (Prefix : prefix_matches accepted prefix) by assumption.
    assert (Pending : pending_fields prefix saved expected) by assumption.
    assert (Saved : well_saved saved) by assumption.
    assert (Extent : fields_extent saved tail) by assumption.
    assert (Tokens : accepted ++ pending_words saved = previous ++ walked) by assumption.
    destruct (reader_has_slot _ _ _ _ Pending Extent) as (old & tail' & ->).
    set (word := line_address a (i + Zlength skip)).
    set (width := selected_width prefix saved expected word raw).
    set (opened_at := choose_new (Zlength saved) start current).
    pose proof (@config_read_processes_token Espec cfg ptr gv ep base a i skip raw more ctx current
      accepted prefix saved old tail' expected start e Prefix Pending Saved Extent Spacing WordNul Nonneg Room) as Step.
    cbn zeta in Step. fold word width opened_at in Step.
    assert (Closed : closed_wrt_modvars (Ssequence token_guard reader_word_body) (line_frame i)).
    { unfold token_guard, reader_word_body. rewrite advance_block_generated. cbn [hd word_body].
      unfold ConfigReadOpen.open_record, ConfigReadOpen.check_width, ConfigReadRecords.select_width,
        ConfigReadOpen.bad_keyword_choice, capture_word, check_word, increment_count,
        ConfigReadCommit.record_handler, commit_record, ConfigReadClose.after_record_statement,
        ConfigReadClose.check_record, ConfigReadClose.accept_record, field_cleanup, line_frame, line_fixed.
      auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Closed Step) as StepFramed.
    eapply semax_pre_post; [| | | | |exact StepFramed].
    - unfold word_span_input, line_frame, line_fixed. rewrite <- !frame_locals_and_resources.
      unfold reader_locals, word_cells. cbn [app]. entailer!.
    - cbn [RA_normal frame_ret_assert loop1_ret_assert normal_ret_assert].
      rewrite Tokens, <- app_assoc.
      unfold compare_normal, next_span_input, line_frame, line_fixed. rewrite !exp_sepcon1.
      Intros accepted' prefix' saved' slots' e'.
      rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app]. Intros.
      set (next := i + span_advance skip raw more).
      unfold line_next. Exists next (walked ++ [string_of_list_ascii raw]) (span_tail more) width opened_at.
      apply andp_right; [apply prop_right; exact Advanced |].
      unfold compare_normal, line_frame, line_fixed. rewrite !exp_sepcon1.
      Exists accepted' prefix' saved' slots' e'. rewrite <- !frame_locals_and_resources.
      unfold reader_locals, word_cells. cbn [app]. entailer!.
      change (line_span a i (span_advance skip raw more) * line_span a 0 i |-- line_span a 0 next)%logic.
      rewrite sepcon_comm. change (line_span a i (span_advance skip raw more)) with
        (line_span a (0 + i) (span_advance skip raw more)).
      rewrite line_span_join; [apply derives_refl | lia | lia | |].
      + unfold span_advance. pose proof (Zlength_nonneg skip). pose proof (Zlength_nonneg raw).
        destruct more; lia.
      + rewrite word_span_length in Room. pose proof (Zlength_nonneg (span_tail more)). lia.
    - cbn [RA_break frame_ret_assert loop1_ret_assert normal_ret_assert].
      apply andp_left2, orp_right2. unfold line_failed.
      Exists i walked skip raw more accepted prefix saved old tail' expected start.
      apply andp_right; [apply prop_right | apply derives_refl].
      assert (Cursor : line_cursor i walked (span_input skip raw more)) by (unfold line_cursor; tauto).
      exact (conj Cursor (conj Call (conj Prefix (conj Pending (conj Saved (conj Extent Tokens)))))).
    - cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    - intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  Qed.

  Local Lemma line_end_of_tokens {Espec : OracleKind} i walked rest expected start :
    Zlength line + 1 <= id_size a < Ptrofs.modulus -> line_cursor i walked rest -> Forall is_space rest ->
    semax token_loop_context
      (compare_normal cfg ptr gv ep (previous ++ walked) base expected start *
       line_token_resources i rest NoToken * line_frame i)%logic
      (Ssequence token_guard reader_word_body) (loop1_ret_assert line_next (normal_ret_assert line_result)).
  Proof.
    intros Fits (Nonneg & Length & NoNul & Lex) Spaces.
    assert (Walked : Input.lex [] line = walked).
    { rewrite Lex, (token_call_lex _ _ (OnlySpaces _ Spaces)), app_nil_r. reflexivity. }
    unfold line_token_resources, compare_normal, line_frame, line_fixed at 1.
    cbn [token_storage returned_word]. rewrite !exp_sepcon1. Intros accepted prefix saved tail e.
    rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app]. Intros.
    set (saved_context := continuation rest (line_address a i) NoToken).
    set (frame_locals := reader_locals cfg ptr gv prefix (Zlength saved) expected start ++
      (temp _line_no (size_word current) :: line_fixed)).
    set (frame_cells := word_cells cfg ptr gv ep e prefix saved tail base ++
      [text_at rest (line_address a i); context_at ctx saved_context; alloc_message_at gv;
       fold_right_sepcon (keyword_resources gv); line_span a 0 i; line_slack line a;
       delimiters_at (gv _whitespace)]).
    assert (Closed : closed_wrt_modvars token_guard (LOCALx frame_locals (SEPx frame_cells))).
    { unfold token_guard, frame_locals, frame_cells, reader_locals, word_cells, line_fixed.
      cbn [app]. auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Closed (@word_guard_null Espec)) as Guard.
    eapply semax_seq with (Q := VST.msl.seplog.FF); [|apply semax_ff].
    eapply semax_pre_post; [| | | | |exact Guard].
    - rewrite <- frame_locals_and_resources. unfold frame_locals, frame_cells, reader_locals, word_cells, line_fixed.
      cbn [app]. entailer!.
    - cbn [RA_normal frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    - cbn [RA_break overridePost loop1_ret_assert normal_ret_assert frame_ret_assert].
      rewrite <- frame_locals_and_resources. unfold frame_locals, frame_cells. cbn [app].
      apply orp_right1. unfold line_done. rewrite Walked. Exists expected start saved_context.
      unfold compare_normal, line_fixed. rewrite !exp_sepcon1. Exists accepted prefix saved tail e.
      rewrite <- frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app]. entailer!.
      eapply derives_trans with (Q := (line_span a 0 i * (text_at rest (line_address a i) * line_slack line a))%logic).
      + cancel.
      + rewrite <- (line_cursor_closed line a i (Zlength rest) Nonneg (Zlength_nonneg rest) Length Fits).
        apply sepcon_derives; [apply derives_refl |].
        apply sepcon_derives; [apply text_forget | apply derives_refl].
    - cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    - intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  Qed.

  Theorem config_read_token_loop {Espec : OracleKind} :
    Zlength line + 1 <= id_size a < Ptrofs.modulus ->
    semax token_loop_context line_head (hd Sskip (find_token_loops (fn_body f_config_read)))
      (normal_ret_assert line_result).
  Proof.
    intro Fits. rewrite token_loop_generated. cbn [hd].
    eapply semax_loop with (Q' := line_next); [|apply line_next_rejoins].
    unfold line_head. Intros i walked rest reply expected start.
    apply semax_extract_prop. intros [Cursor Call].
    destruct Call as [space Space | skip raw Skip Raw Nonempty |skip raw sep rest Skip Raw Nonempty Sep].
    - now apply line_end_of_tokens.
    - rewrite <- (app_nil_r raw) in Cursor |- * at 1.
      exact (line_process_token i walked skip raw None expected start Fits Cursor
        (token_span_call _ _ None Skip Raw Nonempty I) Raw).
    - exact (line_process_token i walked skip raw (Some (sep, rest)) expected start Fits Cursor
        (token_span_call _ _ (Some (sep, rest)) Skip Raw Nonempty Sep) Raw).
  Qed.
  Definition line_pointer_frame linevar :=
    (LOCALx [lvar _line (tptr tuchar) linevar]
     (SEPx [data_at Tsh (tptr tuchar) (id_pointer a) linevar]))%assert.

  Definition line_input linevar expected start :=
    (compare_normal cfg ptr gv ep previous base expected start *
     LOCALx (temp _line_no (size_word current) :: line_fixed)
      (SEPx [line_window line a; context_at ctx Vundef; delimiters_at (gv _whitespace);
             alloc_message_at gv; fold_right_sepcon (keyword_resources gv)]) * line_pointer_frame linevar)%logic.

  Theorem config_read_line_words {Espec : OracleKind} linevar expected start :
    Zlength line + 1 <= id_size a < Ptrofs.modulus -> ~ In ConfigLex.nul line ->
    semax token_loop_context (line_input linevar expected start)
      (hd Sskip (find_line_words (fn_body f_config_read)))
      (normal_ret_assert (line_result * line_pointer_frame linevar)%logic).
  Proof.
    intros Fits NoNul. rewrite line_words_generated. cbn [hd].
    eapply semax_seq with (Q := (line_head * line_pointer_frame linevar)%logic).
    - unfold line_input, compare_normal, line_pointer_frame, line_fixed.
      rewrite !exp_sepcon1. Intros accepted prefix saved slots e.
      rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app]. Intros.
      set (frame_locals := reader_locals cfg ptr gv prefix (Zlength saved) expected start ++
        (temp _line_no (size_word current) :: line_fixed ++ [lvar _line (tptr tuchar) linevar])).
      set (frame_cells := word_cells cfg ptr gv ep e prefix saved slots base ++
        [alloc_message_at gv; fold_right_sepcon (keyword_resources gv); line_slack line a]).
      pose proof (@config_read_first_word Espec line (id_pointer a) ctx linevar gv) as First.
      rewrite tokenizer_sites_generated in First. cbn [hd] in First.
      eapply semax_Delta_subsumption in First; [|exact tokenizer_in_token_loop].
      assert (Closed : closed_wrt_modvars first_word (LOCALx frame_locals (SEPx frame_cells))).
      { unfold first_word, tok_call, frame_locals, frame_cells, reader_locals, word_cells, line_fixed.
        cbn [app]. auto 50 with closed. }
      pose proof (semax_frame _ _ _ _ _ Closed First) as FirstFramed.
      eapply semax_pre_post; [| | | | |exact FirstFramed].
      + rewrite <- frame_locals_and_resources.
        eapply derives_trans with (Q := (PROPx [] (LOCALx frame_locals
          (SEPx ([text_at line (id_pointer a); context_at ctx Vundef; delimiters_at (gv _whitespace);
                  data_at Tsh (tptr tuchar) (id_pointer a) linevar] ++ frame_cells))))%assert).
        * unfold frame_locals, frame_cells, reader_locals, word_cells, line_fixed. cbn [app].
          rewrite (getline_payload_for_tokenizer line a NoNul). entailer!.
        * apply LOCALx_shuffle_derives. unfold frame_locals, reader_locals, line_fixed. simpl. tauto.
      + cbn [RA_normal frame_ret_assert overridePost normal_ret_assert].
        unfold token_finished. rewrite exp_sepcon1. Intros reply.
        rewrite <- frame_locals_and_resources. unfold frame_locals, frame_cells, reader_locals, word_cells, line_fixed.
        cbn [app]. Intros.
        unfold line_head. rewrite !exp_sepcon1.
        Exists 0 (@nil string) line reply expected start.
        assert (Cursor : line_cursor 0 [] line) by
          (unfold line_cursor; split; [lia | split; [lia | split; [exact NoNul | reflexivity]]]).
        rewrite prop_true_andp by (split; assumption).
        unfold compare_normal, line_token_resources, line_frame, line_fixed, line_pointer_frame.
        rewrite !exp_sepcon1. Exists accepted prefix saved slots e.
        rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells.
        cbn [app]. rewrite app_nil_r, line_address_start.
        assert (Empty : line_span a 0 0 = emp) by (unfold line_span, line_address; apply memory_block_zero_Vptr).
        rewrite Empty. entailer!.
      + cbn [RA_break frame_ret_assert overridePost normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
      + cbn [RA_continue frame_ret_assert overridePost normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
      + intro v. cbn [RA_return frame_ret_assert overridePost normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    - pose proof (@config_read_token_loop Espec Fits) as Loop.
      assert (Closed : closed_wrt_modvars (hd Sskip (find_token_loops (fn_body f_config_read))) (line_pointer_frame linevar)).
      { rewrite token_loop_generated. cbn [hd]. unfold token_guard, reader_word_body. rewrite advance_block_generated.
        cbn [hd word_body]. unfold open_record, check_width, select_width, bad_keyword_choice, capture_word, check_word,
          increment_count, record_handler, commit_record, after_record_statement, check_record, accept_record,
          field_cleanup, next_word, tok_call, line_pointer_frame. auto 50 with closed. }
      pose proof (semax_frame _ _ _ _ _ Closed Loop) as LoopFramed.
      eapply semax_pre_post; [| | | | |exact LoopFramed].
      + apply andp_left2, derives_refl.
      + apply andp_left2, derives_refl.
      + cbn [RA_break frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
      + cbn [RA_continue frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
      + intro v. cbn [RA_return frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  Qed.
End Line.
