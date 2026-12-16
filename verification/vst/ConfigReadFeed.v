From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigDispatch ConfigReadStart ConfigReadFields
  ConfigReadPrefix ConfigReadAssembly ConfigReadWord ConfigReadSave ConfigReadOpen ConfigReadAdvance
  ConfigReadInvariant ConfigReadState ConfigReadWordStep ConfigReadRecords ConfigReadClose ConfigReadCommit.
From SemFlow Require ConfigWords ConfigNumber ConfigTask ConfigInitRefinement DecimalPrefix.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Definition word_body x :=
  let '(opening, copy, guard, inc, finish) := x in
  Ssequence opening (Ssequence copy (Ssequence guard (Ssequence inc finish))).

Definition reader_word_body :=
  word_body (hd (Sskip, Sskip, Sskip, Sskip, Sskip) (find_advance_block (fn_body f_config_read))).

Definition advance_frame cfg ptr gv word prefix current :=
  (LOCALx [temp _config cfg; lvar _fields field_array ptr; gvars gv; temp _word word;
           temp _line_no (size_word current); temp _has_config (Val.of_bool (configured prefix))]
   (SEPx [fold_right_sepcon (phase_cells cfg gv prefix)]))%assert.

Definition word_frame sh word raw gv current :=
  (LOCALx [temp _word word; temp _line_no (size_word current)]
   (SEPx ([cstring sh (ConfigNumber.token_bytes raw) word; alloc_message_at gv] ++ keyword_resources gv)))%assert.

Lemma phase_ledger_push prefix base saved a raw :
  heap_ids (phase_ledger prefix base saved ++ [a]) =
  heap_ids (phase_ledger prefix base (saved ++ [saved_field a raw])).
Proof.
  unfold phase_ledger. rewrite map_app. cbn [map storage].
  apply heap_ids_permutation. rewrite <- !app_assoc.
  apply Permutation_app_head, Permutation_app_head, Permutation_app_comm.
Qed.

Lemma fields_extent_push saved old tail a raw : fields_extent saved (old :: tail) ->
  fields_extent (saved ++ [saved_field a raw]) tail.
Proof.
  unfold fields_extent, field_slots. rewrite !Zlength_app, !Zlength_map, Zlength_app, !Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma saved_field_word_width prefix a raw word :
  grammar_width prefix (saved_word (saved_field a raw)) = grammar_width prefix (ConfigTask.word word raw).
Proof. reflexivity. Qed.

Lemma well_saved_push saved a raw :
  well_saved saved -> saved_extent (saved_field a raw) -> DecimalPrefix.token_has_no_space raw ->
  well_saved (saved ++ [saved_field a raw]).
Proof.
  intros [Size Space] SizeA SpaceA. unfold well_saved. rewrite map_app. cbn [map].
  split; apply Forall_app; split; auto; constructor; auto; constructor.
Qed.

Lemma pending_words_push saved a raw word :
  pending_words (saved ++ [saved_field a raw]) = pending_words saved ++ [ConfigInitRefinement.spelling (ConfigTask.word word raw)].
Proof. unfold pending_words. now rewrite map_app. Qed.

Definition word_exit cfg ptr gv ep accepted prefix saved tail base word raw start sh current :=
  (compare_break cfg ptr gv ep accepted prefix saved tail base start * word_frame sh word raw gv current)%logic.

Definition word_failure sh cfg ptr gv ep accepted prefix saved old tail base expected start current word raw :=
  let width := selected_width prefix saved expected word raw in
  let opened_at := choose_new (Zlength saved) start current in
  let ledger := phase_ledger prefix base saved in
  orp
    (advance_break sh ptr word raw prefix saved width opened_at old ledger tail gv ep *
     advance_frame cfg ptr gv word prefix current)%logic
    (exp (fun a : IdAllocation =>
       let filled := saved ++ [saved_field a raw] in
       (!! (well_saved filled /\ fields_extent filled tail) &&
        word_exit cfg ptr gv ep accepted prefix filled tail base word raw opened_at sh current)%logic)).

(* One iteration after strtok_r returns a nonnull word. A short sequence of
   fields carries forward its storage. A complete record either consumes
   those fields or returns their ownership for the final cleanup. *)
Theorem config_read_consumes_word {Espec : OracleKind} sh cfg ptr gv ep err accepted prefix
    saved old tail base expected start current word raw :
  let width := selected_width prefix saved expected word raw in
  let opened_at := choose_new (Zlength saved) start current in
  let ledger := phase_ledger prefix base saved in
  readable_share sh -> prefix_matches accepted prefix -> pending_fields prefix saved expected ->
  well_saved saved -> fields_extent saved (old :: tail) -> DecimalPrefix.token_has_no_space raw ->
  semax advance_context
    ((PROPx [] (LOCALx (preparing ptr word (Zlength saved) gv expected start prefix current)
      (SEPx (advance_resources sh word raw ptr saved (field_slots (map storage saved) (old :: tail)) ledger gv ep err)))) *
      advance_frame cfg ptr gv word prefix current)%logic reader_word_body
    {| RA_normal := (compare_normal cfg ptr gv ep
          (accepted ++ pending_words saved ++ [ConfigInitRefinement.spelling (ConfigTask.word word raw)]) base width opened_at *
          word_frame sh word raw gv current)%logic;
       RA_break := word_failure sh cfg ptr gv ep accepted prefix saved old tail base expected start current word raw;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. unfold word_failure. intros Read Prefix Pending Saved Slots Spacing.
  set (ledger := phase_ledger prefix base saved).
  set (width := selected_width prefix saved expected word raw).
  set (opened_at := choose_new (Zlength saved) start current).
  pose proof (@config_read_opens_and_saves Espec sh ptr word raw prefix saved old tail ledger gv ep err expected start current
    Read Pending Slots) as Advance. cbn zeta in Advance.
  assert (ClosedAdvance : closed_wrt_modvars (advance_block (hd (Sskip, Sskip, Sskip, Sskip, Sskip)
            (find_advance_block (fn_body f_config_read)))) (advance_frame cfg ptr gv word prefix current)).
  { rewrite advance_block_generated. cbn [hd advance_block save_word_statement].
    unfold open_record, check_width, select_width, bad_keyword_choice, capture_word, check_word, increment_count,
      advance_frame. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ ClosedAdvance Advance) as AdvanceFramed.
  assert (ClosedWord : closed_wrt_modvars (finish_guard (hd (Sskip, Sskip, Sskip, Sskip, Sskip)
            (find_advance_block (fn_body f_config_read)))) (word_frame sh word raw gv current)).
  { rewrite record_handler_generated. unfold record_handler, commit_record, after_record_statement, check_record,
      accept_record, field_cleanup, word_frame. auto 50 with closed. }
  unfold reader_word_body. rewrite advance_block_generated. cbn [hd word_body].
  do 3 rewrite seq_assoc.
  eapply semax_seq with (Q := (advance_normal sh ptr word raw saved width opened_at ledger tail gv ep *
      advance_frame cfg ptr gv word prefix current)%logic).
  - eapply semax_pre_post; [| | | | |repeat rewrite <- seq_assoc; exact AdvanceFramed].
    + apply andp_left2, derives_refl.
    + apply andp_left2, derives_refl.
    + cbn [RA_break frame_ret_assert overridePost]. apply andp_left2, orp_right1, derives_refl.
    + cbn [RA_continue frame_ret_assert overridePost]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert overridePost]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - change (Ssequence commit_record after_record_statement) with record_handler.
    rewrite <- record_handler_generated.
    unfold advance_normal, advance_frame. rewrite !exp_sepcon1. Intros a e.
    rewrite <- frame_locals_and_resources. Intros.
    set (filled := saved ++ [saved_field a raw]).
    assert (Count : Zlength filled = Zlength saved + 1)
      by (unfold filled; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    rename H into Positive. rename H0 into Duplicate.
    pose proof (pending_field_push prefix saved (saved_field a raw) expected (base ++ map storage filled)
      Pending) as Grow.
    cbn zeta in Grow. rewrite (saved_field_word_width prefix a raw word) in Grow. fold width filled in Grow.
    destruct (Grow Positive) as ((Under & Width) & Short & Full).
    assert (Saved' : well_saved filled) by (apply well_saved_push; [exact Saved | exact (proj1 Duplicate) | exact Spacing]).
    assert (Slots' : fields_extent filled tail) by (exact (fields_extent_push saved old tail a raw Slots)).
    assert (Bounds : 0 < Zlength filled <= width).
    { split; [rewrite Count; pose proof (Zlength_nonneg saved); lia | exact Under]. }
    pose proof (@config_read_dispatches_filled_fields Espec cfg ptr gv ep e accepted prefix filled tail base width opened_at
      Prefix Bounds Width Saved' Slots' Short Full) as Commit.
    cbn zeta in Commit.
    pose proof (semax_frame _ _ _ _ _ ClosedWord Commit) as CommitFramed.
    rewrite <- (pending_words_push saved a raw word). fold filled.
    eapply semax_pre_post; [| | | | |exact CommitFramed].
    + unfold compare_ready, reader_locals, word_cells, word_frame.
      rewrite <- frame_locals_and_resources.
      unfold advance_resources, save_resources, saved_slots. fold filled.
      cbn [app]. rewrite Count. unfold ledger. rewrite (phase_ledger_push prefix base saved a raw).
      entailer!.
      rewrite fold_right_sepcon_app. cbn [fold_right_sepcon]. cancel. apply derives_refl.
    + cbn [RA_normal frame_ret_assert]. apply andp_left2, derives_refl.
    + cbn [RA_break frame_ret_assert]. apply andp_left2, orp_right2. Exists a.
      apply andp_right; [apply prop_right; auto | apply derives_refl].
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
