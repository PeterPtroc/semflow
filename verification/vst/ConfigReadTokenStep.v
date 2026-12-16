From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigReadAssembly
  ConfigReadPrefix ConfigReadClose ConfigReadCommit ConfigReadOpen ConfigReadRecords ConfigReadWord ConfigReadAdvance ConfigReadInvariant ConfigReadState
  ConfigReadWordStep ConfigReadFeed ConfigReadSave ConfigTokenizer ConfigTokenWindow.
From SemFlow Require ConfigWords ConfigNumber ConfigTask ConfigId DecimalPrefix.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Definition token_guard := Sifthenelse
  (Ebinop Cop.One (Etempvar _word (tptr tuchar)) (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint) Sskip Sbreak.

Fixpoint find_token_loops (s : statement) : list statement :=
  match s with
  | Sloop (Ssequence (Sifthenelse (Ebinop Cop.One (Etempvar id _) _ _) Sskip Sbreak) _) _ =>
      if Pos.eqb id _word then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_token_loops p ++ find_token_loops q
  | _ => []
  end.

Theorem token_loop_generated : find_token_loops (fn_body f_config_read) =
  [Sloop (Ssequence token_guard reader_word_body) next_word].
Proof. reflexivity. Qed.

Definition token_loop_specs := advance_specs ++ tokenizer_environment.
Definition token_loop_context := func_tycontext f_config_read ConfigWords.Vprog token_loop_specs nil.

Lemma token_loop_names : list_norepet (map fst ConfigWords.Vprog ++ map fst token_loop_specs).
Proof. apply ids_distinct_norepet. vm_compute. reflexivity. Qed.

Lemma advance_in_token_loop : tycontext_sub advance_context token_loop_context.
Proof.
  unfold advance_context, token_loop_context, token_loop_specs.
  apply tycontext_sub_Gprog_app1; [|exact token_loop_names].
  repeat (constructor; [vm_compute; intuition congruence |]); constructor.
Qed.

Lemma tokenizer_in_token_loop : tycontext_sub tokenizer_context token_loop_context.
Proof.
  unfold tokenizer_context, token_loop_context, token_loop_specs.
  apply tycontext_sub_Gprog_app2; [|exact token_loop_names].
  repeat (constructor; [vm_compute; intuition congruence |]); constructor.
Qed.

Definition at_word sh word raw :=
  (PROP () LOCAL (temp _word word) SEP (cstring sh (ConfigNumber.token_bytes raw) word))%assert.

Lemma word_guard_nonnull {Espec : OracleKind} a i raw :
  semax token_loop_context (at_word Tsh (line_address a i) raw) token_guard
    (normal_ret_assert (at_word Tsh (line_address a i) raw)).
Proof.
  unfold at_word, token_guard, token_loop_context, token_loop_specs.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_if.
  - entailer!. change (Int.signed Int.zero) with 0.
    change (denote_tc_test_eq (line_address a i) (Vlong (Int64.repr 0))) with
      ((!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer (line_address a i))%logic).
    apply andp_right; [apply prop_right; reflexivity |].
    apply valid_pointer_weak', cstring_valid_pointer, readable_nonidentity, readable_share_top.
  - forward. entailer!.
  - discriminate.
Qed.

Lemma word_guard_null {Espec : OracleKind} :
  semax token_loop_context (PROP () LOCAL (temp _word nullval) SEP ()) token_guard
    {| RA_normal := VST.msl.seplog.FF; RA_break := PROP () LOCAL (temp _word nullval) SEP ();
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  unfold token_guard, token_loop_context, token_loop_specs.
  simplify_func_tycontext. abbreviate_semax. Intros. forward_if.
  - discriminate.
  - forward. entailer!.
Qed.

(* This frame contains the line segments the reader must keep live while it
   processes the current token. The C body touches only the token itself. *)
Definition suffix_cells a i skip (raw : list ascii) (more : option (ascii * list ascii)) :=
  bytes_at skip (line_address a i) ::
  match more with
  | None => []
  | Some (_, rest) => [text_at rest (line_address a (i + Zlength skip + (Zlength raw + 1)))]
  end.

Lemma pack_word_span a i skip raw more :
  word_span a i skip raw more =
  (text_at raw (line_address a (i + Zlength skip)) * fold_right_sepcon (suffix_cells a i skip raw more))%logic.
Proof. destruct more as [[sep tail] |]; cbn [word_span suffix_cells fold_right_sepcon]; apply pred_ext; cancel. Qed.

Definition word_span_input a i skip raw more ctx gv current :=
  (LOCALx [temp _word (line_address a (i + Zlength skip)); temp _line_no (size_word current)]
   (SEPx [word_span a i skip raw more;
          context_at ctx (line_address a (i + span_advance skip raw more));
          alloc_message_at gv; fold_right_sepcon (keyword_resources gv)]))%assert.

Definition next_span_input a i skip raw more ctx gv current :=
  (LOCALx [temp _line_no (size_word current)]
   (SEPx [line_span a i (span_advance skip raw more);
          text_at (span_tail more) (line_address a (i + span_advance skip raw more));
          context_at ctx (line_address a (i + span_advance skip raw more));
          alloc_message_at gv; fold_right_sepcon (keyword_resources gv)]))%assert.

Definition failed_word_frame a i skip raw more ctx : environ -> mpred :=
  (LOCALx [] (SEPx [fold_right_sepcon (suffix_cells a i skip raw more);
                    context_at ctx (line_address a (i + span_advance skip raw more))]))%assert.

Theorem config_read_processes_token {Espec : OracleKind} cfg ptr gv ep base a i skip raw more ctx current
    accepted prefix saved old tail expected start e :
  prefix_matches accepted prefix -> pending_fields prefix saved expected -> well_saved saved ->
  fields_extent saved (old :: tail) -> DecimalPrefix.token_has_no_space raw ->
  ~ In Byte.zero (ConfigNumber.token_bytes raw) -> 0 <= i ->
  i + Zlength (span_input skip raw more) + 1 < Ptrofs.modulus ->
  let word := line_address a (i + Zlength skip) in
  let width := selected_width prefix saved expected word raw in
  let opened_at := choose_new (Zlength saved) start current in
  let tokens := (accepted ++ pending_words saved) ++ [string_of_list_ascii raw] in
  semax token_loop_context
    ((PROPx [] (LOCALx (reader_locals cfg ptr gv prefix (Zlength saved) expected start)
       (SEPx (word_cells cfg ptr gv ep e prefix saved (old :: tail) base)))) *
     word_span_input a i skip raw more ctx gv current)%logic
    (Ssequence token_guard reader_word_body)
    {| RA_normal := (compare_normal cfg ptr gv ep tokens base width opened_at *
                      next_span_input a i skip raw more ctx gv current)%logic;
       RA_break := (word_failure Tsh cfg ptr gv ep accepted prefix saved old tail base expected start current word raw *
                    failed_word_frame a i skip raw more ctx)%logic;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  intros Prefix Pending Saved Slots Spacing NoNul Start Fits. cbn zeta.
  set (word := line_address a (i + Zlength skip)).
  set (width := selected_width prefix saved expected word raw).
  set (opened_at := choose_new (Zlength saved) start current).
  pose proof (@word_guard_nonnull Espec a (i + Zlength skip) raw) as Guard. fold word in Guard.
  pose proof (@config_read_consumes_word Espec Tsh cfg ptr gv ep e accepted prefix saved old tail base
    expected start current word raw readable_share_top Prefix Pending Saved Slots Spacing) as Step.
  cbn zeta in Step. eapply semax_Delta_subsumption in Step; [|exact advance_in_token_loop].
  fold width opened_at in Step.
  assert (Closed : closed_wrt_modvars reader_word_body (failed_word_frame a i skip raw more ctx)).
  { unfold reader_word_body. rewrite advance_block_generated. cbn [hd word_body].
    unfold open_record, check_width, select_width, bad_keyword_choice, capture_word, check_word, increment_count,
      record_handler, commit_record, after_record_statement, check_record, accept_record, field_cleanup, failed_word_frame.
    auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Closed Step) as Framed.
  set (GuardFrame :=
    (LOCALx (reader_locals cfg ptr gv prefix (Zlength saved) expected start ++ [temp _line_no (size_word current)])
      (SEPx (word_cells cfg ptr gv ep e prefix saved (old :: tail) base ++
             alloc_message_at gv :: fold_right_sepcon (keyword_resources gv) ::
             [fold_right_sepcon (suffix_cells a i skip raw more);
              context_at ctx (line_address a (i + span_advance skip raw more))])))%assert).
  assert (ClosedGuard : closed_wrt_modvars token_guard GuardFrame).
  { unfold token_guard, GuardFrame, reader_locals, word_cells. cbn [app]. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ ClosedGuard Guard) as GuardFramed.
  eapply semax_seq with (Q := (at_word Tsh word raw * GuardFrame)%logic).
  - eapply semax_pre_post; [| | | | |].
    6: exact GuardFramed.
    + unfold at_word, GuardFrame, word_span_input.
      rewrite pack_word_span. fold word. unfold text_at, ConfigId.text_at.
      rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app]. entailer!.
    + apply andp_left2, derives_refl.
    + cbn [RA_break frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_continue frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - eapply semax_pre_post; [| | | | |exact Framed].
    + unfold at_word, GuardFrame, advance_frame, failed_word_frame.
      rewrite <- !frame_locals_and_resources.
      unfold advance_resources, save_resources, reader_locals, word_cells, preparing, after_open_locals, saved_slots, keyword_resources.
      cbn [app]. entailer!.
    + cbn [RA_normal frame_ret_assert].
      unfold compare_normal, word_frame, failed_word_frame, next_span_input.
      rewrite !exp_sepcon1. Intros a' p' s' t' errno.
      Exists a' p' s' t' errno. rewrite <- !frame_locals_and_resources.
      unfold reader_locals, word_cells. cbn [app]. entailer!.
      * now rewrite <- app_assoc.
      * set (cursor := line_address a (i + span_advance skip raw more)).
        eapply derives_trans with (Q := (word_span a i skip raw more * context_at ctx cursor *
                                         fold_right_sepcon (keyword_resources gv))%logic).
        -- rewrite pack_word_span, fold_right_sepcon_app. cbn [fold_right_sepcon].
           unfold text_at, ConfigId.text_at. fold word cursor. cancel.
        -- do 2 (apply sepcon_derives; [|apply derives_refl]).
           apply word_span_next; [exact NoNul | exact Start | rewrite word_span_length in Fits; lia].
    + cbn [RA_break frame_ret_assert]. apply andp_left2, derives_refl.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
