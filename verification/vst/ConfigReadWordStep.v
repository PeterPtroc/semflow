From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigDispatch ConfigReadStart ConfigReadFields ConfigReadRecords
  ConfigReadPrefix ConfigReadAssembly ConfigReadClose ConfigReadAdvance ConfigReadInvariant ConfigReadCommit ConfigReadState.
From SemFlow Require ConfigWords ConfigNumber ConfigTask ConfigInitRefinement DecimalPrefix Input.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Definition word_cells cfg ptr gv ep e prefix saved tail base :=
  [saved_slots ptr saved tail; ConfigNumber.errno_at ep e; saved_texts saved;
   fold_right_sepcon (phase_cells cfg gv prefix); heap_ids (phase_ledger prefix base saved)].

Definition reader_locals cfg ptr gv prefix count expected start :=
  [lvar _fields field_array ptr; temp _config cfg; gvars gv;
   temp _expected (size_word expected); temp _start_line (size_word start);
   temp _has_config (Val.of_bool (configured prefix)); temp _count (size_word count); temp _error nullval].

Definition well_saved saved := Forall saved_extent saved /\ Forall no_space (map saved_word saved).
Definition fields_extent saved tail := Zlength (field_slots (map storage saved) tail) = 6.

Definition compare_ready cfg ptr gv ep err prefix saved tail base expected start :=
  (PROP ()
   (LOCALx (temp _t'13 (size_word (Zlength saved)) :: reader_locals cfg ptr gv prefix (Zlength saved) expected start)
    (SEPx (word_cells cfg ptr gv ep err prefix saved tail base))))%assert.

Definition compare_normal cfg ptr gv ep tokens base expected start :=
  (EX accepted : list string, EX prefix : ReaderPrefix, EX saved : list SavedField, EX tail : list val, EX e : int,
    PROP (prefix_matches accepted prefix; pending_fields prefix saved expected; well_saved saved;
          fields_extent saved tail; accepted ++ pending_words saved = tokens)
    (LOCALx (reader_locals cfg ptr gv prefix (Zlength saved) expected start)
     (SEPx (word_cells cfg ptr gv ep e prefix saved tail base))))%assert.

Definition compare_break cfg ptr gv ep accepted prefix saved tail base start :=
  (EX req : RecordRequest, EX reply : RecordReply, EX e : int,
    PROP (reader_request prefix req; words req = map saved_word saved;
          record_reply_ok req reply; reply_refines_prefix accepted prefix req reply;
          record_report gv reply <> None; rejects_record reply)
    LOCAL (temp _error (record_result gv reply); temp _count (size_word (Zlength saved));
           lvar _fields field_array ptr; temp _config cfg; gvars gv; temp _start_line (size_word start))
    SEP (saved_slots ptr saved tail; ConfigNumber.errno_at ep e; owned (map storage saved);
         fold_right_sepcon (setup_rejected_cells cfg prefix reply ++ parser_literals gv);
         heap_ids (phase_ledger prefix base saved)))%assert.

Lemma record_words_as_saved req saved : words req = map saved_word saved -> record_words req = pending_words saved.
Proof. unfold record_words, pending_words. intro Words. now rewrite Words, map_map. Qed.

Lemma native_count_test n expected : 0 < n <= expected -> expected <= 6 ->
  Int64.eq (Int64.repr n) (Int64.repr expected) = Z.eqb n expected.
Proof.
  intros Count Limit.
  pose proof (count_commit_test (n - 1) expected ltac:(lia)) as Test.
  replace (n - 1 + 1) with n in Test by lia.
  change (bool2val (Int64.eq (Int64.repr n) (Int64.repr expected)) = Val.of_bool (Z.eqb n expected)) in Test.
  destruct (Int64.eq (Int64.repr n) (Int64.repr expected)), (Z.eqb n expected);
    try reflexivity; vm_compute in Test; discriminate.
Qed.

Lemma phase_ledger_empty prefix base : phase_ledger prefix base [] = base ++ phase_ids prefix.
Proof. unfold phase_ledger. cbn [map]. now rewrite app_nil_r. Qed.

(* This is the production comparison on the count just stored, followed
   by the complete record call and successful release. On the noncommit
   branch the same pending fields will be available to the next word. *)
Theorem config_read_dispatches_filled_fields {Espec : OracleKind} cfg ptr gv ep old accepted prefix
    saved tail base expected start :
  let count := Zlength saved in
  prefix_matches accepted prefix -> 0 < count <= expected -> expected <= 6 ->
  well_saved saved -> fields_extent saved tail ->
  (count < expected -> pending_fields prefix saved expected) ->
  (count = expected -> exists req, reader_request prefix req /\ words req = map saved_word saved /\
      expected = width req /\ task_other_matches req (base ++ map storage saved)) ->
  semax advance_context (compare_ready cfg ptr gv ep old prefix saved tail base expected start)
    (finish_guard (hd (Sskip, Sskip, Sskip, Sskip, Sskip) (find_advance_block (fn_body f_config_read))))
    {| RA_normal := compare_normal cfg ptr gv ep (accepted ++ pending_words saved) base expected start;
       RA_break := compare_break cfg ptr gv ep accepted prefix saved tail base start;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. intros Prefix Bounds Limit [Sizes Spacing] Extent Pending Dispatch.
  rewrite record_handler_generated. unfold compare_ready, reader_locals, word_cells, count_expr, size_word.
  unfold advance_context. simplify_func_tycontext. abbreviate_semax. Intros.
  pose proof (native_count_test _ _ Bounds Limit) as Test.
  forward_if.
  - assert (Zlength saved = expected) as Full
      by (apply Z.eqb_eq; rewrite <- Test; assumption).
    destruct (Dispatch Full) as (req & Request & Words & Width & Ledger).
    assert (Tail : Zlength tail = 6 - width req).
    { unfold fields_extent, field_slots in Extent. rewrite Zlength_app, !Zlength_map in Extent. lia. }
    pose proof (@config_read_commits_and_handles_result Espec cfg ptr gv ep old accepted prefix req saved tail
      (dispatch_base prefix req base) Tail Words Prefix Request ltac:(now rewrite Words) Sizes
      ltac:(destruct req; try exact I; exact Ledger)) as Handler.
    set (Qf := [lvar _fields field_array ptr; temp _config cfg; gvars gv;
                 temp _expected (size_word expected); temp _start_line (size_word start)]).
    set (Rf := record_frame cfg gv prefix req).
    assert (Closed : closed_wrt_modvars record_handler (LOCALx Qf (SEPx Rf)))
      by (unfold record_handler, commit_record, after_record_statement, check_record, accept_record, field_cleanup, Qf;
          auto 50 with closed).
    pose proof (semax_frame _ _ _ _ _ Closed Handler) as HandlerFramed.
    subst POSTCONDITION. eapply semax_pre_post; [| | | | |exact HandlerFramed].
    + unfold handler_pre in *. rewrite <- frame_locals_and_resources.
      unfold Qf, Rf, size_word. repeat (progress cbn [app] || rewrite <- app_assoc).
      rewrite Width. rewrite (request_array saved req tail ptr Words).
      entailer!.
      eapply derives_trans with (Q := (ConfigNumber.errno_at ep old * saved_texts saved *
        fold_right_sepcon (phase_cells cfg gv prefix) * heap_ids (phase_ledger prefix base saved))%logic).
      * cancel.
      * rewrite sepcon_assoc, (record_partition_from_phase cfg gv prefix req base saved Request Ledger).
        repeat (progress cbn [fold_right_sepcon] || rewrite fold_right_sepcon_app).
        rewrite (request_string_resources saved req Words). cancel.
    + cbn [RA_normal frame_ret_assert]. unfold handler_normal, compare_normal.
      rewrite !exp_sepcon1. Intros reply e. rewrite <- frame_locals_and_resources.
      unfold Qf, Rf, reader_locals, word_cells. cbn [app]. Intros.
      assert (record_reply_ok req reply) as Reply by assumption.
      destruct (successful_dispatch_updates_phase gv accepted prefix req reply Request Reply ltac:(assumption) ltac:(assumption))
        as (next & Next & Configured & Refines).
      destruct (record_partition_after_success cfg gv prefix req reply next base Request Reply Next) as [Cells Heap].
      Exists (accepted ++ record_words req) next (@nil SavedField) (field_slots (map storage saved) tail) e.
      rewrite (record_words_as_saved req saved Words), phase_ledger_empty, Configured, <- Heap.
      rewrite <- Cells, !fold_right_sepcon_app.
      unfold saved_slots. cbn [map field_slots saved_texts fold_right_sepcon pending_words pending_fields].
      rewrite Zlength_nil, app_nil_r. entailer!.
      split.
      * now rewrite <- (record_words_as_saved req saved Words).
      * unfold well_saved. split; constructor.
    + cbn [RA_break frame_ret_assert]. unfold handler_break, compare_break.
      rewrite !exp_sepcon1. Intros reply e. rewrite <- frame_locals_and_resources.
      unfold Qf, Rf. cbn [app]. Intros.
      assert (record_reply_ok req reply) as Reply by assumption.
      destruct (record_partition_after_rejection cfg gv prefix req reply base saved Request Reply ltac:(assumption)) as
        (Rejected & Cells & Ledger').
      Exists req reply e. rewrite <- Cells, !fold_right_sepcon_app, <- Ledger'.
      entailer!.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro u. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - assert (Zlength saved < expected) as Short by
      (assert (Zlength saved <> expected) by (intro Eq; apply H; now rewrite Eq); lia).
    forward. unfold compare_normal, reader_locals, word_cells. Exists accepted prefix saved tail old. entailer!.
    unfold well_saved. tauto.
Qed.
