From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigLineInput ConfigReadEOF ConfigReadLoop ConfigReadExit
  ConfigReadPrefix ConfigReadReject ConfigReadInvariant ConfigReadAssembly ConfigReadAdvance ConfigGetline ConfigDispatch.
From SemFlow Require ConfigInitRefinement ConfigLex ConfigTask Input InputPrefix.
Local Close Scope string_scope.

Local Lemma coherent_input_has_normal_reading remaining eof :
  (eof = true -> remaining = []) ->
  exists lines, normal_file_reads (input_stream remaining eof false) lines.
Proof.
  revert eof. induction remaining using (well_founded_induction_type (well_founded_ltof _ (@List.length ascii))).
  intros eof Coherent. destruct (normal_read_exists remaining eof Coherent) as ([line |] & after & Read).
  - assert (Decreases : ltof (list ascii) (@List.length ascii) (unread after) remaining).
    { unfold ltof. exact (nonempty_normal_read_decreases _ _ _ Read). }
    assert (Clean : has_error after = false) by (destruct Read; reflexivity).
    assert (EOF : at_eof after = true -> unread after = []) by (destruct Read; simpl; congruence).
    destruct (H _ Decreases (at_eof after) EOF) as [lines Rest].
    exists (line :: lines). eapply FileReadLine; [exact Read |].
    destruct after as [rest eof' error]; cbn in Clean, Rest. now subst error.
  - exists []. exact (FileReadEnd _ _ Read).
Qed.

Local Lemma clean_positive_read before bytes state status :
  getline_effect before (Some bytes) state status -> has_error state = false ->
  normal_read before (Some bytes) state.
Proof. intros Read Clean. inversion Read; subst; auto; discriminate. Qed.

Local Lemma complete_reading_after_line initial before lines bytes after :
  reader_history initial before lines -> normal_read before (Some bytes) after ->
  exists tail, normal_file_reads initial (lines ++ bytes :: tail).
Proof.
  intros History Chunk.
  assert (Clean : has_error after = false) by (destruct Chunk; reflexivity).
  assert (EOF : at_eof after = true -> unread after = []) by (destruct Chunk; simpl; congruence).
  destruct (coherent_input_has_normal_reading (unread after) (at_eof after) EOF) as [tail Rest].
  exists tail. apply (history_adds_normal_prefix _ _ _ History).
  eapply FileReadLine; [exact Chunk |]. destruct after as [rest eof' error]; cbn in Clean, Rest. now subst error.
Qed.

Local Lemma legal_next_has_full_width accepted phase conf records kw tail :
  prefix_matches accepted phase -> Input.input_tokens (accepted ++ kw :: tail) conf records ->
  (0 < InputPrefix.keyword_width (configured phase) kw <= List.length (kw :: tail))%nat.
Proof.
  intros Prefix Whole. destruct phase as [|c history actors entries].
  - cbn [prefix_matches] in Prefix. subst accepted.
    destruct (InputPrefix.legal_header_width _ _ _ Whole) as (keyword & payload & suffix & At & Width).
    injection At as <- ->. cbn [configured List.length]. rewrite Width, app_length. lia.
  - destruct (InputPrefix.configured_prefix_split _ _ _ _ _ _ (proj1 Prefix) Whole)
      as (_ & future & _ & Suffix).
    destruct (InputPrefix.legal_data_width _ _ _ Suffix ltac:(discriminate)) as (keyword & payload & rest & At & Width).
    injection At as <- ->. cbn [configured List.length]. rewrite Width, app_length. lia.
Qed.

Local Lemma legal_end_has_no_pending accepted phase conf records saved expected :
  prefix_matches accepted phase -> pending_fields phase saved expected ->
  Input.input_tokens (accepted ++ pending_words saved) conf records -> saved = [].
Proof.
  intros Prefix Pending Whole. destruct saved as [|s saved]; [reflexivity |]. exfalso.
  unfold pending_words in Whole. cbn [map] in Whole.
  pose proof (legal_next_has_full_width _ _ _ _ _ _ Prefix Whole) as [_ Fits].
  cbn [pending_fields] in Pending. destruct Pending as [-> Bound].
  unfold grammar_width in Bound. rewrite Zlength_correct in Bound. apply Nat2Z.inj_lt in Bound.
  cbn [Datatypes.length] in Bound, Fits. rewrite map_length in Fits. lia.
Qed.

(* Memory failures have separate constructors. A normal input guarantee
   constrains those replies and the stream's sticky read error flag. *)
Definition reader_allocations_succeeded reason :=
  match reason with
  | StopToken (RejectedBeforeStore FieldAllocationFailed _) => False
  | StopToken (RejectedAfterStore _ (TaskReply ConfigTask.NoMemory)) => False
  | _ => True
  end.

Theorem legal_input_succeeds_at_normal_reader_exit gv initial state phase saved reason conf records :
  reader_exit_evidence gv initial state phase saved reason ->
  Input.valid_input (unread initial) conf records ->
  has_error state = false -> reader_allocations_succeeded reason -> stopped_result reason = Int.zero.
Proof.
  intros Exit [NoNul Whole] Clean Alloc.
  destruct Exit as [before lines accepted final status p fields expected History Read Prefix Pending Tokens
    | before lines accepted final status bytes p fields expected History Read Prefix Pending Tokens Nul
    | before lines accepted final status bytes p fields rejected History Read LineNoNul Prefix Rejected].
  - assert (EOF : at_eof final = true) by
      (inversion Read; subst; try discriminate; match goal with H : normal_read _ None _ |- _ => inversion H; reflexivity end).
    destruct (reader_history_at_clean_eof _ _ _ _ _ History Read EOF Clean) as (Lex & _).
    rewrite Lex, <- Tokens in Whole. pose proof (legal_end_has_no_pending _ _ _ _ _ _ Prefix Pending Whole) as ->.
    destruct p as [|c history actors entries].
    + cbn [prefix_matches] in Prefix. subst accepted. inversion Whole.
    + unfold finish_read, bad_read. rewrite EOF, Clean. reflexivity.
  - exfalso. pose proof (clean_positive_read _ _ _ _ Read Clean) as Chunk.
    destruct (complete_reading_after_line _ _ _ _ _ History Chunk) as (tail & Complete).
    apply NoNul. rewrite (ConfigLex.normal_lines_source_bytes _ _ (normal_file_reads_refine_lines _ _ Complete)),
      concat_app, in_app_iff. right. cbn [concat]. apply in_app_iff. now left.
  - exfalso. pose proof (clean_positive_read _ _ _ _ Read Clean) as Chunk.
    destruct (complete_reading_after_line _ _ _ _ _ History Chunk) as (tail & Complete).
    rewrite (normal_file_reads_lex _ _ Complete), map_app, concat_app in Whole.
    change (Input.input_tokens (read_tokens lines ++ Input.lex [] bytes ++ read_tokens tail) conf records) in Whole.
    rewrite app_assoc in Whole.
    destruct rejected as [[|] raw | req reply]; cbn [reader_allocations_succeeded rejection_evidence] in *; try contradiction.
    + destruct Rejected as ((rest & At) & -> & Width).
      rewrite At in Whole. cbn [pending_words map] in Whole. rewrite <- app_assoc in Whole.
      pose proof (legal_next_has_full_width _ _ _ _ _ _ Prefix Whole) as [Nonzero _]. lia.
    + destruct Rejected as ((rest & At) & Request & Words & Reply & [_ [Refutes _]] & HasReport & [Bad | OOM]).
      * unfold record_words in Refutes. rewrite Words, map_map in Refutes. fold (pending_words fields) in Refutes.
        rewrite At in Whole. rewrite <- !app_assoc in Whole.
        exact (Refutes Bad (rest ++ read_tokens tail) conf records Whole).
      * subst reply. exact Alloc.
Qed.

Theorem legal_reader_return_keeps_exact_configuration gv initial state phase saved reason conf records :
  reader_exit_evidence gv initial state phase saved reason ->
  Input.valid_input (unread initial) conf records ->
  has_error state = false -> reader_allocations_succeeded reason ->
  stopped_result reason = Int.zero /\
  exists actors entries, phase = AfterHeader conf records actors entries /\ saved = [] /\
    prefix_matches (Input.lex [] (unread initial)) phase.
Proof.
  intros Exit Legal Clean Alloc.
  pose proof (legal_input_succeeds_at_normal_reader_exit _ _ _ _ _ _ _ _ Exit Legal Clean Alloc) as Success.
  split; [exact Success |].
  destruct (complete_reader_exit_is_valid _ _ _ _ _ _ Exit Success) as
    (actual & observed & actors & entries & Phase & Saved & Valid & Prefix).
  destruct Legal as [_ Legal], Valid as [_ Valid].
  rewrite <- (app_nil_r (Input.lex [] (unread initial))) in Legal.
  destruct (InputPrefix.configured_prefix_split _ _ _ _ _ _ Valid Legal) as (-> & tail & Records & Tail).
  assert (tail = []) as -> by (inversion Tail; reflexivity).
  rewrite app_nil_r in Records. subst records.
  exists actors, entries. tauto.
Qed.
