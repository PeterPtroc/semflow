From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadClose ConfigReadAdvance ConfigGetline
  ConfigLineInput ConfigReadEOF ConfigReadIteration ConfigReadTokenLoop ConfigReadTokenStep ConfigTokenizer ConfigTokenWindow.
From SemFlow Require ConfigWords ConfigScan ConfigNumber.

#[local] Existing Instance ConfigWords.CompSpecs.

(* The tokenizer may have replaced delimiters by terminators when the
   reader aborts. Only the extent and ownership matter to free. *)
Theorem rejected_cursor_can_release line a i walked skip raw more :
  Zlength line + 1 <= id_size a < Ptrofs.modulus ->
  line_cursor line i walked (span_input skip raw more) ->
  (line_span a 0 i * ((text_at raw (line_address a (i + Zlength skip)) *
     fold_right_sepcon (suffix_cells a i skip raw more)) * line_slack line a)
   |-- allocation_at a)%logic.
Proof.
  intros Fits (Start & Extent & NoNul & _).
  assert (Length : 0 <= Zlength (span_input skip raw more)) by apply Zlength_nonneg.
  assert (WordNul : ~ In Byte.zero (ConfigNumber.token_bytes raw)).
  { rewrite ConfigScan.zero_in_line_bytes. unfold span_input in NoNul. rewrite !in_app_iff in NoNul. tauto. }
  rewrite <- pack_word_span, <- (line_cursor_closed _ _ _ _ Start Length Extent Fits).
  apply sepcon_derives; [apply derives_refl |].
  apply sepcon_derives; [apply word_span_forget; lia || assumption | apply derives_refl].
Qed.

Section FinalGuard.
Context (stream_at : val -> InputStream -> mpred).
Context (diagnostics_at : val -> list DiagnosticAttempt -> mpred).

Definition error_guard_input p cells := (PROP () LOCAL (temp _error p) (SEPx cells))%assert.
Definition clean_guard_input := (PROP () LOCAL (temp _error nullval) SEP ())%assert.

Theorem reader_guard_continues {Espec : OracleKind} :
  semax (reader_step_context stream_at diagnostics_at) clean_guard_input check_record
    (normal_ret_assert clean_guard_input).
Proof.
  unfold clean_guard_input, check_record, reader_step_context.
  simplify_func_tycontext. abbreviate_semax. Intros. forward_if.
  - discriminate.
  - forward. entailer!.
Qed.

Theorem reader_guard_rejects {Espec : OracleKind} p cells :
  isptr p ->
  (fold_right_sepcon cells |-- weak_valid_pointer p)%logic ->
  semax (reader_step_context stream_at diagnostics_at) (error_guard_input p cells) check_record
    {| RA_normal := VST.msl.seplog.FF; RA_break := error_guard_input p cells;
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  intros Ptr Valid. unfold error_guard_input, check_record, reader_step_context.
  simplify_func_tycontext. abbreviate_semax. Intros.
  destruct p as [|i|i|r|r|b ofs]; try contradiction. forward_if.
  - entailer!. change (Int.signed Int.zero) with 0.
    change (denote_tc_test_eq (Vptr b ofs) (Vlong (Int64.repr 0))) with
      ((!! (Int64.repr 0 = Int64.zero) && weak_valid_pointer (Vptr b ofs))%logic).
    apply andp_right; [apply prop_right; reflexivity |].
    exact Valid.
  - forward. entailer!.
  - discriminate.
Qed.

Theorem reader_guard_frame P : closed_wrt_modvars check_record P.
Proof.
  unfold check_record, closed_wrt_modvars, closed_wrt_vars.
  intros [ge ve te] te' Agreement. cbn [ge_of ve_of te_of] in *.
  assert (te = te') as ->.
  { apply Map.ext. intro id. destruct (Agreement id) as [Modified | Same]; [|exact Same].
    unfold modifiedvars, idset0 in Modified. cbn [modifiedvars'] in Modified.
    rewrite Maps.PTree.gempty in Modified. contradiction. }
  reflexivity.
Qed.
End FinalGuard.
