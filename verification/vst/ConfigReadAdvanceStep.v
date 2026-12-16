From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigReadAssembly
  ConfigReadPrefix ConfigReadOpen ConfigReadInvariant ConfigReadAdvance ConfigReadFeed ConfigReadWordStep ConfigReadTokenStep
  ConfigReadTokenLoop ConfigReadCopyStep ConfigReadFieldStep ConfigReadTokenControl ConfigReadTokenizerStep
  ConfigReadEndStep ConfigHeapCalls ConfigGetline ConfigLex ConfigTokenWindow ConfigTokenMemory ConfigTokenizer
  MainReadParser ProcessInput.
From SemFlow Require ConfigNumber ConfigScan ConfigWords DecimalPrefix ProcessCore ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred.
Local Close Scope string_scope.

Definition copied_word_frame a i skip raw more ctx ds R :=
  (fold_right_sepcon (suffix_cells a i skip raw more) *
   (context_at ctx (line_address a (i + span_advance skip raw more)) *
    (delimiters_at ds * (line_span a 0 i * R))))%logic.

Definition ready_next_fields p fb saved tail errno ids a next R :=
  (copy_slots fb (field_slots (map storage saved) tail) *
   (saved_texts saved * (ConfigNumber.errno_at (ProcessCore.errno_cell p) errno *
    (heap_ids ids * (line_span a 0 next * R)))))%logic.

Local Lemma token_span_nonempty skip raw more :
  token_call (span_input skip raw more) (span_reply skip raw more) -> raw <> [].
Proof. destruct more as [[? ?] |]; cbn [span_reply]; inversion 1; assumption. Qed.

Local Lemma token_span_is_word skip raw more :
  token_call (span_input skip raw more) (span_reply skip raw more) -> Forall is_word raw.
Proof. destruct more as [[? ?] |]; cbn [span_reply]; inversion 1; assumption. Qed.

(* Rebuild the saved fields and pass only the unprocessed suffix to the
   next strtok_r. The rest of the line is still owned by the caller. *)
Theorem copied_word_owns_next_cursor p jm fb saved old tail errno ids a i skip raw more ctx ds R fresh :
  let word := line_address a (i + Zlength skip) in
  let next := i + span_advance skip raw more in
  let filled := saved ++ [saved_field fresh raw] in
  let after_ids := ids ++ [fresh] in
  0 <= i -> i + Zlength (span_input skip raw more) + 1 < Ptrofs.modulus ->
  ~ In Byte.zero (ConfigNumber.token_bytes raw) ->
  copied_frame p fb (field_slots (map storage saved) (old :: tail)) (Zlength saved) Tsh word
    (ConfigNumber.token_bytes raw) errno ids (Some fresh)
    (saved_texts saved * copied_word_frame a i skip raw more ctx ds R)%logic (m_phi jm) ->
  tokenizer_frame (span_tail more) (line_address a next) ctx (line_address a next) ds
    (ready_next_fields p fb filled tail errno after_ids a next R) (m_phi jm).
Proof.
  cbn zeta. intros Start Fits NoNul Own.
  apply reader_successful_copy_extends_fields in Own.
  unfold dup_resources, copied_word_frame in Own.
  set (next := i + span_advance skip raw more).
  set (rest := span_tail more).
  set (at_word := line_address a (i + Zlength skip)).
  eapply WritevMemory.use_derives; [|exact Own].
  change (cstring Tsh (ConfigNumber.token_bytes raw) at_word) with (text_at raw at_word).
  unfold tokenizer_frame, ready_next_fields.
  assert (ToSpan : VST.msl.seplog.derives
    (text_at raw at_word * fold_right_sepcon (suffix_cells a i skip raw more))%logic
    (line_span a i (span_advance skip raw more) * text_at rest (line_address a next))%logic).
  { unfold at_word, rest, next. rewrite <- pack_word_span. apply word_span_next; try assumption.
    rewrite word_span_length in Fits. lia. }
  set (Keep := (copy_slots fb (field_slots (map storage (saved ++ [saved_field fresh raw])) tail) *
     (saved_texts (saved ++ [saved_field fresh raw]) *
      (ConfigNumber.errno_at (ProcessCore.errno_cell p) errno *
       (heap_ids (ids ++ [fresh]) * (context_at ctx (line_address a next) *
        (delimiters_at ds * (line_span a 0 i * R)))))))%logic).
  eapply VST.msl.seplog.derives_trans with (Q := ((text_at raw at_word * fold_right_sepcon (suffix_cells a i skip raw more)) * Keep)%logic).
  { unfold Keep. cancel. apply VST.msl.seplog.derives_refl. }
  eapply VST.msl.seplog.derives_trans; [apply sepcon_derives; [exact ToSpan | apply VST.msl.seplog.derives_refl] |].
  unfold Keep.
  assert (Spent : (line_span a 0 i * line_span a i (span_advance skip raw more))%logic = line_span a 0 next).
  { unfold next. change (line_span a i (span_advance skip raw more)) with
      (line_span a (0 + i) (span_advance skip raw more)).
    pose proof (Zlength_nonneg skip). pose proof (Zlength_nonneg raw). pose proof (Zlength_nonneg rest).
    rewrite word_span_length in Fits. fold rest in Fits.
    rewrite line_span_join; try reflexivity; try lia.
    unfold span_advance. destruct more; lia. }
  rewrite <- Spent. cancel.
Qed.

(* The copied field extends the prefix and consumes a nonempty span. This
   part is independent of the scheduler that supplies the next word. *)
Theorem short_record_cursor_and_fields phase saved expected (ids : list IdAllocation) fresh old tail line i walked skip raw more :
  let filled := saved ++ [saved_field fresh raw] in
  let width := choose_new (Zlength saved) expected (grammar_width phase (saved_word (saved_field fresh raw))) in
  line_cursor line i walked (span_input skip raw more) -> token_call (span_input skip raw more) (span_reply skip raw more) ->
  pending_fields phase saved expected -> 0 < width -> Zlength filled < width ->
  well_saved saved -> fields_extent saved (old :: tail) -> saved_extent (saved_field fresh raw) ->
  pending_fields phase filled width /\ well_saved filled /\ fields_extent filled tail /\
  line_cursor line (i + span_advance skip raw more) (walked ++ [string_of_list_ascii raw]) (span_tail more) /\
  Zlength (span_tail more) < Zlength (span_input skip raw more) /\
  Z.eqb (Zlength saved + 1) width = false /\ ~ In Byte.zero (ConfigNumber.token_bytes raw).
Proof.
  cbn zeta. intros Cursor Token Pending Width Short Saved Slots Extent.
  pose proof (line_cursor_push _ _ _ _ _ _ Cursor Token) as Advance.
  pose proof (pending_field_push phase saved (saved_field fresh raw) expected ids Pending Width) as (_ & Update & _).
  pose proof (well_saved_push saved fresh raw Saved Extent (token_span_is_word _ _ _ Token)) as Kept.
  pose proof (fields_extent_push _ _ _ fresh raw Slots) as Fields.
  pose proof Short as Less. rewrite Zlength_app, Zlength_cons, Zlength_nil in Less.
  refine (conj (Update Short) (conj Kept (conj Fields (conj Advance _)))).
  split.
  - rewrite word_span_length. pose proof (Zlength_nonneg skip).
    assert (0 < Zlength raw).
    { destruct raw; [exfalso; exact (token_span_nonempty _ _ _ Token eq_refl) | rewrite Zlength_cons; pose proof (Zlength_nonneg raw); lia]. }
    unfold span_advance. destruct more; lia.
  - split; [apply Z.eqb_neq; lia|].
    destruct Cursor as (_ & _ & NoNul & _).
    rewrite ConfigScan.zero_in_line_bytes. unfold span_input in NoNul. rewrite !in_app_iff in NoNul. tauto.
Qed.

(* Branch where ++count is shorter than the record width. This consumes one
   token and restarts the linked loop on the remaining bytes. The exact
   allocation list (with the new entry appended) survives the next scan. *)
Theorem linked_reader_short_record_next program w log pid p f state k ve te jm fb saved old tail a i line walked
    skip raw more wb xb phase expected label errno ids fresh R events origin :
  let ge := Clight.globalenv program in
  let ctx := Vptr xb Ptrofs.zero in let ds := Vptr wb Ptrofs.zero in
  let width := choose_new (Zlength saved) expected (grammar_width phase (saved_word (saved_field fresh raw))) in
  let filled := saved ++ [saved_field fresh raw] in
  let ptr := line_address a (i + span_advance skip raw more) in
  let rest := span_tail more in
  let live := ids ++ [fresh] in
  let temps := advanced_count_temps (tested_copy_temps te (Some fresh)) (Zlength saved) in
  let pending := strtok_request nullval ds ctx
    (token_call_cont false linked_reader ve temps ptr (reader_increment_cont k)) (m_dry jm) in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None ->
  PTree.get _context ve = Some (xb, uchar_ptr) -> PTree.get _strtok_r ve = None ->
  PTree.get (config_global _whitespace) ve = None -> Genv.find_symbol ge (config_global _whitespace) = Some wb ->
  Zlength line + 1 <= id_size a < Ptrofs.modulus ->
  line_cursor line i walked (span_input skip raw more) -> token_call (span_input skip raw more) (span_reply skip raw more) ->
  pending_fields phase saved expected -> 0 < width -> Zlength filled < width ->
  well_saved saved -> fields_extent saved (old :: tail) ->
  saved_extent (saved_field fresh raw) -> heap_matches live jm ->
  copied_frame p fb (field_slots (map storage saved) (old :: tail)) (Zlength saved) Tsh
    (line_address a (i + Zlength skip)) (ConfigNumber.token_bytes raw) errno ids (Some fresh)
    (saved_texts saved * copied_word_frame a i skip raw more ctx ds R)%logic (m_phi jm) ->
  input_path ge pid origin events
    (replace_input_life w log pid p f state live (after_reader_field k ve te (Zlength saved) width label (Some fresh) (m_dry jm))) ->
  pending_fields phase filled width /\ well_saved filled /\ fields_extent filled tail /\
  line_cursor line (i + span_advance skip raw more) (walked ++ [string_of_list_ascii raw]) rest /\
  Zlength rest < Zlength (span_input skip raw more) /\
  (exists returned, strtok_call pending returned) /\
  forall returned, strtok_call pending returned ->
    exists reply after, token_call rest reply /\ heap_matches live after /\
      tokenizer_after rest ptr ctx ds reply (ready_next_fields p fb filled tail errno live a (i + span_advance skip raw more) R) (m_phi after) /\
      input_path ge pid origin (events ++ [InputMemory pid TokenizeWord])
        (replace_input_life w log pid p f state live (reader_token_head k ve (token_return_temps false ptr reply temps) (m_dry after))).
Proof.
  cbn zeta. intros Linked Map Context TokenFn Whitespace WhitespaceSym Fits Cursor Token Pending Width Short Saved Slots Extent Heap Own Path.
  destruct (short_record_cursor_and_fields phase saved expected ids fresh old tail line i walked skip raw more
    Cursor Token Pending Width Short Saved Slots Extent) as (NewPending & Saved' & Fields & Advance & Shrinks & Skip & LiveWord).
  unfold after_reader_field, reader_after_count_test in Path. rewrite Skip in Path.
  destruct Cursor as (Start & End & _ & _).
  pose proof (copied_word_owns_next_cursor p jm fb saved old tail errno ids a i skip raw more
    (Vptr xb Ptrofs.zero) (Vptr wb Ptrofs.zero) R fresh Start ltac:(lia) LiveWord Own) as ReadyFrame.
  destruct (reader_token_next_scheduled program w log pid p f state (ids ++ [fresh]) k ve
    (advanced_count_temps (tested_copy_temps te (Some fresh)) (Zlength saved)) jm
    (line_address a (i + span_advance skip raw more)) wb xb (span_tail more) _
    Linked Map I Context TokenFn Whitespace WhitespaceSym Heap ReadyFrame) as (Enabled & Replies).
  refine (conj NewPending (conj Saved' (conj Fields (conj Advance (conj Shrinks (conj Enabled _)))))).
  intros returned Call.
  destruct (Replies returned Call) as (reply & after & Lex & Kept & After & Rest).
  exists reply, after. split; [exact Lex | split; [exact Kept | split; [exact After |]]].
  eapply input_path_append; [exact Path | exact Rest].
Qed.
