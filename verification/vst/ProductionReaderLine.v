From Coq Require Import Lia List Relation_Operators Operators_Properties Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionReaderImage ConfigClight ConfigGetline ConfigGetlineBuffer ConfigGetlineCall ConfigHeapCalls
  ConfigLex ConfigOwned ConfigReadAdvanceStep ConfigReadAssembly ConfigReadCommit ConfigReadCommitStep ConfigReadCopyStep
  ConfigReadEndStep ConfigReadErrorStep ConfigReadFeed ConfigReadWord ConfigReadFieldStep ConfigReadFields ConfigReadInvariant ConfigReadIterationStep
  ConfigReadOpen ConfigReadOpenStep ConfigReadPrefix ConfigReadStack ConfigReadStart ConfigReadTokenStep ConfigReadState
  ConfigReadTokenControl ConfigReadTokenizerStep ConfigRecordDispatchStep ConfigReadTokenLoop ConfigReadWordStep ConfigTokenMemory
  ConfigTokenizer ConfigTokenWindow DiagnosticHeap MainReadParser ProcessCore ProcessDiagnostics ProcessInput
  ProductionExecution ProductionReaderCommit ProductionReaderDelay ProductionReaderEntry ProductionReaderField
  ProductionReaderReport ProductionReaderTaskReturn ProductionReaderTokenStep ProductionReaderWidth.
From SemFlow Require Observation ProcessSleep ClightStackInit ConfigDispatch ConfigNumber ConfigReadCleanup ConfigReadEOF ConfigReadReport
  ConfigReadReportIO ConfigScan ConfigTask ConfigWords Input ProductionDiagnostics ProductionInput ProcessInputClose
  ProgramLink StdioToken WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

(* A half record survives across getline calls. Width and starting line
   are meaningful for the pending record, not for a previously freed one. *)
Record ReaderPending := reader_pending {
  rp_accepted : list String.string;
  rp_phase : ReaderPrefix;
  rp_saved : list SavedField;
  rp_slots : list val;
  rp_width : Z;
  rp_start : Z
}.

Definition reader_scratch (lb fb cb xb : block) := [lb; fb; cb; xb].
Definition pending_effect b lb fb cb xb p q := reader_effect b (reader_scratch lb fb cb xb)
  (phase_tasks (rp_phase p)) (phase_tasks (rp_phase q)).

Definition pending_tokens p := rp_accepted p ++ pending_words (rp_saved p).

Definition reader_pending_ok p :=
  prefix_matches (rp_accepted p) (rp_phase p) /\
  pending_fields (rp_phase p) (rp_saved p) (rp_width p) /\
  well_saved (rp_saved p) /\ fields_extent (rp_saved p) (rp_slots p).

Record ReaderLocals cfg input number p te : Prop := {
  rl_config : PTree.get _config te = Some cfg;
  rl_input : PTree.get _input te = Some input;
  rl_line_no : PTree.get _line_no te = Some (size_word number);
  rl_result : PTree.get _result te = Some (Vint Int.mone);
  rl_error : PTree.get _error te = Some nullval;
  rl_configured : PTree.get _has_config te = Some (Val.of_bool (configured (rp_phase p)));
  rl_count : PTree.get _count te = Some (size_word (Zlength (rp_saved p)));
  rl_expected : PTree.get _expected te = Some (size_word (rp_width p));
  rl_start : PTree.get _start_line te = Some (size_word (rp_start p))
}.

Definition parser_ids base p := physical_record_ids (rp_phase p) base (rp_saved p).

Definition parser_storage cfg gv fb ep p base err R :=
  phase_commit_resources cfg gv (rp_phase p) fb (rp_saved p) (rp_slots p) base ep err R.

Definition reader_result_cells cfg gv phase (reply : option ConfigDispatch.RecordReply) :=
  match reply with
  | None => phase_cells cfg gv phase
  | Some r => setup_rejected_cells cfg phase r ++ parser_literals gv
  end.

Definition reader_diag_frame gv log slot fmt :=
  (ConfigReadEOF.stderr_cell gv (stderr_pointer log) * StdioToken.stdio_at slot (stderr_pointer log) log *
   cstring Ers (ConfigWords.bytes ConfigReadReport.report_format) (Vptr fmt Ptrofs.zero))%logic.

Definition reader_capacity_cells a lb cb := line_cells (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) (LiveBuffer a).

Definition reader_local_literals gv label :=
  (field_error_string label * reader_width_resources gv)%logic.

Record ReaderLineSymbols (ge : Clight.genv) gv wb label fmt : Prop := {
  rls_white : Genv.find_symbol ge (config_global _whitespace) = Some wb;
  rls_copy : Genv.find_symbol ge linked_copy_label = Some label;
  rls_width : width_literal_symbols ge gv;
  rls_keyword : forall has, return_address_matches ge gv (bad_keyword_symbol has);
  rls_handlers : reader_handler_symbols ge gv;
  rls_format : Genv.find_symbol ge ConfigReadErrorStep.linked_report_fmt = Some fmt
}.

Definition rejects_continuations tokens :=
  forall rest conf records, ~ Input.input_tokens (tokens ++ rest) conf records.

Definition line_rejection run tokens := rejects_continuations tokens \/ failure_seen run.

Lemma line_frame_joins_buffer a line i rest :
  0 <= i -> i + Zlength rest = Zlength line ->
  Zlength line + 1 <= id_size a < Ptrofs.modulus ->
  (text_at rest (line_address a i) * (line_span a 0 i * line_slack line a))%logic
  |-- allocation_at a.
Proof.
  intros At Extent Fits.
  rewrite <- (line_cursor_closed line a i (Zlength rest) At (Zlength_nonneg rest) Extent Fits).
  sep_apply (text_forget rest (line_address a i)). unfold line_span. cancel; try apply VST.msl.seplog.derives_refl.
Qed.

Lemma current_word_restores_line a line i walked skip raw more ctx ds R :
  line_cursor line i walked (span_input skip raw more) ->
  Zlength line + 1 <= id_size a < Ptrofs.modulus ->
  (word_span a i skip raw more * (context_at ctx (line_address a (i + span_advance skip raw more)) *
    (delimiters_at ds * (line_span a 0 i * (line_slack line a * R)))))%logic
  |-- (allocation_at a * (context_at ctx (line_address a (i + span_advance skip raw more)) * (delimiters_at ds * R)))%logic.
Proof.
  intros (At & Len & Nul & _) Fits.
  assert (NoNul : ~ In Byte.zero (ConfigNumber.token_bytes raw)).
  { rewrite ConfigScan.zero_in_line_bytes. unfold span_input in Nul. rewrite !in_app_iff in Nul. tauto. }
  sep_apply (word_span_forget a i skip raw more NoNul At ltac:(lia)).
  rewrite <- (line_cursor_closed line a i (Zlength (span_input skip raw more)) At (Zlength_nonneg _) Len Fits).
  cancel; try apply VST.msl.seplog.derives_refl.
Qed.

Lemma current_word_prepares_next a line i walked skip raw more ctx ds R :
  line_cursor line i walked (span_input skip raw more) ->
  Zlength line + 1 <= id_size a < Ptrofs.modulus ->
  let next := i + span_advance skip raw more in
  let ptr := line_address a next in
  let rest := span_tail more in
  (word_span a i skip raw more * (context_at ctx ptr * (delimiters_at ds *
    (line_span a 0 i * (line_slack line a * R)))))%logic
  |-- tokenizer_frame rest ptr ctx ptr ds (line_span a 0 next * (line_slack line a * R))%logic.
Proof.
  cbn zeta. intros (At & Len & Nul & _) Fits.
  assert (NoNul : ~ In Byte.zero (ConfigNumber.token_bytes raw)).
  { rewrite ConfigScan.zero_in_line_bytes. unfold span_input in Nul. rewrite !in_app_iff in Nul. tauto. }
  rewrite word_span_length in Len. sep_apply (word_span_next a i skip raw more NoNul At ltac:(lia)).
  assert (Nonneg : 0 <= span_advance skip raw more).
  { unfold span_advance. pose proof (Zlength_nonneg skip). pose proof (Zlength_nonneg raw). destruct more; lia. }
  assert (Joined : (line_span a 0 i * line_span a i (span_advance skip raw more))%logic =
                   line_span a 0 (i + span_advance skip raw more)).
  { change (line_span a i (span_advance skip raw more)) with (line_span a (0 + i) (span_advance skip raw more)).
    apply line_span_join; pose proof (Zlength_nonneg (span_tail more)); lia. }
  unfold tokenizer_frame. rewrite <- Joined. cancel; try apply VST.msl.seplog.derives_refl.
Qed.

Lemma token_span_strict skip raw more :
  raw <> [] -> Zlength (span_tail more) < Zlength (span_input skip raw more).
Proof.
  intro Word. rewrite word_span_length. unfold span_advance.
  pose proof (Zlength_nonneg skip). destruct raw; [contradiction|].
  rewrite Zlength_cons. pose proof (Zlength_nonneg raw). destruct more; lia.
Qed.

Lemma nonempty_pending_width phase saved expected :
  pending_fields phase saved expected -> Zlength saved <> 0 -> Zlength saved < expected <= 6.
Proof.
  destruct saved as [|w rest]; [rewrite Zlength_nil; tauto|].
  intros (-> & Short) _. exact (conj Short (proj2 (grammar_width_fits phase (saved_word w)))).
Qed.

Lemma next_pending_tokens p a raw tail width start :
  pending_tokens (reader_pending (rp_accepted p) (rp_phase p) (rp_saved p ++ [saved_field a raw])
    tail width start) = pending_tokens p ++ [string_of_list_ascii raw].
Proof.
  unfold pending_tokens, pending_words. cbn [rp_accepted rp_saved].
  rewrite map_app, <- app_assoc. reflexivity.
Qed.

Definition reader_report_bindings (ge : Clight.genv) gv log fmt :=
  exists stream_cell sb so,
    stderr_pointer log = Vptr sb so /\ Genv.find_symbol ge _stderr = Some stream_cell /\
    gv _stderr = Vptr stream_cell Ptrofs.zero /\ Genv.find_symbol ge ConfigReadErrorStep.linked_report_fmt = Some fmt.

Definition parser_return_storage cfg gv phase reply base ep err log dslot fmt R :=
  (fold_right_sepcon (reader_result_cells cfg gv phase reply) * (heap_ids (base ++ phase_ids phase) *
    (ConfigNumber.errno_at ep err * (reader_diag_frame gv log dslot fmt * R))))%logic.

Definition reader_line_storage lb cb xb buffer context :=
  (line_cells (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) buffer *
    (buffer_at buffer * context_at (Vptr xb Ptrofs.zero) context))%logic.

(* A keyword, a failed field allocation, or a NUL scan can reach the same
   error report with the committed Config state unchanged. Reuse the common
   diagnostic/cleanup proof and return the borrowed message to the frame. *)
Theorem fair_reader_returns_before_commit points program call run ep opened log k lb fb cb xb te jm
    cfg gv phase saved tail base buffer context err fmt dslot msg text sh number R n :
  let ve := reader_stack_env lb fb cb xb in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> stderr_owner log = root_pid call ->
  reader_report_bindings (Clight.globalenv program) gv log fmt ->
  PTree.get _error te = Some msg -> PTree.get _start_line te = Some (Vlong number) ->
  PTree.get _count te = Some (size_word (Zlength saved)) -> PTree.get _result te = Some (Vint Int.mone) ->
  fields_extent saved tail -> Forall saved_extent saved -> buffer_extent buffer -> readable_share sh ->
  heap_matches (physical_record_ids phase (buffer_members buffer ++ base) saved) jm ->
  phase_commit_resources cfg gv phase fb saved tail (buffer_members buffer ++ base) ep err
    (reader_line_storage lb cb xb buffer context * (reader_diag_frame gv log dslot fmt * (cstring sh text msg * R)))%logic (m_phi jm) ->
  reader_number_current call run ep opened log (physical_record_ids phase (buffer_members buffer ++ base) saved)
    n (token_report_head k ve te (m_dry jm)) ->
  exists j after log' err' events,
    stderr_pointer log' = stderr_pointer log /\
    stderr_owner log' = root_pid call /\
    reader_number_current call run ep opened log' (base ++ phase_ids phase) j
      (Clight.Returnstate (Vint Int.mone) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches (base ++ phase_ids phase) after /\
    parser_return_storage cfg gv phase None base ep err' log' dslot fmt (cstring sh text msg * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner DiagOwner (cell & sb & so & Stream & Stderr & Cell & Format)
    Error Line Count Result Slots Sizes Space Read Heap Own (At & Open).
  set (ids := physical_record_ids phase (buffer_members buffer ++ base) saved) in *.
  set (ve := reader_stack_env lb fb cb xb) in *.
  assert (Message : (cstring sh text msg * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    unfold phase_commit_resources, reader_line_storage, reader_diag_frame. cancel; try apply VST.msl.seplog.derives_refl. }
  destruct (cstring_pointer_test _ _ _ _ _ Read Message) as [(_ & Contra) | (b & ofs & -> & _ & _)];
    [discriminate |].
  set (msg := Vptr b ofs) in *.
  set (rest := (fold_right_sepcon (phase_cells cfg gv phase) * R)%logic).
  set (p := process None ep (Running (token_report_head k ve te (m_dry jm)))).
  set (all := map storage saved) in *.
  set (left := (base ++ phase_ids phase)%list).
  assert (Actual : ids = (((buffer_members buffer ++ left) ++ all) ++ [])%list).
  { unfold ids, physical_record_ids, left. now rewrite app_nil_r, app_assoc. }
  rewrite Actual in Heap, Open.
  assert (Report : line_report_heap_frame sh p dslot log (Vptr fmt Ptrofs.zero) msg text err
    (((buffer_members buffer ++ left) ++ all) ++ [])
    (ConfigReadEOF.stderr_cell gv (stderr_pointer log) *
      ((data_at Tsh field_array (field_slots all tail) (Vptr fb Ptrofs.zero) * owned all *
        data_at Tsh uchar_ptr (buffer_pointer buffer) (Vptr lb Ptrofs.zero) * buffer_at buffer *
        data_at Tsh tulong (buffer_capacity buffer) (Vptr cb Ptrofs.zero) * context_at (Vptr xb Ptrofs.zero) context)
        * rest))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    unfold phase_commit_resources, reader_line_storage, reader_diag_frame, line_cells, saved_slots,
      line_report_heap_frame, ConfigReadReportIO.report_strings, rest, p.
    cbn [errno_cell]. fold all ids. rewrite Actual.
    sep_apply (saved_texts_can_be_released saved Sizes). fold all. cancel; apply VST.msl.seplog.derives_refl. }
  assert (CountAll : PTree.get _count te = Some (size_word (Zlength all))) by (unfold all; now rewrite Zlength_map).
  destruct (fair_reader_returns_reported_error points program call run ep opened log jm k te lb fb cb xb
    gv cell sb so fmt number b ofs sh text dslot err all tail buffer left [] (buffer_capacity buffer) context
    rest n Linked Exec Fairly Owner DiagOwner Stream Stderr Cell Format Error Line Heap Read CountAll Result Slots
    (saved_field_sizes _ Sizes) Space Report At Open)
    as (j & ret & error & emitted & releases & after & Later & End & Frame & Kept & In & Out & Seen & _ & _ & Post).
  set (log' := after_line_report log number emitted) in *.
  set (err' := match error with None => err | Some e => Int.repr e end) in *.
  rewrite app_nil_r in Frame, Kept, Post.
  exists j, after, log', err', (InputDiagnostic (DiagnosticLine (root_pid call) (line_attempt number emitted)) :: releases).
  refine (conj eq_refl (conj DiagOwner (conj (conj End Frame) (conj
    (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Seen))) (conj Kept _))))).
  eapply WritevMemory.use_derives; [|exact Post].
  unfold line_report_heap_frame, ConfigReadReportIO.report_strings, rest, parser_return_storage, reader_diag_frame.
  cbn [reader_result_cells errno_cell]. fold log' err' p left.
  change (stderr_pointer log') with (stderr_pointer log). cancel; try apply VST.msl.seplog.derives_refl.
Qed.

Lemma field_failure_updates_vacant saved old tail :
  upd_Znth (Zlength saved) (field_slots (map storage saved) (old :: tail)) nullval =
  field_slots (map storage saved) (nullval :: tail).
Proof.
  unfold field_slots. rewrite upd_Znth_app2 by (rewrite !Zlength_map, Zlength_cons; pose proof (Zlength_nonneg tail); lia).
  now rewrite !Zlength_map, Z.sub_diag, upd_Znth0.
Qed.

Section Line.
Context (points : ProcessSleep.TimedHost -> ProcessSleep.TimedEvent -> ProcessSleep.TimedHost -> list Observation.Point) (program : Clight.program) (call : Invocation) (run : ConcreteRun)
  (ep : val) (opened : OpenInput) (log : DiagnosticStream) (k : Clight.cont)
  (lb fb cb xb wb label fmt b : block) (ofs : ptrofs) (gv : globals)
  (slot dslot : nat) (a : IdAllocation) (base : list IdAllocation)
  (line : list ascii) (previous : list String.string) (current : Z) (R : mpred).
Let ve := reader_stack_env lb fb cb xb.
Let ge := Clight.globalenv program.
Let cfg := Vptr b ofs.
Let f := stream_pointer opened.
Let ctx := Vptr xb Ptrofs.zero.
Let ds := Vptr wb Ptrofs.zero.
Let buf := LiveBuffer a.
Let base_live := buffer_members buf ++ base.
Let diag := reader_diag_frame gv log dslot fmt.
Let literals := reader_local_literals gv label.
Let preserved := (input_stream_at slot f (stream_state opened) * R)%logic.
Let static := (reader_capacity_cells a lb cb * preserved)%logic.
Let keep := (diag * (literals * static))%logic.
Let tail_frame := (delimiters_at ds * (literals * preserved))%logic.

Definition word_cursor_frame p err i rest tok :=
  tokenizer_after rest (line_address a i) ctx ds tok
    (line_span a 0 i * (line_slack line a * parser_storage cfg gv fb ep p base_live err keep))%logic.

Definition word_cursor_current p err i rest tok te jm n :=
  ReaderLocals cfg f current p te /\ PTree.get _word te = Some (returned_word (line_address a i) tok) /\
  heap_matches (parser_ids base_live p) jm /\
  reader_number_current call run ep opened log (parser_ids base_live p) n
    (reader_token_head k ve te (m_dry jm)) /\ word_cursor_frame p err i rest tok (m_phi jm).

Definition word_increment_current p err i rest te jm n :=
  ReaderLocals cfg f current p te /\ heap_matches (parser_ids base_live p) jm /\
  reader_number_current call run ep opened log (parser_ids base_live p) n
    (Clight.State linked_reader Sskip (reader_token_cont k) ve te (m_dry jm)) /\
  tokenizer_frame rest (line_address a i) ctx (line_address a i) ds
    (line_span a 0 i * (line_slack line a * parser_storage cfg gv fb ep p base_live err keep))%logic (m_phi jm).

Definition line_error_return n :=
  line_rejection run (previous ++ Input.lex [] line) /\
  exists j after phase reply log' err events,
    (exists accepted, prefix_matches accepted phase) /\
    stderr_pointer log' = stderr_pointer log /\ stderr_owner log' = root_pid call /\
    reader_number_current call run ep opened log' (base ++ phase_ids phase) j
      (Clight.Returnstate (Vint Int.mone) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches (base ++ phase_ids phase) after /\
    parser_return_storage cfg gv phase reply base ep err log' dslot fmt tail_frame (m_phi after).

Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (ProductionDiagnostics.linux_integration points) call run.
Hypothesis Fairly : fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run.
Hypothesis Owner : stream_owner opened = root_pid call.
Hypothesis DiagOwner : stderr_owner log = root_pid call.
Hypothesis Sites : ReaderLineSymbols ge gv wb label fmt.
Hypothesis ReportSites : reader_report_bindings ge gv log fmt.
Hypothesis Fits : Zlength line + 1 <= id_size a < Ptrofs.modulus.

Local Lemma processed_word_splits_line p i walked skip raw more :
  line_cursor line i walked (span_input skip raw more) ->
  token_call (span_input skip raw more) (span_reply skip raw more) ->
  pending_tokens p = previous ++ walked ->
  previous ++ Input.lex [] line =
    (pending_tokens p ++ [string_of_list_ascii raw]) ++ Input.lex [] (span_tail more).
Proof.
  intros (_ & _ & _ & Lex) Token Tokens.
  pose proof (token_call_lex _ _ Token) as Words.
  assert (Split : token_words (span_reply skip raw more) =
    [string_of_list_ascii raw] ++ Input.lex [] (span_tail more)).
  { destruct more as [[sep rest]|]; reflexivity. }
  rewrite Lex, Words, Split, <- !app_assoc, Tokens, !app_assoc. reflexivity.
Qed.

Local Lemma live_buffer_extent : buffer_extent buf.
Proof. unfold buf. cbn [buffer_extent]. pose proof (Zlength_nonneg line). lia. Qed.

Local Ltac parser_get :=
  lazymatch goal with
  | |- PTree.get ?id (PTree.set ?id _ _) = _ => rewrite PTree.gss
  | |- PTree.get _ (PTree.set _ _ _) = _ => rewrite PTree.gso by discriminate; parser_get
  | _ => idtac
  end.
Local Ltac parser_temp :=
  cbv beta iota zeta delta [advanced_count_temps tested_copy_temps copy_temps committed_success_temps committed_reply_temps
    width_reply_temps opening_line_temps width_error_te keyword_error_temps];
  parser_get; (assumption || reflexivity).

(* Only the selected reply is used, and all three ways to abandon a
   token produce the actual source return with the correct live ledger. *)
Theorem fair_reader_processes_token p err i walked skip raw more te jm n :
  let pos := i + span_advance skip raw more in
  let rest := span_tail more in
  reader_pending_ok p -> pending_tokens p = previous ++ walked ->
  line_cursor line i walked (span_input skip raw more) ->
  token_call (span_input skip raw more) (span_reply skip raw more) -> Forall is_word raw ->
  word_cursor_current p err i (span_input skip raw more) (span_reply skip raw more) te jm n ->
  line_error_return n \/
  exists j next err' te' after events,
    reader_pending_ok next /\ pending_tokens next = (previous ++ walked) ++ [string_of_list_ascii raw] /\
    word_increment_current next err' pos rest te' after j /\ reader_number_segment run n events j /\
    pending_effect b lb fb cb xb p next (m_dry jm) (m_dry after).
Proof.
  cbn zeta. intros Valid Tokens Cursor Token Spacing (Locals & Word & Heap & Root & Owned).
  pose proof (processed_word_splits_line p i walked skip raw more Cursor Token Tokens) as AllTokens.
  set (phase := rp_phase p) in *. set (saved := rp_saved p) in *. set (expected := rp_width p) in *.
  set (count := Zlength saved).
  destruct Valid as (Prefix & Pending & Ws & Fields).
  fold phase saved expected in Prefix, Pending, Ws, Fields.
  destruct (reader_has_slot phase saved expected (rp_slots p) Pending Fields) as (old & tail & Slots).
  rewrite Slots in Fields.
  set (word := line_address a (i + Zlength skip)). set (bytes := ConfigNumber.token_bytes raw).
  set (width := choose_new count expected (grammar_width phase (ConfigTask.word word raw))).
  set (temps := word_open_temps count te current width).
  set (start := choose_new count (rp_start p) current).
  set (nextpos := i + span_advance skip raw more) in *.
  set (rest := span_tail more) in *.
  set (window := (word_span a i skip raw more * (context_at ctx (line_address a nextpos) *
      (delimiters_at ds * (line_span a 0 i * (line_slack line a * keep)))))%logic).
  set (copy_tail := (saved_texts saved * (fold_right_sepcon (phase_cells cfg gv phase) *
    copied_word_frame a i skip raw more ctx ds (line_slack line a * (diag * static))))%logic).
  set (copy_keep := (field_error_string label * (reader_width_resources gv * copy_tail))%logic).
  set (ids := parser_ids base_live p) in *.
  set (slots := field_slots (map storage saved) (old :: tail)).
  assert (Copy : copy_frame (process None ep (Running (reader_token_head k ve te (m_dry jm))))
    fb slots Tsh word bytes err ids copy_keep (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold word_cursor_frame, tokenizer_after, parser_storage,
      phase_commit_resources, saved_slots, copy_frame, dup_resources, copy_keep, copy_tail, copied_word_frame,
      keep, literals, reader_local_literals, parser_ids, ids. cbn [errno_cell]. cbv zeta.
    rewrite word_span_layout, word_span_saved_cursor, pack_word_span, Slots. fold slots bytes word phase saved nextpos.
    change (text_at raw word) with (cstring Tsh bytes word). cancel; try apply VST.msl.seplog.derives_refl. }
  rewrite word_span_pointer in Word. fold word in Word.
  destruct Locals as [Cfg Input Number Result Error Has Count Expected Start].
  fold phase in Has. fold saved count in Count. fold expected in Expected.
  destruct (rls_keyword _ _ _ _ _ Sites (configured phase)) as (bad & BadSymbol & BadAddr).
  assert (BadLocal : PTree.get (keyword_error_label (configured phase)) ve = None)
    by (destruct (configured phase); reflexivity).
  (* Frame conversions shared by the early report branches and both
     successful paths, without changing the concrete order of IDs. *)
  assert (AbortWord : forall pos stage ts e ts_tail msg text Spare seen,
    fields_extent saved ts_tail -> PTree.get _error ts = Some msg ->
    PTree.get _count ts = Some (size_word count) -> PTree.get _result ts = Some (Vint Int.mone) ->
    (exists number, PTree.get _start_line ts = Some (Vlong number)) ->
    literals = (cstring Ers text msg * Spare)%logic ->
    line_rejection run (previous ++ Input.lex [] line) ->
    reader_number_segment run n seen pos -> heap_matches ids stage ->
    phase_commit_resources cfg gv phase fb saved ts_tail base_live ep e window (m_phi stage) ->
    reader_number_current call run ep opened log ids pos (token_report_head k ve ts (m_dry stage)) ->
    line_error_return n).
  { intros pos stage ts e ts_tail msg text Spare seen Extent Msg Cnt Res (number & Num) Split Invalid Path Ledger Own At.
    assert (Ready : phase_commit_resources cfg gv phase fb saved ts_tail base_live ep e
      (reader_line_storage lb cb xb buf (line_address a nextpos) *
        (diag * (cstring Ers text msg * (Spare * (delimiters_at ds * preserved)))))%logic (m_phi stage)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold window, phase_commit_resources. unfold nextpos.
      sep_apply (current_word_restores_line a line i walked skip raw more ctx ds keep Cursor Fits).
      unfold keep, static, reader_line_storage, reader_capacity_cells. fold nextpos.
      unfold buf, ctx. cbn [buffer_at]. rewrite Split. cancel; try apply VST.msl.seplog.derives_refl. }
    destruct (fair_reader_returns_before_commit points program call run ep opened log k lb fb cb xb ts stage
      cfg gv phase saved ts_tail base buf (line_address a nextpos) e fmt dslot msg text Ers number _ pos
      Linked Exec Fairly Owner DiagOwner ReportSites Msg Num Cnt Res Extent (proj1 Ws) live_buffer_extent readable_Ers
      Ledger Ready At) as (j & after & log' & err' & events & Same & OwnLog & End & Suffix & Kept & Post).
    split; [exact Invalid|]. exists j, after, phase, None, log', err', (seen ++ events).
    split; [now exists (rp_accepted p)|].
    refine (conj Same (conj OwnLog (conj End (conj
      (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Path Suffix) (conj Kept _))))).
    unfold tail_frame. rewrite Split.
    eapply WritevMemory.use_derives; [|exact Post]. unfold parser_return_storage. cancel; try apply VST.msl.seplog.derives_refl. }
  assert (AdvanceWord : forall p' e stage,
    parser_storage cfg gv fb ep p' base_live e window (m_phi stage) ->
    tokenizer_frame rest (line_address a nextpos) ctx (line_address a nextpos) ds
      (line_span a 0 nextpos * (line_slack line a * parser_storage cfg gv fb ep p' base_live e keep))%logic (m_phi stage)).
  { intros p' e stage Own. eapply WritevMemory.use_derives; [|exact Own].
    unfold parser_storage, phase_commit_resources, window, tokenizer_frame. unfold nextpos.
    pose proof (current_word_prepares_next a line i walked skip raw more ctx ds keep Cursor Fits) as Ready.
    cbv zeta in Ready. sep_apply Ready.
    unfold tokenizer_frame. fold nextpos rest. cancel; try apply VST.msl.seplog.derives_refl. }
  destruct (fair_reader_opens_and_copies_token points program call run ep opened log k ve te jm fb slots phase count expected
      current word Tsh raw label gv bad err ids copy_tail n Linked Exec Fairly Owner (rls_width _ _ _ _ _ Sites)
      eq_refl BadLocal BadSymbol BadAddr eq_refl eq_refl eq_refl (rls_copy _ _ _ _ _ Sites) Word Count Expected Number Has
      (pending_fields_fit _ _ _ Pending) (nonempty_pending_width _ _ _ Pending) Fields readable_share_top Heap Copy Root)
    as [(Empty & Bad & j & Seen & Rejected) | (Positive & j & [fresh|] & after & e & Seen & Copied & Reply & CopyImage & Ledger & Post)].
  - left.
    assert (NoSaved : saved = []).
    { destruct saved as [|x xs]; [reflexivity|]. unfold count in Empty. rewrite Zlength_cons in Empty.
      pose proof (Zlength_nonneg xs). lia. }
    assert (Invalid : line_rejection run (previous ++ Input.lex [] line)).
    { left. intros suffix conf records. rewrite AllTokens. unfold pending_tokens. fold saved.
      rewrite NoSaved. cbn [pending_words map]. rewrite app_nil_r, <- !app_assoc.
      eapply impossible_keyword with (w := ConfigTask.word word raw); eassumption. }
    eapply (AbortWord j jm (width_error_te te current (Vptr bad Ptrofs.zero)) err (old :: tail)
      (Vptr bad Ptrofs.zero) (ConfigWords.bytes (bad_keyword_message (configured phase)))
      (field_error_string label * (fold_right_sepcon (ConfigWords.keywords gv) *
        keyword_error_at gv (negb (configured phase))))%logic); try eassumption.
    + apply PTree.gss.
    + parser_temp.
    + parser_temp.
    + exists (Int64.repr current). unfold width_error_te, keyword_error_temps, width_reply_temps, opening_line_temps.
      do 4 rewrite PTree.gso by discriminate. apply PTree.gss.
    + unfold literals, reader_local_literals, reader_width_resources, keyword_error_at.
      rewrite <- BadAddr. destruct (configured phase); cbn [negb]; apply VST.msl.seplog.pred_ext; cancel; try apply VST.msl.seplog.derives_refl.
    + unfold parser_storage in Owned. eapply WritevMemory.use_derives; [|exact Owned].
      unfold word_cursor_frame, tokenizer_after, parser_storage, phase_commit_resources, window.
      rewrite word_span_layout, word_span_saved_cursor, Slots. fold phase saved nextpos. cancel; try apply VST.msl.seplog.derives_refl.
  - set (filled := saved ++ [saved_field fresh raw]) in *.
    set (filled_ids := physical_record_ids phase base_live filled).
    set (copied_te := advanced_count_temps (tested_copy_temps temps (Some fresh)) count) in *.
    assert (Physical : filled_ids = ids ++ [fresh]).
    { unfold filled_ids, ids, parser_ids, physical_record_ids, filled. rewrite map_app, app_assoc. reflexivity. }
    change (ConfigTask.duplicate_allocations ids (Some fresh)) with (ids ++ [fresh]) in Copied, Ledger.
    rewrite <- Physical in Copied, Ledger.
    assert (FitFields : Zlength filled <= width <= 6 /\ (Zlength filled < width -> pending_fields phase filled width)).
    { pose proof (pending_field_push phase saved (saved_field fresh raw) expected ids Pending Positive) as (Fit & Short & _).
      exact (conj Fit Short). }
    assert (Saved' : well_saved filled).
    { apply ConfigReadFeed.well_saved_push; [exact Ws |exact (proj1 Reply)|exact Spacing]. }
    assert (Fields' : fields_extent filled tail) by (apply ConfigReadFeed.fields_extent_push with (old := old); exact Fields).
    assert (Count' : Zlength filled = count + 1)
      by (unfold filled; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    assert (Start' : PTree.get _start_line temps = Some (size_word start)).
    { unfold temps, word_open_temps, start, choose_new. destruct (Z.eq_dec count 0);
        [unfold width_reply_temps, opening_line_temps; do 2 rewrite PTree.gso by discriminate; apply PTree.gss | exact Start]. }
    assert (Width' : PTree.get _expected temps = Some (size_word width)).
    { unfold temps, width, word_open_temps, choose_new. destruct (Z.eq_dec count 0); [apply PTree.gss | exact Expected]. }
    assert (CopiedFrame : phase_commit_resources cfg gv phase fb filled tail base_live ep e window (m_phi after)).
    { assert (Prepared : copied_frame (process None ep (Running (reader_token_head k ve te (m_dry jm))))
        fb slots count Tsh word bytes e ids (Some fresh)
        (saved_texts saved * ((field_error_string label * reader_width_resources gv) *
          (fold_right_sepcon (phase_cells cfg gv phase) *
           copied_word_frame a i skip raw more ctx ds (line_slack line a * (diag * static)))))%logic (m_phi after)).
      { eapply WritevMemory.use_derives; [|exact Post]. unfold copied_frame, copy_keep, copy_tail, dup_resources. cancel; try apply VST.msl.seplog.derives_refl. }
      apply reader_successful_copy_extends_fields in Prepared.
      eapply WritevMemory.use_derives; [|exact Prepared].
      unfold phase_commit_resources, window, keep, literals, reader_local_literals, dup_resources, copied_word_frame, saved_slots.
      rewrite pack_word_span. fold filled_ids. rewrite Physical. cbn [errno_cell]. fold filled nextpos.
      change (text_at raw word) with (cstring Tsh bytes word). unfold copy_slots. cancel; try apply VST.msl.seplog.derives_refl. }
    destruct (Z_lt_ge_dec (Zlength filled) width) as [Short | Long].
    + right.
      set (pending' := reader_pending (rp_accepted p) phase filled tail width start).
      exists j, pending', e, copied_te, after,
        (word_width_events (root_pid call) count phase bytes ++ [InputMemory (root_pid call) (DuplicateReaderAllocation ids (Some fresh))]).
      split; [exact (conj Prefix (conj ((proj2 FitFields) Short) (conj Saved' Fields')))|]. split.
      { unfold pending', phase, filled, saved. now rewrite next_pending_tokens, Tokens. }
      split; [|split; [exact Seen|exact (CopyImage b (reader_scratch lb fb cb xb) (phase_tasks phase) (or_intror (or_introl eq_refl)))]].
      assert (ShortTest : (count + 1 =? width) = false) by (apply Z.eqb_neq; lia).
      unfold after_reader_field, reader_after_count_test in Copied. fold count width temps copied_te in Copied.
      rewrite ShortTest in Copied.
      split; [|exact (conj Ledger (conj Copied (AdvanceWord pending' e after CopiedFrame)))].
      constructor; cbn [pending' rp_phase rp_saved rp_width rp_start]; unfold copied_te.
      1-6: unfold temps, word_open_temps; destruct (Z.eq_dec count 0); parser_temp.
      * unfold advanced_count_temps. rewrite Count'. apply PTree.gss.
      * parser_temp.
      * parser_temp.
    + assert (Full : Zlength filled = width) by (pose proof (proj1 FitFields); lia).
      assert (LastSlots : Zlength tail = 6 - width).
      { unfold fields_extent, field_slots in Fields'. rewrite Zlength_app, !Zlength_map in Fields'. lia. }
      assert (Cfg' : PTree.get _config temps = Some cfg)
        by (unfold temps, word_open_temps; destruct (Z.eq_dec count 0); parser_temp).
      destruct (fair_reader_commits_full_field_array points program call run ep opened log after k ve temps gv b ofs fb
        (rp_accepted p) phase saved (saved_field fresh raw) expected label tail base_live e window j
        Linked Exec Fairly Owner (rls_handlers _ _ _ _ _ Sites) Prefix Pending Positive Full LastSlots (proj2 Saved')
        eq_refl eq_refl Cfg' Ledger CopiedFrame Copied)
        as (committed & req & reply & err' & committed_mem & trace & Request & Words & FullCount & AtCommit &
            CommitPath & CommitHeap & Answer & Refines & CommitFault & CommitImage & PostCommit).
      fold filled filled_ids copied_te in AtCommit, PostCommit, FullCount, CommitHeap.
      destruct (record_report gv reply) as [[msg text]|] eqn:Report.
      * left. assert (Reject : record_report gv reply <> None) by congruence.
        assert (Invalid : line_rejection run (previous ++ Input.lex [] line)).
        { destruct (record_partition_after_rejection cfg gv phase req reply base_live filled Request Answer Reject) as ([Bad|Bad] & _).
          - left. intros suffix conf records. rewrite AllTokens.
            pose proof ((proj1 (proj2 Refines)) Bad (Input.lex [] rest ++ suffix) conf records) as Excluded.
            rewrite (record_words_as_saved req filled Words) in Excluded. unfold pending_tokens. fold saved.
            unfold filled in Excluded. rewrite (ConfigReadFeed.pending_words_push saved fresh raw word) in Excluded.
            repeat rewrite <- app_assoc in Excluded. repeat rewrite <- app_assoc. exact Excluded.
          - right. exact (CommitFault Bad). }
        destruct ReportSites as (cell & sb & so & Stream & Stderr & Cell & Format).
        assert (RejectFrame : committed_record_resources cfg gv req reply fb filled tail (filled_ids ++ record_added_allocations reply)
          ep err' (rejected_record_frame cfg gv phase req lb cb xb buf (buffer_capacity buf) (line_address a nextpos)
            log dslot fmt tail_frame)%logic (m_phi committed_mem)).
        { eapply WritevMemory.use_derives; [|exact PostCommit]. unfold committed_record_resources, window. unfold nextpos.
          sep_apply (current_word_restores_line a line i walked skip raw more ctx ds keep Cursor Fits).
          unfold rejected_record_frame, keep, static, reader_capacity_cells, line_cells, diag, reader_diag_frame, tail_frame.
          fold nextpos cfg. unfold ctx, context_at. cbn [buffer_at]. cancel; try apply VST.msl.seplog.derives_refl. }
        assert (Begin : PTree.get _start_line copied_te = Some (Vlong (Int64.repr start)))
          by (unfold copied_te, advanced_count_temps, tested_copy_temps, copy_temps; now rewrite !PTree.gso by discriminate).
        assert (Result' : PTree.get _result copied_te = Some (Vint Int.mone))
          by (unfold copied_te, temps, word_open_temps; destruct (Z.eq_dec count 0); parser_temp).
        destruct (fair_reader_cleans_rejected_record points program call run ep opened log committed_mem k copied_te gv cfg
          lb fb cb xb phase req reply filled tail buf base (buffer_capacity buf) (line_address a nextpos) err' cell sb so fmt
          (Int64.repr start) dslot tail_frame committed Linked Exec Fairly Owner DiagOwner Stream Stderr Cell Format Begin FullCount Result'
          Request Answer Reject Fields' (proj1 Saved') live_buffer_extent CommitHeap RejectFrame AtCommit)
          as (done_at & ret & error & emitted & releases & final & msg' & text' & _ & _ & End & EndPath & _ & _ & FinalHeap & Final).
        split; [exact Invalid|].
        eexists done_at, final, phase, (Some reply), (after_line_report log (Int64.repr start) emitted), _, _.
        split; [now exists (rp_accepted p)|].
        split; [reflexivity|]. split; [exact DiagOwner|]. split; [exact End|]. split.
        { eapply ProductionReaderDelay.reader_number_append; [exact Seen|].
          eapply ProductionReaderDelay.reader_number_append; [exact CommitPath|exact EndPath]. }
        split; [exact FinalHeap|]. eapply WritevMemory.use_derives; [|exact Final].
        unfold parser_return_storage, reader_diag_frame. cbn [reader_result_cells].
        change (stderr_pointer (after_line_report log (Int64.repr start) emitted)) with (stderr_pointer log). cancel; try apply VST.msl.seplog.derives_refl.
      * right.
        destruct (fair_reader_releases_successful_record points program call run ep opened log committed_mem k ve copied_te gv cfg fb
          (rp_accepted p) phase req reply filled tail base_live err' window committed
          Linked Exec Fairly Owner Request Answer Report Refines eq_refl eq_refl FullCount Fields' (proj1 Saved') CommitHeap PostCommit AtCommit)
          as (released & next_phase & releases & final & final_te & Updates & NextPrefix & End & EndPath & _ &
            Cleared & Configured & NoError & KeptTemps & ReleaseImage & FinalHeap & Final).
        set (pending' := reader_pending (rp_accepted p ++ record_words req) next_phase [] (field_slots (map storage filled) tail) width start).
        assert (NextLedger : parser_ids base_live pending' = base_live ++ phase_ids next_phase).
        { unfold parser_ids, pending', physical_record_ids. cbn [rp_phase rp_saved map]. apply app_nil_r. }
        assert (NextFrame : parser_storage cfg gv fb ep pending' base_live err' window (m_phi final)).
        { unfold parser_storage, phase_commit_resources.
          change (physical_record_ids (rp_phase pending') base_live (rp_saved pending')) with (parser_ids base_live pending').
          rewrite NextLedger. eapply WritevMemory.use_derives; [|exact Final].
          unfold pending', saved_slots. cbn [rp_phase rp_saved rp_slots saved_texts map fold_right_sepcon field_slots app]. cancel; try apply VST.msl.seplog.derives_refl. }
        exists released, pending', err', final_te, final,
          (word_width_events (root_pid call) count phase bytes ++ [InputMemory (root_pid call) (DuplicateReaderAllocation ids (Some fresh))] ++ trace ++ releases).
        split.
        { repeat split; try exact NextPrefix; try constructor. exact Fields'. }
        split.
        { unfold pending', pending_tokens. cbn [rp_accepted rp_saved pending_words map]. rewrite app_nil_r.
          rewrite (record_words_as_saved req filled Words). unfold filled.
          rewrite (ConfigReadFeed.pending_words_push saved fresh raw word), app_assoc. rewrite <- Tokens. reflexivity. }
        split.
        { split; [|rewrite NextLedger; exact (conj FinalHeap (conj End (AdvanceWord pending' err' final NextFrame)))].
          assert (IsConfigured : configured next_phase = true).
          { destruct phase, reply; cbn [reply_updates_phase] in Updates; try contradiction;
              repeat match type of Updates with context [match ?x with _ => _ end] => destruct x end;
              cbn in Updates; try contradiction; destruct Updates as (? & ->) || subst next_phase; reflexivity. }
          constructor; cbn [pending' rp_phase rp_saved rp_width rp_start].
          1-4: rewrite KeptTemps by discriminate; unfold copied_te, temps, word_open_temps;
            destruct (Z.eq_dec count 0); parser_temp.
          -- exact NoError.
          -- now rewrite IsConfigured.
          -- exact Cleared.
          -- rewrite KeptTemps by discriminate. unfold copied_te. parser_temp.
          -- rewrite KeptTemps by discriminate. unfold copied_te. parser_temp. }
        split.
        2: { intros extra Images. apply (reader_image_frame _ _ _ _ ReleaseImage).
             apply (CommitImage _ Updates). exact (CopyImage b (reader_scratch lb fb cb xb) (phase_tasks phase)
               (or_intror (or_introl eq_refl)) extra Images). }
        rewrite app_assoc. eapply ProductionReaderDelay.reader_number_append; [exact Seen|].
        eapply ProductionReaderDelay.reader_number_append; [exact CommitPath|exact EndPath].
  - left. cbn [ConfigTask.duplicate_allocations] in Ledger, Copied.
    assert (Invalid : line_rejection run (previous ++ Input.lex [] line)).
    { right. set (failed := InputMemory (root_pid call) (DuplicateReaderAllocation ids None)).
      apply (observed_reader_failure run n j (word_width_events (root_pid call) count phase bytes ++ [failed])
        failed (root_pid call)).
      - exact (proj2 (proj2 (proj2 Seen))).
      - apply in_or_app. right. now left.
      - reflexivity. }
    set (ts := PTree.set _error (field_error_address label) (tested_copy_temps temps None)).
    eapply (AbortWord j after ts e (nullval :: tail) (field_error_address label)
        (ConfigWords.bytes ConfigReadWord.field_allocation_message)); try eassumption.
    + unfold fields_extent, field_slots in Fields |- *. now rewrite !Zlength_app, !Zlength_cons in *.
    + apply PTree.gss.
    + unfold ts, temps, word_open_temps. destruct (Z.eq_dec count 0); parser_temp.
    + unfold ts, temps, word_open_temps. destruct (Z.eq_dec count 0); parser_temp.
    + unfold ts, temps, word_open_temps. destruct (Z.eq_dec count 0).
      * exists (Int64.repr current). unfold tested_copy_temps, copy_temps, width_reply_temps, opening_line_temps.
        do 5 rewrite PTree.gso by discriminate. apply PTree.gss.
      * exists (Int64.repr (rp_start p)). parser_temp.
    + reflexivity.
    + eapply WritevMemory.use_derives; [|exact Post].
      unfold copied_frame, dup_resources, copy_keep, copy_tail, copied_word_frame, phase_commit_resources,
        window, keep, literals, reader_local_literals, saved_slots, copy_slots.
      cbn [ConfigTask.duplicate_address ConfigTask.duplicate_content ConfigTask.duplicate_allocations errno_cell].
      unfold slots, count. rewrite field_failure_updates_vacant. rewrite pack_word_span.
      fold nextpos. cancel.
      change ((cstring Tsh bytes word * heap_ids ids) |-- (heap_ids ids * cstring Tsh bytes word))%logic.
      rewrite VST.msl.seplog.sepcon_comm. apply VST.msl.seplog.derives_refl.
Qed.


Definition line_ready_again n initial before :=
  exists j p err te jm ctxt events,
    reader_pending_ok p /\ pending_tokens p = previous ++ Input.lex [] line /\
    ReaderLocals cfg f current p te /\ heap_matches (parser_ids base_live p) jm /\
    reader_number_current call run ep opened log (parser_ids base_live p) j
      (reader_loop_state k ve te (m_dry jm)) /\
    reader_number_segment run n events j /\ pending_effect b lb fb cb xb initial p before (m_dry jm) /\
    parser_storage cfg gv fb ep p base_live err
      (reader_line_storage lb cb xb buf ctxt * (diag * tail_frame))%logic (m_phi jm).

Local Lemma line_error_prepend n j events :
  reader_number_segment run n events j -> line_error_return j -> line_error_return n.
Proof.
  intros Prefix (Rejected & done_at & after & phase & reply & log' & err & suffix &
    Accepted & Pointer & LogOwner & End & Suffix & Heap & Own).
  split; [exact Rejected|]. exists done_at, after, phase, reply, log', err, (events ++ suffix).
  split; [exact Accepted|].
  exact (conj Pointer (conj LogOwner (conj End (conj
    (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Prefix Suffix) (conj Heap Own))))).
Qed.

Local Lemma line_again_prepend n j events p0 p1 m0 m1 :
  reader_number_segment run n events j -> pending_effect b lb fb cb xb p0 p1 m0 m1 ->
  line_ready_again j p1 m1 -> line_ready_again n p0 m0.
Proof.
  intros Prefix First (done_at & p & err & te & jm & ctxt & suffix & Pending & Tokens & Locals & Heap & At & Suffix & Last & Owned).
  exists done_at, p, err, te, jm, ctxt, (events ++ suffix).
  exact (conj Pending (conj Tokens (conj Locals (conj Heap (conj At (conj
    (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Prefix Suffix) (conj (reader_effect_join _ _ _ _ _ _ _ _ First Last) Owned))))))).
Qed.

Local Lemma fair_reader_exits_token_loop p err i walked rest te jm n :
  reader_pending_ok p -> pending_tokens p = previous ++ walked -> line_cursor line i walked rest ->
  token_call rest NoToken -> word_cursor_current p err i rest NoToken te jm n ->
  line_ready_again n p (m_dry jm).
Proof.
  intros Pending Tokens (At & Len & _ & Lex) Token (Locals & Word & Heap & Root & Own).
  pose proof (token_call_lex _ _ Token) as Empty. cbn [token_words] in Empty.
  rewrite Empty, app_nil_r in Lex. rewrite <- Lex in Tokens.
  assert (Steps : ClightStackInit.ordinary_steps ge (reader_token_head k ve te (m_dry jm))
    (reader_loop_state k ve te (m_dry jm))).
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
    - exact (reader_token_guard ge k ve te (m_dry jm) nullval false Word (or_introl (conj eq_refl eq_refl))).
    - apply reader_token_line_done. exact (rl_error _ _ _ _ _ Locals). }
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log (parser_ids base_live p)
    _ _ n Linked Exec Fairly Steps Root) as (j & End & Seen).
  exists j, p, err, te, jm, (continuation rest (line_address a i) NoToken), [].
  refine (conj Pending (conj Tokens (conj Locals (conj Heap (conj End (conj Seen (conj (fun _ H => H) _))))))).
  eapply WritevMemory.use_derives; [|exact Own].
  unfold word_cursor_frame, tokenizer_after. cbn [token_storage].
  unfold parser_storage, phase_commit_resources, keep, static, reader_capacity_cells,
    reader_line_storage, tail_frame, ctx, buf. cbn [buffer_at].
  sep_apply (line_frame_joins_buffer a line i rest At Len Fits). cancel; try apply VST.msl.seplog.derives_refl.
Qed.

(* The next strtok_r starts after a nonempty word span.  Rank on the
   remaining bytes; the final null result takes just the exit control. *)
Theorem fair_reader_drains_token_loop p err i walked rest tok te jm n :
  reader_pending_ok p -> pending_tokens p = previous ++ walked -> line_cursor line i walked rest ->
  token_call rest tok -> word_cursor_current p err i rest tok te jm n ->
  line_error_return n \/ line_ready_again n p (m_dry jm).
Proof.
  assert (Drain : forall budget p' e offset done_words suffix token ts memory pos,
      (Z.to_nat (Zlength suffix) <= budget)%nat ->
      reader_pending_ok p' -> pending_tokens p' = previous ++ done_words -> line_cursor line offset done_words suffix ->
      token_call suffix token -> word_cursor_current p' e offset suffix token ts memory pos ->
      line_error_return pos \/ line_ready_again pos p' (m_dry memory)).
  { induction budget as [|budget IH]; intros p' e offset done_words suffix token ts memory pos Within Pending Tokens Cursor Token At.
    - assert (Empty : suffix = []).
      { destruct suffix; [reflexivity|]. rewrite Zlength_cons in Within. pose proof (Zlength_nonneg suffix). lia. }
      subst suffix. assert (Zero : token = NoToken).
      { pose proof (token_call_lex _ _ Token) as Lex. destruct token; cbn [Input.lex token_words] in Lex; congruence. }
      subst token. right. eapply fair_reader_exits_token_loop; eassumption.
    - assert (Nonempty : forall skip raw more,
        Forall is_word raw -> raw <> [] ->
        suffix = span_input skip raw more -> token = span_reply skip raw more ->
        line_error_return pos \/ line_ready_again pos p' (m_dry memory)).
      { intros skip raw more Spacing Word -> ->.
        set (next_i := offset + span_advance skip raw more).
        set (rest' := span_tail more).
        pose proof (line_cursor_push _ _ _ _ _ _ Cursor Token) as NextCursor.
        pose proof (token_span_strict skip raw more Word) as Shrinks.
        assert (Remaining : (Z.to_nat (Zlength rest') <= budget)%nat).
        { pose proof (Zlength_nonneg rest'). unfold rest'. lia. }
        destruct (fair_reader_processes_token p' e offset done_words skip raw more ts memory pos
          Pending Tokens Cursor Token Spacing At)
          as [Error | (j & next & err' & temps & after & seen & Valid & Done & (Locals & Ledger & (Root & Frame) & Owned) & WordPath & WordImage)].
        { now left. }
        destruct Frame as (Handle & Open & Log & Ids).
        assert (Pointer : isptr (line_address a next_i)) by exact I.
        destruct (fair_reader_tokens_next points program call run ep opened log k ve temps after
          (line_address a next_i) wb xb rest' _ j Linked Exec Fairly Root Handle Open Owner Log Pointer
          eq_refl eq_refl eq_refl (rls_white _ _ _ _ _ Sites) ltac:(now rewrite Ids) Owned)
          as (advanced & reply & advanced_mem & Later & NextEvents & NextRoot & Lexed & NextImage & NextHeap & Post & AlwaysOpen &
            SameLog & SameIds & In & Out & NoOutput).
        rewrite Ids in NextHeap, SameIds.
        set (next_te := token_return_temps false (line_address a next_i) reply temps).
        assert (Ready : word_cursor_current next err' next_i rest' reply next_te advanced_mem advanced).
        { split.
          - destruct Locals. constructor; unfold next_te, token_return_temps, token_return_tmp, token_call_temps;
              now rewrite !PTree.gso by discriminate.
          - split; [apply PTree.gss |].
            exact (conj NextHeap (conj (conj NextRoot (conj NoOutput (conj AlwaysOpen (conj SameLog SameIds)))) Post)). }
        rewrite <- app_assoc in Done.
        destruct (IH next err' next_i (done_words ++ [string_of_list_ascii raw]) rest' reply
          next_te advanced_mem advanced Remaining Valid Done NextCursor Lexed Ready) as [Rejected | ReadNext].
        all: assert (NextPath : reader_number_segment run j [InputMemory (root_pid call) TokenizeWord] advanced)
          by exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out NextEvents)));
          pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ WordPath NextPath) as Path.
        - left. eapply line_error_prepend; eassumption.
        - right. eapply line_again_prepend; [exact Path| |exact ReadNext].
          eapply reader_effect_join; [exact WordImage|]. apply NextImage. now right; right; right; left. }
      destruct Token as [spaces Spaces | skip raw Skip Raw Word | skip raw sep tail Skip Raw Word Sep].
      + right. eapply fair_reader_exits_token_loop; try eassumption. now constructor.
      + apply (Nonempty skip raw None Raw Word); [unfold span_input; now rewrite app_nil_r | reflexivity].
      + exact (Nonempty skip raw (Some (sep, tail)) Raw Word eq_refl eq_refl). }
  eapply Drain. apply Nat.le_refl.
Qed.
End Line.
