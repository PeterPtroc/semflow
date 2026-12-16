From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigGetlineBuffer ConfigGetlineCall
  ConfigGetlineProgress ConfigReadStart ConfigReadEndStep ConfigReadGetlineStep ConfigReadStatusStep ConfigReadCheckedStep
  ConfigOwned ConfigHeapCalls ConfigReadStack ConfigReadEntryStep ConfigReadFlow MainReadParser ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require Import ConfigReadScanStep ConfigReadTokenizerStep ConfigScan ConfigTokenMemory ConfigTokenizer ConfigLex.
From SemFlow Require Import ConfigReadFields ConfigReadReleaseStep ConfigReadFieldReleaseStep ConfigReadLoop ConfigReadPrefix ConfigReadState.
From SemFlow Require MainClight ConfigWords ConfigNumber Input ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.

Local Transparent mpred Nveric Sveric.

Definition reader_loop_state k ve te m :=
  Clight.State linked_reader (fst reader_loop_site) (reader_finish_cont k) ve te m.
Definition reader_read_k k ve te :=
  getline_cont linked_reader (checked_length_cont (end_handler config_global) reader_after_length (reader_loop_cont k)) ve te.
Definition reader_length_temps reply te :=
  PTree.set _length (getline_value reply) (PTree.set _t'1 (getline_value reply) te).
Definition reader_after_read k ve te reply state m :=
  let temps := reader_length_temps reply te in
  match reply with
  | Some _ => Clight.State linked_reader reader_after_length (reader_loop_cont k) ve temps m
  | None => Clight.State linked_reader (end_handler config_global) (Clight.Kseq Sbreak (reader_end_cont k))
              ve (status_temps state temps) m
  end.
Definition reader_read_events pid reply status state :=
  InputLine pid reply status :: match reply with Some _ => [] | None => status_events pid state end.

(* The opening control steps reach the read from the generated outer loop.
   Both branches deliver the updated allocation table and retain the caller's frame. *)
Theorem linked_reader_loop_getline program w log pid p f k lb fb cb xb te jm slot before stream old other R
    reply status buffer state current returned :
  let ge := Clight.globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  ProgramLink.linked = Some program -> mapping w = None ->
  PTree.get _input te = Some f -> isptr f ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame p line cap f slot before stream old other R (m_phi jm) ->
  libc_getline p line cap f before stream old (getline_request line cap f (reader_read_k k ve te) (m_dry jm))
    reply status buffer state current returned ->
  exists jm',
    input_path ge pid
      (replace_input_life w log pid p f stream (line_heap before other) (reader_loop_state k ve te (m_dry jm)))
      (reader_read_events pid reply status state)
      (replace_input_life w log pid p f state (line_heap buffer other) (reader_after_read k ve te reply state (m_dry jm'))) /\
    getline_effect stream reply state status /\ getline_errno status old current /\
    buffer_extent buffer /\ getline_buffer_fits reply buffer /\ heap_matches (line_heap buffer other) jm' /\
    getline_return_frame p line cap f slot buffer state current other reply R (m_phi jm').
Proof.
  cbn zeta. intros Linked Map Input F Extent Heap Own Called.
  pose proof linked_reader_stdio as Sites. rewrite Linked in Sites. destruct Sites as (_ & Get & Eof & Err).
  destruct (defmap_callable _ _ _ Get) as (fn & GetSymbol & GetFunction).
  set (ge := Clight.globalenv program) in *.
  set (ve := reader_stack_env lb fb cb xb) in *.
  assert (EofResolves : indicator_resolves ge ve ProcessInput.EndOfFile).
  { split; [reflexivity | now apply defmap_callable]. }
  assert (ErrResolves : indicator_resolves ge ve InputError).
  { split; [reflexivity | now apply defmap_callable]. }
  set (it := Clight.State linked_reader reader_iteration (reader_loop_cont k) ve te (m_dry jm)).
  set (w' := update_life w pid p (Running it)).
  set (pr := process (parent_pid p) (errno_cell p) (Running it)).
  assert (Here : PTree.get pid (processes w') = Some pr) by apply PTree.gss.
  assert (ReadStmt : life pr = Running (Clight.State linked_reader
    (Ssequence (hd Sskip (find_getline (fn_body linked_reader)))
      (Ssequence (checked_length_guard (end_handler config_global)) reader_after_length))
        (reader_loop_cont k) ve te (m_dry jm))).
  { unfold pr, it. rewrite (proj1 reader_iteration_generated). reflexivity. }
  assert (SameCall : libc_getline pr (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f before stream old
    (getline_request (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f (reader_read_k k ve te) (m_dry jm))
      reply status buffer state current returned).
  { inversion Called; subst; econstructor; eassumption. }
  destruct (config_read_scheduled_checked_getline ge linked_reader w' pid pr log (reader_loop_cont k) ve te jm
    lb cb f fn slot before stream old other R (end_handler config_global) reader_after_length Map Here ReadStmt
    eq_refl eq_refl eq_refl eq_refl Input F eq_refl GetSymbol GetFunction EofResolves ErrResolves Extent Heap Own
    reply status buffer state current returned SameCall)
    as (after & Path & Effect & Errno & Space & Fits & Ledger & Owned).
  exists after. cbn zeta in Path. unfold replace_input_life, w', pr in Path. rewrite replace_current_life in Path.
  split; [|exact (conj Effect (conj Errno (conj Space (conj Fits (conj Ledger Owned)))))].
  eapply (input_path_append ge pid _ _ _ []); [|exact Path].
  apply InputSilent, input_c_steps_replace; [exact Map | apply reader_loop_enters_read].
Qed.

(* An ordinary finite read has an enabled modeled response, and its
   subsequent control path starts at the same linked loop. *)
Theorem linked_reader_loop_normal_read program w log pid p f k lb fb cb xb te jm slot before stream old other R :
  let ge := Clight.globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  ProgramLink.linked = Some program -> mapping w = None ->
  PTree.get _input te = Some f -> isptr f ->
  has_error stream = false -> (at_eof stream = true -> unread stream = []) ->
  (forall reply after, normal_read stream reply after -> reply_fits reply) ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame p line cap f slot before stream old other R (m_phi jm) ->
  exists reply buffer state jm', normal_read stream reply state /\
    input_path ge pid
      (replace_input_life w log pid p f stream (line_heap before other) (reader_loop_state k ve te (m_dry jm)))
      (reader_read_events pid reply CleanRead state)
      (replace_input_life w log pid p f state (line_heap buffer other) (reader_after_read k ve te reply state (m_dry jm'))) /\
    buffer_extent buffer /\ getline_buffer_fits reply buffer /\ heap_matches (line_heap buffer other) jm' /\
    getline_return_frame p line cap f slot buffer state old other reply R (m_phi jm').
Proof.
  cbn zeta. intros Linked Map Input F NoErr Coherent Width Extent Heap Own.
  destruct (normal_getline_reply_enabled jm p (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f
    (reader_read_k k (reader_stack_env lb fb cb xb) te) slot before stream old other R NoErr Coherent Width Extent Heap Own)
    as (reply & state & buffer & returned & Normal & Called).
  destruct (linked_reader_loop_getline program w log pid p f k lb fb cb xb te jm slot before stream old other R
    reply CleanRead buffer state old returned Linked Map Input F Extent Heap Own Called)
    as (after & Path & _ & _ & Size & Fits & HeapAfter & Frame).
  exists reply, buffer, state, after. exact (conj Normal (conj Path (conj Size (conj Fits (conj HeapAfter Frame))))).
Qed.

Definition reader_token_parts := match reader_after_length with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ token_loop) check)) => (token_loop, check)
  | _ => (Sskip, Sskip)
  end.
Definition reader_scan_tail := tokenizer_tail (config_global _whitespace) (fst reader_token_parts) (snd reader_token_parts).

Lemma reader_scan_generated : reader_after_length = scan_fragment (config_global ___stringlit_19) reader_scan_tail.
Proof. reflexivity. Qed.

(* The real scan branches to the tokenizer or breaks the outer loop with
   the generated embedded-NUL error set. It does not modify the line bytes. *)
Theorem linked_reader_loop_scans_line program w log pid p f k lb fb cb xb te jm slot before stream old other R
    number line status buffer state current returned :
  let ge := Clight.globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let line_cell := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let temps := reader_length_temps (Some line) te in
  let bs := ConfigNumber.token_bytes line in
  ProgramLink.linked = Some program -> mapping w = None ->
  PTree.get _input te = Some f -> isptr f -> PTree.get _line_no te = Some (size_word number) ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame p line_cell cap f slot before stream old other R (m_phi jm) ->
  libc_getline p line_cell cap f before stream old (getline_request line_cell cap f (reader_read_k k ve te) (m_dry jm))
    (Some line) status buffer state current returned ->
  exists a label after,
    buffer = LiveBuffer a /\ Genv.find_symbol ge (config_global ___stringlit_19) = Some label /\
    input_path ge pid
      (replace_input_life w log pid p f stream (line_heap before other) (reader_loop_state k ve te (m_dry jm)))
      [InputLine pid (Some line) status; InputMemory pid ScanBytes]
      (replace_input_life w log pid p f state (line_heap buffer other)
        (after_scan linked_reader (reader_loop_cont k) ve temps (m_dry after) (Vptr label Ptrofs.zero)
          reader_scan_tail number (id_pointer a) bs)) /\
    (first_zero bs = None <-> ~ In nul line) /\
    getline_effect stream (Some line) state status /\ buffer_extent buffer /\ getline_buffer_fits (Some line) buffer /\
    heap_matches (line_heap buffer other) after /\
    getline_return_frame p line_cell cap f slot buffer state current other (Some line) R (m_phi after).
Proof.
  cbn zeta. intros Linked Map Input F Number Extent Heap Own Called.
  set (ge := Clight.globalenv program) in *. set (ve := reader_stack_env lb fb cb xb) in *.
  destruct (linked_reader_loop_getline program w log pid p f k lb fb cb xb te jm slot before stream old other R
    (Some line) status buffer state current returned Linked Map Input F Extent Heap Own Called)
    as (after & ReadPath & Effect & _ & Space & Fits & Ledger & Owned).
  destruct buffer as [oldcap | a]; [contradiction |].
  pose proof linked_reader_scan as Sites. rewrite Linked in Sites. destruct Sites as (_ & Scan & Label).
  destruct (defmap_callable _ _ _ Scan) as (fn & Scanner & ScanDef).
  apply Genv.find_def_symbol in Label as (label & Symbol & _).
  set (temps := reader_length_temps (Some line) te) in *.
  assert (Number' : PTree.get _line_no temps = Some (size_word number)).
  { unfold temps, reader_length_temps. now rewrite !PTree.gso by discriminate. }
  assert (Width : ssize_line line) by exact (getline_effect_fits _ _ _ _ Effect).
  assert (Available : Zlength (line_bytes line) <= id_size a < Ptrofs.modulus) by exact (conj Fits (proj2 Space)).
  destruct (reader_scan_scheduled ge linked_reader ve temps after (reader_loop_cont k) (config_global ___stringlit_19)
    reader_scan_tail number lb a fn label line w log pid p f state (Vptr cb Ptrofs.zero) slot current other R
    Map Number' (PTree.gss _ _ _) eq_refl eq_refl Scanner ScanDef eq_refl Symbol Width Available Owned)
    as (ScanPath & Nul).
  exists a, label, after. split; [reflexivity | split; [exact Symbol |]].
  split; [|exact (conj Nul (conj Effect (conj Space (conj Fits (conj Ledger Owned)))))].
  eapply (input_path_append ge pid _ _ _ [InputLine pid (Some line) status] [InputMemory pid ScanBytes]).
  - exact ReadPath.
  - exact ScanPath.
Qed.

(* A NUL-free line advances from the real read through memchr and the first
   strtok_r call to the actual inner-loop statement, with the token frame. *)
Theorem linked_reader_loop_starts_tokens program w log pid p f k lb fb cb xb wb te jm slot before stream old other R
    old_context number line status buffer state current returned :
  let ge := Clight.globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let line_cell := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let ctx := Vptr xb Ptrofs.zero in let ds := Vptr wb Ptrofs.zero in
  let temps := reader_length_temps (Some line) te in
  let bs := ConfigNumber.token_bytes line in
  ProgramLink.linked = Some program -> mapping w = None ->
  PTree.get _input te = Some f -> isptr f -> PTree.get _line_no te = Some (size_word number) ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  Genv.find_symbol ge (config_global _whitespace) = Some wb -> ~ In nul line ->
  getline_frame p line_cell cap f slot before stream old other (context_at ctx old_context * delimiters_at ds * R)%logic (m_phi jm) ->
  libc_getline p line_cell cap f before stream old (getline_request line_cell cap f (reader_read_k k ve te) (m_dry jm))
    (Some line) status buffer state current returned ->
  exists a token after, buffer = LiveBuffer a /\ token_call line token /\ heap_matches (line_heap buffer other) after /\
    tokenizer_after line (id_pointer a) ctx ds token (first_word_caller p line_cell cap f slot a state current other line R)
      (m_phi after) /\
    input_path ge pid
      (replace_input_life w log pid p f stream (line_heap before other) (reader_loop_state k ve te (m_dry jm)))
      [InputLine pid (Some line) status; InputMemory pid ScanBytes; InputMemory pid TokenizeWord]
      (replace_input_life w log pid p f state (line_heap buffer other)
        (Clight.State linked_reader (fst reader_token_parts) (Clight.Kseq (snd reader_token_parts) (reader_loop_cont k)) ve
          (token_return_temps true (id_pointer a) token (scan_result_temps number (id_pointer a) bs temps)) (m_dry after))).
Proof.
  cbn zeta. intros Linked Map Input F Number Size Heap Space NoNul Own Called.
  set (frame := (context_at (Vptr xb Ptrofs.zero) old_context * delimiters_at (Vptr wb Ptrofs.zero) * R)%logic) in *.
  destruct (linked_reader_loop_scans_line program w log pid p f k lb fb cb xb te jm slot before stream old other frame
    number line status buffer state current returned Linked Map Input F Number Size Heap Own Called)
    as (a & label & scanned & -> & _ & Scan & Nul & _ & _ & _ & ScannedHeap & ScannedFrame).
  pose proof linked_reader_tokenizer as Sites. rewrite Linked in Sites. destruct Sites as (_ & Token & _).
  destruct (defmap_callable _ _ _ Token) as (fn & FunctionSymbol & FunctionDef).
  destruct (reader_first_word_after_scan (Clight.globalenv program) linked_reader (reader_stack_env lb fb cb xb)
    (reader_length_temps (Some line) te) (reader_loop_cont k) scanned w log pid p f state number (Vptr label Ptrofs.zero)
    lb a (Vptr cb Ptrofs.zero) slot current other line old_context (config_global _whitespace) wb xb fn
    (fst reader_token_parts) (snd reader_token_parts) R _ _ Map (proj2 Nul NoNul) Scan eq_refl eq_refl eq_refl Space
    eq_refl FunctionSymbol FunctionDef ScannedHeap ScannedFrame)
    as (reply & after & Reply & AfterHeap & Owned & Path).
  exists a, reply, after. exact (conj eq_refl (conj Reply (conj AfterHeap (conj Owned Path)))).
Qed.

Definition eof_caller p slot f state current R :=
  (ConfigNumber.errno_at (errno_cell p) current * input_stream_at slot f state * R)%logic.
Definition eof_loop_frame fb xb slots ctxv cfg gv phase R :=
  (data_at Tsh field_array (field_slots [] slots) (Vptr fb Ptrofs.zero) *
   data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * fold_right_sepcon (phase_cells cfg gv phase) * R)%logic.

(* The incoming resources are those of the loop, before the final read.
   The EOF result transfers both the FILE token and live configuration to
   the real caller continuation. The history supplies whole-input validity. *)
Theorem linked_reader_loop_clean_eof_to_close program w log pid p f cfg gv initial stream state lines
    conf records actors entries caller_te caller_k te jm fb lb cb xb slots slot before buffer old current ctxv R returned :
  let ge := Clight.globalenv program in
  let k := parser_cont caller_te caller_k in
  let ve := reader_stack_env lb fb cb xb in
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let phase := AfterHeader conf records actors entries in
  let ids := phase_ids phase in
  ProgramLink.linked = Some program -> mapping w = None ->
  isptr f -> PTree.get MainClight._input caller_te = Some f -> PTree.get MainClight._config caller_te = Some cfg ->
  PTree.get _input te = Some f -> PTree.get _has_config te = Some Vtrue ->
  PTree.get _count te = Some (size_word 0) -> PTree.get _error te = Some nullval ->
  reader_history initial stream lines -> prefix_matches (read_tokens lines) phase ->
  Zlength slots = 6 -> buffer_extent before -> heap_matches (line_heap before ids) jm ->
  getline_frame p line cap f slot before stream old ids (eof_loop_frame fb xb slots ctxv cfg gv phase R) (m_phi jm) ->
  libc_getline p line cap f before stream old (getline_request line cap f (reader_read_k k ve te) (m_dry jm))
    None CleanRead buffer state current returned ->
  exists events after,
    input_path ge pid
      (replace_input_life w log pid p f stream (line_heap before ids) (reader_loop_state k ve te (m_dry jm)))
      (reader_read_events pid None CleanRead state ++ events)
      (replace_input_life w log pid p f state ids (close_callstate f caller_te caller_k Int.zero (m_dry after))) /\
    heap_matches ids after /\
    (heap_ids ids * (fold_right_sepcon (phase_cells cfg gv phase) * eof_caller p slot f state current R))%logic (m_phi after) /\
    exists conf records, Input.valid_input (unread initial) conf records.
Proof.
  cbn zeta. intros Linked Map Stream CallerIn CallerCfg Input Header Count Error History Grammar Sizes Space Heap Owned Called.
  set (phase := AfterHeader conf records actors entries) in *.
  set (ids := phase_ids phase) in *.
  set (k := parser_cont caller_te caller_k) in *.
  set (end_te := status_temps state (reader_length_temps None te)).
  set (frame := eof_loop_frame fb xb slots ctxv cfg gv phase R) in *.
  destruct (linked_reader_loop_getline program w log pid p f k lb fb cb xb te jm slot before stream old ids frame
    None CleanRead buffer state current returned Linked Map Input Stream Space Heap Owned Called)
    as (after_read & ReadPath & Effect & _ & Extent & _ & Ledger & OwnedFrame).
  assert (Bad : PTree.get _t'3 end_te = Some (Val.of_bool (bad_read state))).
  { unfold end_te, status_temps. apply PTree.gss. }
  assert (Preserved : forall id, id <> _t'1 -> id <> _length -> id <> _t'2 -> id <> _t'3 -> id <> _t'4 ->
    PTree.get id end_te = PTree.get id te).
  { intros id X Y A B C. unfold end_te, status_temps, reader_length_temps. rewrite PTree.gso by exact B.
    destruct (at_eof state); unfold ConfigReadStatusStep.assign_result; cbn [indicator_temp];
      now rewrite !PTree.gso by assumption. }
  set (caller := eof_caller p slot f state current R).
  assert (CleanupResources : reader_cleanup_frame fb (Vptr lb Ptrofs.zero) [] slots buffer [] ids
    (data_at Tsh tulong (buffer_capacity buffer) (Vptr cb Ptrofs.zero) *
     data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * (fold_right_sepcon (phase_cells cfg gv phase) * caller))%logic
      (m_phi after_read)).
  { eapply WritevMemory.use_derives; [|exact OwnedFrame].
    unfold frame, caller, eof_loop_frame, eof_caller, getline_return_frame, line_cells, line_heap,
      reader_cleanup_frame, field_release_frame, owned.
    cbn [map fold_right_sepcon getline_buffer_at]. rewrite !app_nil_r. cancel. }
  destruct (linked_read_input_clean_eof_to_close program w log pid p f cfg gv initial stream state lines
    conf records actors entries caller_te caller_k end_te after_read fb lb cb xb slots buffer ctxv caller
    Linked Map Stream CallerIn CallerCfg History Effect Grammar Bad
    ltac:(rewrite Preserved by discriminate; exact Header)
    ltac:(rewrite Preserved by discriminate; exact Count)
    ltac:(rewrite Preserved by discriminate; exact Error) Sizes Extent Ledger CleanupResources)
    as (events & after & ClosedPath & ClosedHeap & CallerResources & Valid).
  exists events, after. split; [|exact (conj ClosedHeap (conj CallerResources Valid))].
  eapply input_path_append; [exact ReadPath |].
  rewrite !app_nil_r in ClosedPath. exact ClosedPath.
Qed.
