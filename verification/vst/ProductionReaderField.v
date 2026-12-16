From Coq Require Import Lia List Relation_Operators Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ProductionConfigImage ProductionReaderImage ConfigClight ConfigOwned ConfigReadStart ConfigReadAssembly ConfigReadCommit ConfigReadCommitStep ConfigReadPrefix ConfigRecordDispatchStep ConfigReadCopyStep ConfigReadFieldStep ConfigReadAdvanceStep
  ConfigReadInvariant ConfigReadOpen ConfigReadTokenLoop ConfigReadWordStep ConfigReadFields ConfigTokenWindow
  ConfigReadEndStep ConfigReadTokenControl ConfigReadTokenizerStep ConfigHeapCalls ConfigLex ConfigTokenMemory ConfigTokenizer
  MainReadParser ProcessCore ProcessInput
  ProductionExecution ProductionReaderEntry ProductionReaderIteration ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigDispatch ConfigLibc ConfigNumber ConfigReadCleanup ConfigReadFlow ConfigTask ConfigWords
  ProductionDiagnostics ProgramLink WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.

Local Lemma selected_field_copy p kind code ve te kont label following word m returned :
  input_memory_call p kind (copy_request code ve te kont label following word m) returned ->
  exists before reply memory,
    kind = DuplicateReaderAllocation before reply /\
    returned = Returnstate (ConfigTask.duplicate_address reply) (copy_cont code ve te kont label following) memory /\
    ConfigLibc.libc_strdup p word m reply memory.
Proof.
  destruct kind; cbn [input_memory_call]; intro Called; inversion Called; subst.
  do 3 eexists. exact (conj eq_refl (conj eq_refl ltac:(eassumption))).
Qed.

(* Consume the actual allocation at an arbitrary field. The failure reply
   reaches the common report site and the success reply reaches the selected
   record arm with the fresh field still owned by the caller. *)
Theorem fair_reader_copies_field points program call run ep opened log k ve te jm fb slots n width label
    sh word bytes err R start :
  let ge := globalenv program in
  let source := State linked_reader (copy_fragment linked_copy_label reader_after_word_copy)
    (reader_token_cont k) ve te (m_dry jm) in
  let p := process None ep (Running source) in
  let ids := allocations (libc (at_state run start)) in
  let frame := (field_error_string label * R)%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep source (at_state run start) -> output_handle (at_state run start) = None ->
  input_stream (libc (at_state run start)) = Some opened -> stream_owner opened = root_pid call ->
  diagnostics (libc (at_state run start)) = Some log ->
  0 <= n < width -> width <= 6 -> Zlength slots = 6 ->
  PTree.get _count te = Some (size_word n) -> PTree.get _expected te = Some (size_word width) ->
  PTree.get _word te = Some word -> PTree.get _fields ve = Some (fb, field_array) ->
  PTree.get _strdup ve = None -> PTree.get linked_copy_label ve = None ->
  Genv.find_symbol ge linked_copy_label = Some label -> readable_share sh -> heap_matches ids jm ->
  copy_frame p fb slots sh word bytes err ids frame (m_phi jm) ->
  exists j reply after e,
    (start < j)%nat /\ reader_events_between run start j [InputMemory (root_pid call) (DuplicateReaderAllocation ids reply)] /\
    single_root call ep (after_reader_field k ve te n width label reply (m_dry after)) (at_state run j) /\
    ConfigTask.duplicate_result ids bytes reply /\ slot_image fb (m_dry jm) (m_dry after) /\ heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
    copied_frame p fb slots n sh word bytes e ids reply frame (m_phi after) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = ConfigTask.duplicate_allocations ids reply /\
    disk_input (at_state run j) = disk_input (at_state run start) /\ disk_output (at_state run j) = disk_output (at_state run start) /\
    output_handle (at_state run j) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Index Width Slots Count Expected Word Fields Shadow Local Symbol Read Heap Own.
  set (ge := globalenv program) in *.
  set (ids := allocations (libc (at_state run start))) in *.
  set (frame := (field_error_string label * R)%logic) in *.
  set (kont := reader_token_cont k).
  set (cont := copy_cont linked_reader ve te kont linked_copy_label reader_after_word_copy).
  set (pending := copy_request linked_reader ve te kont linked_copy_label reader_after_word_copy word (m_dry jm)).
  set (source := State linked_reader (copy_fragment linked_copy_label reader_after_word_copy) kont ve te (m_dry jm)) in *.
  set (caller := process None ep (Running source)) in *.
  assert (Readable : ConfigLibc.dry_cstring (m_dry jm) word bytes).
  { eapply (ConfigLibc.owned_cstring_load jm sh word bytes
      (copy_slots fb slots * ConfigNumber.errno_at ep err * heap_ids ids * frame)%logic); [exact Read|].
    eapply WritevMemory.use_derives; [|exact Own]. unfold copy_frame, dup_resources. cancel. apply VST.msl.seplog.derives_refl. }
  assert (Pointer : isptr word).
  { destruct word; cbn [ConfigLibc.dry_cstring] in Readable; try contradiction; exact I. }
  pose proof linked_reader_copy_symbols as Sites. rewrite Linked in Sites. destruct Sites as (Copy & _).
  destruct (defmap_callable _ _ _ Copy) as (fn & CopySymbol & Function).
  pose proof (reader_copy_reaches_call ge linked_reader ve te kont (m_dry jm) linked_copy_label reader_after_word_copy
    word fn Pointer Word Shadow CopySymbol Function) as Prefix.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Prefix _ At)
    as (request & Reaches & Here & In & Out & Libc & _ & NoOutput & _).
  destruct (ConfigLibc.strdup_dry_success_exists (process None ep (Running pending)) word bytes (m_dry jm) Readable)
    as (allocated & possible & Available).
  assert (Enabled : exists kind ids' returned,
      input_memory_call (process None ep (Running pending)) kind pending returned /\
      input_memory_heaps kind (allocations (libc (at_state run request))) ids').
  { set (current := allocations (libc (at_state run request))).
    exists (DuplicateReaderAllocation current (Some allocated)), (ConfigTask.duplicate_allocations current (Some allocated)),
      (Returnstate (ConfigTask.duplicate_address (Some allocated)) cont possible).
    split; [|split; reflexivity]. cbn [input_memory_call]. unfold pending, copy_request, copy_external.
    now constructor. }
  destruct (fair_reader_memory_reply points program call run ep opened log "strdup"%string _ _ _ _ _ cont
      (m_dry jm) request Linked Exec Fairly eq_refl Here (eq_trans NoOutput Handle) ltac:(now rewrite Libc) Owner
      ltac:(now rewrite Libc) Enabled)
    as (selected & kind & ids' & returned & code & Replies & Seen & Class & Called & Heaps & Returned
      & Rest & Log' & Ledger & In' & Out' & Handle').
  destruct (selected_field_copy _ _ _ _ _ _ _ _ _ _ _ Called) as (before & reply & memory & -> & -> & Selected).
  cbn [input_memory_heaps] in Heaps. destruct Heaps as (AtLedger & ->). rewrite Libc in AtLedger. fold ids in AtLedger. subst before.
  assert (Call : ConfigLibc.libc_strdup caller word (m_dry jm) reply memory).
  { inversion Selected; subst; econstructor; eassumption. }
  destruct (reader_copy_resumes ge caller linked_reader ve te kont jm linked_copy_label label reader_after_word_copy fb slots n
      sh word bytes err ids frame reply memory ltac:(lia) Slots Count Fields Local Symbol Read Heap Own Call)
    as (after & e & Copied & Store & NewHeap & Post & Continue).
  pose proof (reader_field_continues ge k ve te after fb slots n width label sh word bytes caller e ids reply R
    Index Width Count Expected Post) as Decide.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Continue _ Returned)
    as (checked & Checks & Checked & In'' & Out'' & Libc'' & _ & Handle'' & _).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Decide _ Checked)
    as (j & End & Final & In''' & Out''' & Libc''' & _ & Handle''' & _).
  exists j, reply, after, e. split; [lia|]. split.
  - eapply ReaderEventsCons with (at_reply := selected); [lia|exact Class|exact Seen|apply ReaderEventsEmpty].
  - split; [exact Final|]. split; [exact Copied|]. split.
    { assert (FrameImage : image_frame (m_dry jm) memory).
      { destruct reply as [fresh|].
        - exact (proj1 (reader_duplicate_image _ _ _ _ _ Call)).
        - inversion Call as [|before xs final String Err]; subst. unfold set_errno, Mem.storev in Err.
          destruct (errno_cell caller); try discriminate Err. eapply image_scalar_store; [exact Err|constructor]. }
      intros cfg scratch tasks Slot extra Images. eapply reader_slot_store; [exact Store|exact Slot|].
      exact (reader_image_frame _ _ _ _ FrameImage scratch extra Images). }
    split; [exact NewHeap|]. split; [exact Post|].
    rewrite Libc''', Libc'', In''', In'', In', In, Out''', Out'', Out', Out, Handle''', Handle''.
    exact (conj Rest (conj Log' (conj Ledger (conj eq_refl (conj eq_refl Handle'))))).
Qed.

(* Advance the linked inner loop through its real increment statement.
   The same bridge can be used after a partial record or after commit. *)
Theorem fair_reader_tokens_next points program call run ep opened log k ve te jm ptr wb xb rest R n :
  let ge := globalenv program in
  let ds := Vptr wb Ptrofs.zero in let ctx := Vptr xb Ptrofs.zero in
  let ids := allocations (libc (at_state run n)) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (State linked_reader Sskip (reader_token_cont k) ve te (m_dry jm)) (at_state run n) ->
  output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
  stream_owner opened = root_pid call -> diagnostics (libc (at_state run n)) = Some log ->
  isptr ptr -> PTree.get _context ve = Some (xb, uchar_ptr) -> PTree.get _strtok_r ve = None ->
  PTree.get (config_global _whitespace) ve = None -> Genv.find_symbol ge (config_global _whitespace) = Some wb ->
  heap_matches ids jm -> tokenizer_frame rest ptr ctx ptr ds R (m_phi jm) ->
  exists j token after,
    (n < j)%nat /\ reader_events_between run n j [InputMemory (root_pid call) TokenizeWord] /\
    single_root call ep (reader_token_head k ve (token_return_temps false ptr token te) (m_dry after)) (at_state run j) /\
    token_call rest token /\ slot_image xb (m_dry jm) (m_dry after) /\ heap_matches ids after /\ tokenizer_after rest ptr ctx ds token R (m_phi after) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = ids /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Pointer Context Shadow Delim White Heap Own.
  pose proof linked_reader_tokenizer as Sites. rewrite Linked in Sites. destruct Sites as (_ & Tokenizer & _).
  destruct (defmap_callable _ _ _ Tokenizer) as (fn & Symbol & Function).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly
      (reader_token_reaches_increment (globalenv program) k ve te (m_dry jm)) _ At)
    as (request & Reaches & Here & In & Out & Libc & _ & NoOutput & _).
  destruct (fair_reader_tokenizes points program call run ep opened log false linked_reader ve te
      (reader_increment_cont k) jm ptr ptr xb (config_global _whitespace) wb xb fn rest R request
      Linked Exec Fairly Here (eq_trans NoOutput Handle) ltac:(now rewrite Libc) Owner ltac:(now rewrite Libc)
      Pointer ltac:(discriminate) Context Delim White Shadow Symbol Function (fun _ => eq_refl) ltac:(now rewrite Libc) Own)
    as (tokenized & token & after & Later & Events & Returned & Token & Image & Kept & After & Rest & Log' & Alloc' & In' & Out' & Handle').
  assert (Continue : ClightStackInit.ordinary_steps (globalenv program)
      (State linked_reader Sskip (reader_increment_cont k) ve (token_return_temps false ptr token te) (m_dry after))
      (reader_token_head k ve (token_return_temps false ptr token te) (m_dry after))).
  { unfold reader_token_head, reader_increment_cont. rewrite (proj1 reader_token_control_generated) at 1.
    eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_skip_loop2|apply Relation_Operators.rt1n_refl]. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Continue _ Returned)
    as (j & End & Final & In'' & Out'' & Libc'' & _ & Handle'' & _).
  exists j, token, after. split; [lia|]. split.
  - replace [InputMemory (root_pid call) TokenizeWord] with ([InputMemory (root_pid call) TokenizeWord] ++ []) by now rewrite app_nil_r.
    eapply reader_events_append with (middle := tokenized); [lia| |apply ReaderEventsEmpty].
    eapply reader_events_prepend_silent with (middle := request); [lia|exact Events].
  - split; [exact Final|]. split; [exact Token|]. split; [exact Image|]. rewrite Libc in Kept, Alloc'.
    split; [exact Kept|]. split; [exact After|].
    rewrite Libc'', In'', Out'', Handle'', In', In, Out', Out.
    exact (conj Rest (conj Log' (conj Alloc' (conj eq_refl (conj eq_refl Handle'))))).
Qed.

(* The short-record branch makes progress in the actual loop. The copied
   field extends the pending record and the next word comes from a strictly
   smaller suffix of the same line. *)
Theorem fair_reader_short_record_next points program call run ep opened log k ve te jm fb saved old tail
    a i line walked skip raw more wb xb phase expected label errno ids fresh R n :
  let ge := globalenv program in
  let ds := Vptr wb Ptrofs.zero in let ctx := Vptr xb Ptrofs.zero in
  let filled := saved ++ [saved_field fresh raw] in
  let width := choose_new (Zlength saved) expected (grammar_width phase (saved_word (saved_field fresh raw))) in
  let ptr := line_address a (i + span_advance skip raw more) in
  let rest := span_tail more in
  let live := ids ++ [fresh] in
  let temps := advanced_count_temps (tested_copy_temps te (Some fresh)) (Zlength saved) in
  let source := after_reader_field k ve te (Zlength saved) width label (Some fresh) (m_dry jm) in
  let p := process None ep (Running source) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep source (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = root_pid call ->
  diagnostics (libc (at_state run n)) = Some log -> allocations (libc (at_state run n)) = live ->
  PTree.get _context ve = Some (xb, uchar_ptr) -> PTree.get _strtok_r ve = None ->
  PTree.get (config_global _whitespace) ve = None -> Genv.find_symbol ge (config_global _whitespace) = Some wb ->
  Zlength line + 1 <= id_size a < Ptrofs.modulus ->
  line_cursor line i walked (span_input skip raw more) -> token_call (span_input skip raw more) (span_reply skip raw more) ->
  pending_fields phase saved expected -> 0 < width -> Zlength filled < width ->
  well_saved saved -> fields_extent saved (old :: tail) -> saved_extent (saved_field fresh raw) -> heap_matches live jm ->
  copied_frame p fb (field_slots (map storage saved) (old :: tail)) (Zlength saved) Tsh
    (line_address a (i + Zlength skip)) (ConfigNumber.token_bytes raw) errno ids (Some fresh)
    (saved_texts saved * copied_word_frame a i skip raw more ctx ds R)%logic (m_phi jm) ->
  pending_fields phase filled width /\ well_saved filled /\ fields_extent filled tail /\
  line_cursor line (i + span_advance skip raw more) (walked ++ [string_of_list_ascii raw]) rest /\
  Zlength rest < Zlength (span_input skip raw more) /\
  exists j token after,
    (n < j)%nat /\ reader_events_between run n j [InputMemory (root_pid call) TokenizeWord] /\
    single_root call ep (reader_token_head k ve (token_return_temps false ptr token temps) (m_dry after)) (at_state run j) /\
    token_call rest token /\ heap_matches live after /\
    tokenizer_after rest ptr ctx ds token (ready_next_fields p fb filled tail errno live a (i + span_advance skip raw more) R) (m_phi after) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = live /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Alloc Context Shadow Delim White Fits Cursor Token
    Pending Width Short Saved Slots Extent Heap Own.
  destruct (short_record_cursor_and_fields phase saved expected ids fresh old tail line i walked skip raw more
    Cursor Token Pending Width Short Saved Slots Extent) as (NewPending & NewSaved & Fields & Advance & Shrinks & Skip & LiveWord).
  refine (conj NewPending (conj NewSaved (conj Fields (conj Advance (conj Shrinks _))))).
  unfold after_reader_field, reader_after_count_test in At. rewrite Skip in At.
  destruct Cursor as (Start & End & _ & _).
  pose proof (copied_word_owns_next_cursor _ jm fb saved old tail errno ids a i skip raw more
    (Vptr xb Ptrofs.zero) (Vptr wb Ptrofs.zero) R fresh Start ltac:(lia) LiveWord Own) as Frame.
  destruct (fair_reader_tokens_next points program call run ep opened log k ve _ jm
      (line_address a (i + span_advance skip raw more)) wb xb (span_tail more) _ n
      Linked Exec Fairly At Handle Open Owner Log I Context Shadow Delim White ltac:(now rewrite Alloc) Frame)
    as (j & token & after & Later & Events & Final & Lex & _ & Kept & After & Rest & Log' & Ledger & In & Out & Handle').
  rewrite Alloc in Kept, Ledger.
  exists j, token, after. exact (conj Later (conj Events (conj Final (conj Lex (conj Kept
    (conj After (conj Rest (conj Log' (conj Ledger (conj In (conj Out Handle'))))))))))).
Qed.

(* The full-width successor uses the same saved words to enter the linked
   setup, delay, or task handler of the production program. *)
Theorem fair_reader_dispatches_record points program call run ep k ve te m cfg fb phase saved fresh expected label other n :
  let width := choose_new (Zlength saved) expected (grammar_width phase (saved_word fresh)) in
  let live := saved ++ [fresh] in
  let temps := advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved) in
  let source := after_reader_field k ve te (Zlength saved) width label (Some (storage fresh)) m in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep source (at_state run n) ->
  PTree.get commit_site ve = None -> PTree.get _fields ve = Some (fb, field_array) ->
  PTree.get _config te = Some cfg -> isptr cfg ->
  pending_fields phase saved expected -> 0 < width -> Zlength live = width ->
  exists j req, (n <= j)%nat /\ reader_request phase req /\ ConfigDispatch.words req = map saved_word live /\
    width = ConfigDispatch.width req /\ task_other_matches req other /\
    single_root call ep (Callstate (Ctypes.Internal (linked_handler req)) [cfg; Vptr fb Ptrofs.zero]
      (handler_cont req cfg fb (commit_cont ve temps k)) m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  cbn zeta. intros Linked Exec Fairly At Local Fields Config Ptr Pending Width Full.
  destruct (reader_full_record_parser_prefix program k ve te m cfg fb phase saved fresh expected label other
    Linked Local Fields Config Ptr Pending Width Full) as (req & Required & Words & WidthEq & Ledger & Enter).
  pose proof (record_dispatch_selects_handler program req cfg fb
    (commit_cont ve (advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved)) k)
    m Linked Ptr) as Dispatch.
  assert (Path : ClightStackInit.ordinary_steps (globalenv program)
      (after_reader_field k ve te (Zlength saved)
        (choose_new (Zlength saved) expected (grammar_width phase (saved_word fresh))) label (Some (storage fresh)) m)
      (Callstate (Ctypes.Internal (linked_handler req)) [cfg; Vptr fb Ptrofs.zero]
        (handler_cont req cfg fb (commit_cont ve
          (advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved)) k)) m)).
  { apply Operators_Properties.clos_rt_rt1n. eapply rt_trans; apply Operators_Properties.clos_rt1n_rt.
    - exact Enter.
    - exact Dispatch. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Path _ At)
    as (j & End & Final & Frame).
  exists j, req. exact (conj End (conj Required (conj Words (conj WidthEq (conj Ledger (conj Final Frame)))))).
Qed.

Theorem fair_reader_checks_handler_reply points program call run ep gv req reply cfg fb k ve te m (failed : bool) n :
  let commit := commit_cont ve te k in
  let result := ConfigDispatch.record_result gv reply in
  let final := if failed then Clight.State linked_reader ConfigReadFlow.reader_report
      (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve (committed_reply_temps te result) m
    else Clight.State linked_reader record_release (reader_token_cont k) ve (committed_success_temps te) m in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  ConfigDispatch.record_reply_ok req reply -> handler_reply_addresses (globalenv program) gv reply ->
  pointer_test m result failed ->
  single_root call ep (Returnstate (handler_result gv reply) (handler_cont req cfg fb commit) m) (at_state run n) ->
  exists j, (n <= j)%nat /\ single_root call ep final (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  cbn zeta. intros Linked Exec Fairly Reply Addresses Pointer At.
  eapply fair_single_root_follows_ordinary_steps; [exact Linked | exact Exec | exact Fairly | | exact At].
  apply Operators_Properties.clos_rt_rt1n. eapply rt_trans; apply Operators_Properties.clos_rt1n_rt.
  - exact (record_dispatch_returns_reply (globalenv program) gv req reply cfg fb (commit_cont ve te k) m Reply Addresses).
  - apply reader_checks_record_reply. exact Pointer.
Qed.
