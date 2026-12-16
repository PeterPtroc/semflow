From Coq Require Import Lia List Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ProductionConfigImage ProductionReaderImage ConfigClight ConfigLineInput ConfigGetline ConfigGetlineBuffer ConfigGetlineCall
  ConfigReadGetlineStep ConfigReadCheckedStep ConfigReadStatusStep ConfigReadEndStep ConfigReadEntryStep
  ConfigReadFlow ConfigReadIterationStep ConfigReadScanStep ConfigReadStack ConfigReadStart ConfigReadTokenizerStep
  ConfigHeapCalls ConfigLex ConfigOwned ConfigScan ConfigTokenMemory ConfigTokenizer
  MainReadParser ProcessCore ProcessInput
  ProductionExecution ProductionReaderEntry ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigCompareMemory ConfigHeap ConfigId ConfigLibc
  ConfigNumber ConfigNumberMemory ConfigWords ProductionDiagnostics ProductionInput ProgramLink WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Local Lemma reader_loop_requests_getline program f k lb fb cb xb te m :
  let ge := globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  ProgramLink.linked = Some program -> PTree.get _input te = Some f -> isptr f ->
  ClightStackInit.ordinary_steps ge (reader_loop_state k ve te m)
    (getline_request (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f (reader_read_k k ve te) m).
Proof.
  cbn zeta. intros Linked Input Pointer.
  pose proof linked_reader_stdio as Sites. rewrite Linked in Sites. destruct Sites as (_ & Get & _).
  destruct (defmap_callable _ _ _ Get) as (fn & Symbol & Function).
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
  - apply reader_loop_enters_read.
  - rewrite (proj1 reader_iteration_generated). eapply next; [apply ClightLocal.step_seq|].
    unfold reader_read_k. eapply enters_generated_getline with (fn := fn); try assumption; reflexivity.
Qed.

Local Lemma reader_getline_resumes_guard ge k ve te m reply stream :
  reply_fits reply ->
  ClightStackInit.ordinary_steps ge (Returnstate (getline_value reply) (reader_read_k k ve te) m)
    (match reply with
     | Some _ => reader_after_read k ve te reply stream m
     | None => State linked_reader file_status_fragment
         (status_cont (end_handler config_global) reader_after_length (reader_loop_cont k)) ve
         (reader_length_temps reply te) m
     end).
Proof.
  intro Fit. apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
  - apply getline_return_assigns_length.
  - pose proof (checked_after_return ge linked_reader (reader_loop_cont k) ve
      (reader_length_temps reply te) m (end_handler config_global) reader_after_length reply Fit
      (PTree.gss _ _ _)) as Guard.
    now destruct reply.
Qed.

Local Lemma resize_line_image before m buffer after :
  resize_line_buffer before m buffer after -> image_frame m after.
Proof.
  intro Resize. destruct Resize; try (now intros d b0 Before).
  - eapply image_allocate; eassumption.
  - eapply image_join; [eapply image_free|eapply image_allocate]; eassumption.
Qed.

Local Lemma line_bytes_image buffer bytes m after :
  write_line_prefix buffer bytes m = Some after -> image_frame m after.
Proof.
  destruct bytes as [|c bytes]; cbn [write_line_prefix]; intro Write.
  - injection Write as <-. now intros d b Before.
  - destruct buffer; [discriminate Write|]. eapply image_storebytes; [exact Write|].
    clear Write. induction (c :: bytes); constructor; [constructor|assumption].
Qed.

Local Lemma getline_slot_image p lb cb f before stream old k m reply status fitted rest current after :
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  libc_getline p line cap f before stream old (getline_request line cap f k m) reply status fitted rest current
    (Returnstate (getline_value reply) k after) -> slot_image lb m after.
Proof.
  cbn zeta. intro Call. inversion Call as [kont start m1 m2 m3 m4 m5 result kind buffer state bytes err
    Line Cap Err Effect Code Resize Fit Payload Write Ptr Capacity Errno]; subst.
  assert (Prefix : image_frame m m2).
  { eapply image_join; [eapply resize_line_image; exact Resize|eapply line_bytes_image; exact Write]. }
  assert (Tail : image_frame m3 after).
  { eapply image_join.
    - eapply image_scalar_store; [exact Capacity|destruct fitted; constructor].
    - unfold Mem.storev in Errno. destruct (errno_cell p); try discriminate Errno.
      eapply image_scalar_store; [exact Errno|constructor]. }
  intros cfg scratch tasks Slot extra Images. apply (reader_image_frame _ _ _ _ Tail).
  eapply reader_slot_store; [exact Ptr|exact Slot|]. now apply (reader_image_frame _ _ _ _ Prefix).
Qed.

(* Run the generated loop prefix and read guard on an arbitrary iteration.
   The result is the actual scanner entry or end handler with the same
   owned postcondition and FILE state as the selected libc reply. *)
Theorem fair_reader_loop_reads points program call run ep opened log k lb fb cb xb te jm slot buffer old other R n :
  let ve := reader_stack_env lb fb cb xb in
  let f := stream_pointer opened in
  let initial := stream_state opened in
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let pending := getline_request line cap f (reader_read_k k ve te) (m_dry jm) in
  let p := process None ep (Running pending) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (reader_loop_state k ve te (m_dry jm)) (at_state run n) ->
  output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
  stream_owner opened = root_pid call -> diagnostics (libc (at_state run n)) = Some log ->
  allocations (libc (at_state run n)) = line_heap buffer other ->
  PTree.get _input te = Some f -> isptr f -> (at_eof initial = true -> unread initial = []) ->
  buffer_extent buffer -> heap_matches (line_heap buffer other) jm ->
  getline_frame p line cap f slot buffer initial old other R (m_phi jm) ->
  exists j payload status fitted rest current after,
    (n < j)%nat /\ reader_events_between run n j (reader_read_events (root_pid call) payload status rest) /\
    single_root call ep (reader_after_read k ve te payload rest (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = Some (open_input (root_pid call) f (stream_descriptor opened) (stream_attributes opened) rest) /\
    allocations (libc (at_state run j)) = line_heap fitted other /\ diagnostics (libc (at_state run j)) = Some log /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None /\
    slot_image lb (m_dry jm) (m_dry after) /\ getline_effect initial payload rest status /\ getline_errno status old current /\
    buffer_extent fitted /\ getline_buffer_fits payload fitted /\ heap_matches (line_heap fitted other) after /\
    getline_return_frame p line cap f slot fitted rest current other payload R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Root Handle Open Owner Log Alloc Input Pointer Coherent Extent Heap Own.
  set (ve := reader_stack_env lb fb cb xb) in *.
  set (f := stream_pointer opened) in *.
  pose proof (reader_loop_requests_getline program f k lb fb cb xb te (m_dry jm) Linked Input Pointer) as Enter.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Enter _ Root)
    as (pending & Reaches & Here & In & Out & Libc & _ & NoOutput & _).
  destruct (fair_reader_getline_reply points program call run ep opened log (reader_read_k k ve te)
    (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) jm slot buffer old other R pending
    Linked Exec Fairly Here (eq_trans NoOutput Handle) ltac:(now rewrite Libc) Owner ltac:(now rewrite Libc)
    ltac:(now rewrite Libc) Coherent Extent Heap Own)
    as (reply & payload & status & fitted & rest & current & after & code & Replies & Action & Class & Returned
      & Rest & Ledger & Called & Effect & Errno & Space & Fits & Heap' & Frame & Log' & In' & Out' & Handle').
  pose proof (reader_getline_resumes_guard (globalenv program) k ve te (m_dry after) payload rest
    (getline_effect_fits _ _ _ _ Effect)) as Guard.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Guard _ Returned)
    as (checked & Checks & Checked & In'' & Out'' & Libc'' & _ & Handle'' & _).
  assert (Continues : exists j, (checked <= j)%nat /\
      single_root call ep (reader_after_read k ve te payload rest (m_dry after)) (at_state run j) /\
      single_root_resources (at_state run checked) (at_state run j) /\
      reader_events_between run (S reply) j (match payload with Some _ => [] | None => status_events (root_pid call) rest end)).
  { destruct payload as [bytes|].
    - exists checked. split; [lia|]. split; [exact Checked|]. split; [repeat split|apply ReaderEventsEmpty].
    - pose proof linked_reader_stdio as Sites. rewrite Linked in Sites. destruct Sites as (_ & _ & Eof & Err).
      assert (EofResolves : indicator_resolves (globalenv program) ve EndOfFile).
      { split; [reflexivity|now apply defmap_callable]. }
      assert (ErrResolves : indicator_resolves (globalenv program) ve InputError).
      { split; [reflexivity|now apply defmap_callable]. }
      set (next_stream := open_input (root_pid call) f (stream_descriptor opened) (stream_attributes opened) rest).
      assert (ReadInput : PTree.get _input (reader_length_temps None te) = Some f).
      { unfold reader_length_temps. now rewrite !PTree.gso by discriminate. }
      destruct (fair_reader_follows_status points program call run ep next_stream log linked_reader ve
        (status_cont (end_handler config_global) reader_after_length (reader_loop_cont k))
        (reader_length_temps None te) (m_dry after) Linked Exec Fairly eq_refl Pointer eq_refl ReadInput
        EofResolves ErrResolves checked Checked (eq_trans Handle'' Handle') ltac:(now rewrite Libc'') ltac:(now rewrite Libc''))
        as (j & End & Final & Resources & Events).
      assert (Continue : ClightStackInit.ordinary_steps (globalenv program) _ _)
        by (eapply next; [apply ClightLocal.step_skip_seq|apply done]).
      destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Continue _ Final)
        as (finish & Finishes & Ready & Resources').
      exists finish. split; [lia|]. split; [exact Ready|]. split.
      + destruct Resources as (A & B & C & D & E & F & G & H), Resources' as (A' & B' & C' & D' & E' & F' & G' & H').
        repeat split; congruence.
      + replace (status_events (root_pid call) rest) with (status_events (root_pid call) rest ++ []) by now rewrite app_nil_r.
        eapply reader_events_append with (middle := j); [lia| |apply ReaderEventsEmpty].
        eapply reader_events_prepend_silent with (middle := checked); [lia|exact Events]. }
  destruct Continues as (j & End & Ready & (In''' & Out''' & Libc''' & _ & Handle''' & _) & Events).
  exists j, payload, status, fitted, rest, current, after. split; [lia|]. split.
  - unfold reader_read_events. eapply ReaderEventsCons with (at_reply := reply); [lia|exact Class|exact Action|exact Events].
  - split; [exact Ready|].
    rewrite Libc''', Libc'', In''', In'', In', In, Out''', Out'', Out', Out, Handle''', Handle''.
    pose proof (getline_slot_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Called) as Image.
    exact (conj Rest (conj Ledger (conj Log' (conj eq_refl (conj eq_refl (conj Handle'
      (conj Image (conj Effect (conj Errno (conj Space (conj Fits (conj Heap' Frame)))))))))))).
Qed.

Local Lemma scan_memory_kind p kind b ofs n k m returned :
  input_memory_call p kind (memchr_request (Vptr b ofs) n k m) returned -> kind = ScanBytes.
Proof. destruct kind; cbn [input_memory_call]; try reflexivity; inversion 1. Qed.

(* The positive read receipt supplies the exact bytes and line cell for
   memchr. Consume the selected production call before using the existing
   guard proof to decide whether to tokenize or reject the line. *)
Theorem fair_reader_scans_line points program call run ep opened log k lb fb cb xb te jm slot fitted current other R n number line :
  let ge := globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let f := stream_pointer opened in
  let temps := reader_length_temps (Some line) te in
  let start := reader_after_read k ve te (Some line) (stream_state opened) (m_dry jm) in
  let p := process None ep (Running start) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep start (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = root_pid call ->
  diagnostics (libc (at_state run n)) = Some log -> allocations (libc (at_state run n)) = line_heap fitted other ->
  PTree.get _line_no te = Some (size_word number) -> ssize_line line -> buffer_extent fitted ->
  getline_buffer_fits (Some line) fitted ->
  getline_return_frame p (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f slot fitted
    (stream_state opened) current other (Some line) R (m_phi jm) ->
  exists j a label,
    (n < j)%nat /\ fitted = LiveBuffer a /\ Genv.find_symbol ge (config_global ___stringlit_19) = Some label /\
    reader_events_between run n j [InputMemory (root_pid call) ScanBytes] /\
    single_root call ep
      (after_scan linked_reader (reader_loop_cont k) ve temps (m_dry jm) (Vptr label Ptrofs.zero)
        reader_scan_tail number (id_pointer a) (ConfigNumber.token_bytes line)) (at_state run j) /\
    (first_zero (ConfigNumber.token_bytes line) = None <-> ~ In ConfigLex.nul line) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = line_heap fitted other /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    output_handle (at_state run j) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Alloc Number Size Space Fits Own.
  set (ge := globalenv program) in *.
  set (ve := reader_stack_env lb fb cb xb) in *.
  set (temps := reader_length_temps (Some line) te) in *.
  set (bs := ConfigNumber.token_bytes line) in *.
  destruct fitted as [cap|a]; [contradiction|].
  assert (Extent : Zlength (line_bytes line) <= id_size a < Ptrofs.modulus) by exact (conj Fits (proj2 Space)).
  assert (Payload : (WritevMemory.byte_array Tsh bs (id_pointer a) * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold getline_return_frame.
    cbn [getline_buffer_at]. rewrite getline_payload_for_scan by exact Extent. unfold bs. cancel. }
  assert (Width : Zlength bs <= Int64.max_unsigned).
  { unfold bs, ssize_line in *. rewrite ConfigId.token_length. rep_lia. }
  pose proof (getline_live_pointer _ _ _ _ _ _ _ _ _ _ _ _ Own) as Load.
  pose proof linked_reader_scan as Sites. rewrite Linked in Sites. destruct Sites as (_ & Scan & Label).
  destruct (defmap_callable _ _ _ Scan) as (fn & Scanner & ScanDef).
  apply Genv.find_def_symbol in Label as (label & Symbol & _).
  assert (Number' : PTree.get _line_no temps = Some (size_word number)).
  { unfold temps, reader_length_temps. now rewrite !PTree.gso by discriminate. }
  destruct a as [b len]. cbn [id_pointer] in *.
  set (cont := scan_cont linked_reader (reader_loop_cont k) ve temps (config_global ___stringlit_19)
    reader_scan_tail number (Vptr b Ptrofs.zero)).
  set (len_word := Int64.repr (Zlength bs)).
  set (pending := memchr_request (Vptr b Ptrofs.zero) len_word cont (m_dry jm)).
  assert (Prefix : ClightStackInit.ordinary_steps ge
      (reader_after_read k ve te (Some line) (stream_state opened) (m_dry jm)) pending).
  { cbn [reader_after_read]. rewrite reader_scan_generated. unfold pending, cont, len_word, bs.
    eapply reader_scan_reaches_call; try eassumption; try reflexivity. apply PTree.gss. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Prefix _ At)
    as (request & Reaches & Here & In & Out & Libc & _ & NoOutput & _).
  assert (Enabled : exists kind ids' returned,
      input_memory_call (process None ep (Running pending)) kind pending returned /\
      input_memory_heaps kind (allocations (libc (at_state run request))) ids').
  { exists ScanBytes, (allocations (libc (at_state run request))),
      (Returnstate (scan_result (Vptr b Ptrofs.zero) bs) cont (m_dry jm)).
    split; [|reflexivity]. cbn [input_memory_call]. unfold pending, len_word.
    eapply memchr_dry_from_owned; [apply readable_share_top|exact Width|exact Payload]. }
  destruct (fair_reader_memory_reply points program call run ep opened log "memchr"%string _ _ _ _ _ cont
      (m_dry jm) request Linked Exec Fairly eq_refl Here (eq_trans NoOutput Handle) ltac:(now rewrite Libc) Owner
      ltac:(now rewrite Libc) Enabled)
    as (reply & kind & ids' & returned & code & Replies & Seen & Class & Called & Heaps & Returned
      & Rest & Log' & Ledger & In' & Out' & Handle').
  unfold pending in Called.
  pose proof (scan_memory_kind _ _ _ _ _ _ _ _ Called) as Kind. subst kind.
  cbn [input_memory_heaps] in Heaps. subst ids'.
  cbn [input_memory_call] in Called.
  pose proof (memchr_call_exact jm Tsh bs b Ptrofs.zero cont VST.msl.seplog.TT
    returned readable_share_top Width Payload Called) as Result.
  subst returned.
  pose proof (reader_scan_resumes ge linked_reader ve temps jm (reader_loop_cont k) (config_global ___stringlit_19)
    reader_scan_tail number b Ptrofs.zero bs label VST.msl.seplog.TT eq_refl Symbol Payload) as Continue.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Continue _ Returned)
    as (j & End & Final & In'' & Out'' & Libc'' & _ & Handle'' & _).
  exists j, (id_allocation b len), label. split; [lia|]. split; [reflexivity|]. split; [exact Symbol|]. split.
  - eapply ReaderEventsCons with (at_reply := reply); [lia|exact Class|exact Seen|apply ReaderEventsEmpty].
  - split; [exact Final|]. split.
    + unfold bs. now rewrite first_zero_absent, zero_in_line_bytes.
    + rewrite Libc'', In'', Out'', Handle'', Ledger, Libc, In', In, Out', Out.
      exact (conj Rest (conj Log' (conj Alloc (conj eq_refl (conj eq_refl Handle'))))).
Qed.

Local Lemma token_memory_kind p kind arg delims ctx k m returned :
  input_memory_call p kind (strtok_request arg delims ctx k m) returned -> kind = TokenizeWord.
Proof. destruct kind; cbn [input_memory_call]; try reflexivity; inversion 1. Qed.

Local Lemma token_slot_image arg ds xb k m v cont after :
  strtok_call (strtok_request arg ds (Vptr xb Ptrofs.zero) k m) (Returnstate v cont after) ->
  slot_image xb m after.
Proof.
  intro Call. inversion Call as [before mid final a delims ctx ptr kont rest reply Context Input Delim Token Write Store]; subst.
  assert (Frame : image_frame m mid).
  { destruct reply; cbn [delimiter_write] in Write; try (injection Write as <-; now intros d b Before).
    unfold Mem.storev in Write. destruct (pointer_at _ _) eqn:Addr; try discriminate Write.
    eapply image_scalar_store; [exact Write|constructor]. }
  intros cfg scratch tasks At extra Images. eapply reader_slot_store; [exact Store|exact At|].
  exact (reader_image_frame _ _ _ _ Frame scratch extra Images).
Qed.

(* The same proof consumes the selected first and subsequent strtok_r
   replies. The token contract preserves the heap and exposes the new
   context and residual text on the actual resulting dry memory. *)
Theorem fair_reader_tokenizes points program call run ep opened log first code ve te k jm
    ptr old lb ws wb xb fn rest R n :
  let ge := globalenv program in
  let ds := Vptr wb Ptrofs.zero in let ctx := Vptr xb Ptrofs.zero in
  let source := State code (tokenizer_fragment first ws) k ve te (m_dry jm) in
  let ids := allocations (libc (at_state run n)) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep source (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = root_pid call ->
  diagnostics (libc (at_state run n)) = Some log ->
  isptr ptr -> (first = true -> PTree.get _line ve = Some (lb, uchar_ptr) /\
    Mem.loadv Mptr (m_dry jm) (Vptr lb Ptrofs.zero) = Some ptr) ->
  PTree.get _context ve = Some (xb, uchar_ptr) -> PTree.get ws ve = None -> Genv.find_symbol ge ws = Some wb ->
  PTree.get _strtok_r ve = None -> Genv.find_symbol ge _strtok_r = Some fn ->
  Genv.find_funct_ptr ge fn = Some tokenizer_external ->
  (first = false -> old = ptr) -> heap_matches ids jm -> tokenizer_frame rest ptr ctx old ds R (m_phi jm) ->
  exists j token after,
    (n < j)%nat /\ reader_events_between run n j [InputMemory (root_pid call) TokenizeWord] /\
    single_root call ep (State code Sskip k ve (token_return_temps first ptr token te) (m_dry after)) (at_state run j) /\
    token_call rest token /\ slot_image xb (m_dry jm) (m_dry after) /\ heap_matches ids after /\ tokenizer_after rest ptr ctx ds token R (m_phi after) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = ids /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Pointer Line Context Delim Whitespace Shadow Symbol Function Saved Heap Own.
  set (ds := Vptr wb Ptrofs.zero) in *.
  set (ctx := Vptr xb Ptrofs.zero) in *.
  set (cont := token_call_cont first code ve te ptr k).
  set (arg := if first then ptr else nullval).
  set (pending := strtok_request arg ds ctx cont (m_dry jm)).
  pose proof (reader_tokenizer_reaches_call (globalenv program) first code ve te k (m_dry jm) ptr lb ws wb xb fn
    Pointer Line Context Delim Whitespace Shadow Symbol Function) as Prefix.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Prefix _ At)
    as (request & Reaches & Here & In & Out & Libc & _ & NoOutput & _).
  destruct (strtok_enabled jm first rest ptr ctx old ds R cont Saved Own) as (possible & CanCall).
  assert (Enabled : exists kind ids' returned,
      input_memory_call (process None ep (Running pending)) kind pending returned /\
      input_memory_heaps kind (allocations (libc (at_state run request))) ids').
  { exists TokenizeWord, (allocations (libc (at_state run request))), possible. exact (conj CanCall eq_refl). }
  destruct (fair_reader_memory_reply points program call run ep opened log "strtok_r"%string _ _ _ _ _ cont
      (m_dry jm) request Linked Exec Fairly eq_refl Here (eq_trans NoOutput Handle) ltac:(now rewrite Libc) Owner
      ltac:(now rewrite Libc) Enabled)
    as (reply & kind & ids' & returned & code' & Replies & Seen & Class & Called & Heaps & Returned
      & Rest & Log' & Ledger & In' & Out' & Handle').
  pose proof (token_memory_kind _ _ _ _ _ _ _ _ Called) as Kind. subst kind.
  cbn [input_memory_heaps] in Heaps. subst ids'.
  destruct (tokenizer_reply_preserves_heap jm first rest ptr ctx old ds R cont _ returned Saved Heap Own Called)
    as (token & after & Token & -> & Heap' & Frame).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly
      (token_return_assigns_word (globalenv program) first code ve te k (m_dry after) ptr token) _ Returned)
    as (j & End & Final & In'' & Out'' & Libc'' & _ & Handle'' & _).
  exists j, token, after. split; [lia|]. split.
  - eapply ReaderEventsCons with (at_reply := reply); [lia|exact Class|exact Seen|apply ReaderEventsEmpty].
  - split; [exact Final|]. split; [exact Token|]. split; [eapply token_slot_image; exact Called|]. split; [exact Heap'|]. split; [exact Frame|].
    rewrite Libc'', In'', Out'', Handle'', Ledger, Libc, In', In, Out', Out.
    exact (conj Rest (conj Log' (conj eq_refl (conj eq_refl (conj eq_refl Handle'))))).
Qed.

(* The no-NUL branch transfers the getline allocation, context cell and
   delimiters to the first tokenizer call at the actual inner-loop entry. *)
Theorem fair_reader_starts_tokens points program call run ep opened log k lb fb cb xb wb te jm slot a current
    other R n number line old label :
  let ge := globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let ptr := id_pointer a in let cell := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let ctx := Vptr xb Ptrofs.zero in let ds := Vptr wb Ptrofs.zero in
  let bs := ConfigNumber.token_bytes line in let temps := reader_length_temps (Some line) te in
  let token_te := scan_result_temps number ptr bs temps in
  let loop := fst reader_token_parts in let check := snd reader_token_parts in
  let source := after_scan linked_reader (reader_loop_cont k) ve temps (m_dry jm) label reader_scan_tail number ptr bs in
  let p := process None ep (Running source) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep source (at_state run n) -> output_handle (at_state run n) = None ->
  input_stream (libc (at_state run n)) = Some opened -> stream_owner opened = root_pid call ->
  diagnostics (libc (at_state run n)) = Some log -> allocations (libc (at_state run n)) = line_heap (LiveBuffer a) other ->
  Genv.find_symbol ge (config_global _whitespace) = Some wb -> first_zero bs = None ->
  heap_matches (line_heap (LiveBuffer a) other) jm ->
  getline_return_frame p cell cap (stream_pointer opened) slot (LiveBuffer a) (stream_state opened) current other (Some line)
    (context_at ctx old * delimiters_at ds * R)%logic (m_phi jm) ->
  exists j token after,
    (n < j)%nat /\ reader_events_between run n j [InputMemory (root_pid call) TokenizeWord] /\
    single_root call ep (State linked_reader loop (Kseq check (reader_loop_cont k)) ve
      (token_return_temps true ptr token token_te) (m_dry after)) (at_state run j) /\
    token_call line token /\ slot_image xb (m_dry jm) (m_dry after) /\ heap_matches (line_heap (LiveBuffer a) other) after /\
    tokenizer_after line ptr ctx ds token (first_word_caller p cell cap (stream_pointer opened) slot a
      (stream_state opened) current other line R) (m_phi after) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = line_heap (LiveBuffer a) other /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None.
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Alloc White Scan Heap Own.
  set (ve := reader_stack_env lb fb cb xb) in *.
  set (ptr := id_pointer a) in *.
  set (bs := ConfigNumber.token_bytes line) in *.
  set (temps := reader_length_temps (Some line) te) in *.
  set (token_te := scan_result_temps number ptr bs temps) in *.
  set (kont := Kseq (fst reader_token_parts) (Kseq (snd reader_token_parts) (reader_loop_cont k))).
  match type of At with single_root _ _ ?start _ => set (source := start) in * end.
  assert (Prefix : ClightStackInit.ordinary_steps (globalenv program) source
      (State linked_reader (tokenizer_fragment true (config_global _whitespace)) kont ve token_te (m_dry jm))).
  { unfold source, after_scan. fold token_te. rewrite Scan. unfold reader_scan_tail, tokenizer_tail, kont.
    eapply next; [apply ClightLocal.step_seq|]. eapply next; [apply ClightLocal.step_seq|apply done]. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Prefix _ At)
    as (request & Reaches & Here & In & Out & Libc & _ & NoOutput & _).
  assert (NoNul : ~ List.In ConfigLex.nul line).
  { unfold bs in Scan. now rewrite first_zero_absent, zero_in_line_bytes in Scan. }
  pose proof (first_word_owns_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NoNul Own) as Frame.
  pose proof (getline_live_pointer _ _ _ _ _ _ _ _ _ _ _ _ Own) as Load.
  pose proof linked_reader_tokenizer as Sites. rewrite Linked in Sites. destruct Sites as (_ & Tokenizer & _).
  destruct (defmap_callable _ _ _ Tokenizer) as (fn & Symbol & Function).
  assert (Pointer : isptr ptr) by (unfold ptr; destruct a; exact I).
  assert (Ledger : heap_matches (allocations (libc (at_state run request))) jm) by (rewrite Libc, Alloc; exact Heap).
  destruct (fair_reader_tokenizes points program call run ep opened log true linked_reader ve token_te kont jm
      ptr old lb (config_global _whitespace) wb xb fn line _ request Linked Exec Fairly Here
      (eq_trans NoOutput Handle) ltac:(now rewrite Libc) Owner ltac:(now rewrite Libc) Pointer
      (fun _ => conj eq_refl Load) eq_refl eq_refl White eq_refl Symbol Function ltac:(discriminate) Ledger Frame)
    as (tokenized & token & after & Later & Events & Returned & Token & Image & Kept & After & Rest & Log' & Alloc' & In' & Out' & Handle').
  assert (Continue : ClightStackInit.ordinary_steps (globalenv program) _ _)
    by (eapply next; [apply ClightLocal.step_skip_seq|apply done]).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Continue _ Returned)
    as (j & End & Final & In'' & Out'' & Libc'' & _ & Handle'' & _).
  exists j, token, after. split; [lia|]. split.
  - replace [InputMemory (root_pid call) TokenizeWord] with ([InputMemory (root_pid call) TokenizeWord] ++ []) by now rewrite app_nil_r.
    eapply reader_events_append with (middle := tokenized); [lia| |apply ReaderEventsEmpty].
    eapply reader_events_prepend_silent with (middle := request); [lia|exact Events].
  - split; [exact Final|]. split; [exact Token|]. split; [exact Image|]. rewrite Libc, Alloc in Kept, Alloc'.
    split; [exact Kept|]. split; [exact After|].
    rewrite Libc'', In'', Out'', Handle'', In', In, Out', Out.
    exact (conj Rest (conj Log' (conj Alloc' (conj eq_refl (conj eq_refl Handle'))))).
Qed.
