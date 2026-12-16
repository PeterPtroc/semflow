From Coq Require Import Lia List Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionReaderImage ConfigClight ConfigGetline ConfigGetlineBuffer ConfigGetlineCall ConfigHeapCalls
  ConfigLineInput ConfigLex ConfigOwned ConfigReadAssembly ConfigReadCommit ConfigReadEndStep ConfigReadFlow
  ConfigReadIterationStep ConfigRecordDispatchStep ConfigReadLoop ConfigReadNulStep ConfigReadScanStep ConfigReadStack ConfigReadStart
  ConfigReadTokenizerStep ConfigReadTokenLoop ConfigReadWordStep ConfigScan ConfigTokenMemory ConfigTokenizer
  ConfigTokenWindow MainReadParser ProcessCore ProcessDiagnostics ProcessInput ProductionExecution
  ProductionReaderCommit ProductionReaderDelay ProductionReaderEntry ProductionReaderIteration ProductionReaderLine
  ProductionReaderTokenStep.
From SemFlow Require ConfigNumber ConfigReadComplete ConfigReadPrefix ConfigWords Input ProductionDiagnostics ProgramLink WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition reader_cells cfg gv fb p :=
  (saved_slots (Vptr fb Ptrofs.zero) (rp_saved p) (rp_slots p) *
    (saved_texts (rp_saved p) * fold_right_sepcon (ConfigReadState.phase_cells cfg gv (rp_phase p))))%logic.

Definition reader_read_frame cfg gv fb xb p context wb label log dslot fmt R :=
  (context_at (Vptr xb Ptrofs.zero) context * (delimiters_at (Vptr wb Ptrofs.zero) *
    (reader_cells cfg gv fb p * (reader_diag_frame gv log dslot fmt *
      (reader_local_literals gv label * (embedded_nul_literal gv * R))))))%logic.

Definition reader_input_rejected run initial :=
  (forall conf records, ~ Input.valid_input (unread initial) conf records) \/ failure_seen run.

Definition reader_positive_error call run ep opened log k cfg gv wb label fmt slot dslot base initial R n :=
  reader_input_rejected run initial /\
  exists j after phase reply log' err events,
    (exists accepted, ConfigReadPrefix.prefix_matches accepted phase) /\
    stderr_pointer log' = stderr_pointer log /\ stderr_owner log' = root_pid call /\
    reader_number_current call run ep opened log' (base ++ ConfigReadState.phase_ids phase) j
      (Clight.Returnstate (Vint Int.mone) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches (base ++ ConfigReadState.phase_ids phase) after /\
    parser_return_storage cfg gv phase reply base ep err log' dslot fmt
      (delimiters_at (Vptr wb Ptrofs.zero) * (reader_local_literals gv label *
        (input_stream_at slot (stream_pointer opened) (stream_state opened) * (embedded_nul_literal gv * R))))%logic (m_phi after).

(* The scanned bytes are the ones actually read. On a clean read,
   rejection of the visited token prefix rules out a legal whole file. *)
Lemma line_rejection_refines_input run initial before lines line after status :
  reader_history initial before lines -> getline_effect before (Some line) after status ->
  has_error after = false \/ failure_seen run ->
  line_rejection run (read_tokens lines ++ Input.lex [] line) ->
  reader_input_rejected run initial.
Proof.
  intros History Read [Clean | Fault] [Refutes | Fault']; try (right; assumption).
  left. intros conf records (_ & Parsed).
  pose proof (ConfigReadComplete.clean_positive_read _ _ _ _ Read Clean) as Chunk.
  destruct (ConfigReadComplete.complete_reading_after_line _ _ _ _ _ History Chunk) as (tail & Complete).
  rewrite (normal_file_reads_lex _ _ Complete), map_app, concat_app in Parsed.
  apply (Refutes (read_tokens tail) conf records).
  unfold read_tokens. rewrite <- app_assoc. exact Parsed.
Qed.

Theorem fair_reader_consumes_positive_read points program call run ep opened log k lb fb cb xb wb label fmt b ofs gv
    slot dslot initial before lines status p te jm fitted context err base line R n :
  let ge := Clight.globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let cfg := Vptr b ofs in let f := stream_pointer opened in
  let other := parser_ids base p in
  let cells := reader_read_frame cfg gv fb xb p context wb label log dslot fmt R in
  let src := reader_after_read k ve te (Some line) (stream_state opened) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> stderr_owner log = root_pid call ->
  ReaderLineSymbols ge gv wb label fmt -> reader_report_bindings ge gv log fmt ->
  return_address_matches ge gv ___stringlit_19 ->
  reader_history initial before lines -> getline_effect before (Some line) (stream_state opened) status ->
  has_error (stream_state opened) = false \/ failure_seen run ->
  reader_pending_ok p -> pending_tokens p = read_tokens lines -> ReaderLocals cfg f (Zlength lines) p te ->
  buffer_extent fitted -> getline_buffer_fits (Some line) fitted ->
  heap_matches (line_heap fitted other) jm ->
  getline_return_frame (process None ep (Running src)) (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero)
    f slot fitted (stream_state opened) err other (Some line) cells (m_phi jm) ->
  reader_number_current call run ep opened log (line_heap fitted other) n src ->
  reader_positive_error call run ep opened log k cfg gv wb label fmt slot dslot base initial R n \/
  exists a, fitted = LiveBuffer a /\ ~ In ConfigLex.nul line /\
    line_ready_again call run ep opened log k lb fb cb xb wb label fmt b ofs gv slot dslot
      a base line (read_tokens lines) (Zlength lines + 1) (embedded_nul_literal gv * R)%logic n p (m_dry jm).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner DiagOwner Sites ReportSites (nul_label & NulSymbol & NulAddr)
    History Read Clean Pending Tokens Locals Buffer Fits Heap Owned (Root & Handle & Open & Log & Alloc).
  set (ge := Clight.globalenv program) in *. set (ve := reader_stack_env lb fb cb xb) in *.
  set (cfg := Vptr b ofs) in *. set (f := stream_pointer opened) in *. set (other := parser_ids base p) in *.
  set (fixed := reader_read_frame cfg gv fb xb p context wb label log dslot fmt R) in *.
  set (number := Zlength lines) in *. set (bytes := ConfigNumber.token_bytes line).
  pose proof (getline_effect_fits _ _ _ _ Read) as Length. cbn [reply_fits] in Length.
  destruct (fair_reader_scans_line points program call run ep opened log k lb fb cb xb te jm slot fitted err other fixed
    n number line Linked Exec Fairly Root Handle Open Owner Log Alloc (rl_line_no _ _ _ _ _ Locals) Length Buffer Fits Owned)
    as (scanned & a & label' & Later & -> & Label & Seen & AtScan & NulIff & KeptOpen & KeptLog & KeptAlloc & In & Out & NoOutput).
  assert (SameLabel : label' = nul_label).
  { fold ge in Label. rewrite NulSymbol in Label. now inversion Label. }
  subst label'.
  set (storage := buffer_members (LiveBuffer a) ++ base).
  assert (Ledger : line_heap (LiveBuffer a) other = parser_ids storage p).
  { unfold line_heap, other, storage, parser_ids, physical_record_ids. now rewrite !app_assoc. }
  assert (FitsLine : Zlength line + 1 <= id_size a < Ptrofs.modulus).
  { cbn [getline_buffer_fits buffer_extent] in Fits, Buffer. rewrite line_bytes_size in Fits. lia. }
  assert (ScanPath : reader_number_segment run n [InputMemory (root_pid call) ScanBytes] scanned)
    by exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Seen))).
  set (temps := reader_length_temps (Some line) te).
  set (scan_te := scan_result_temps number (id_pointer a) bytes temps).
  destruct (in_dec Ascii.ascii_dec ConfigLex.nul line) as [Nul | NoNul].
  - left.
    assert (BadScan : first_zero bytes <> None) by (intro Pass; exact (proj1 NulIff Pass Nul)).
    set (bad_te := PTree.set _error (Vptr nul_label Ptrofs.zero) (PTree.set _start_line (size_word (number + 1)) scan_te)).
    assert (AtBreak : reader_number_current call run ep opened log (parser_ids storage p) scanned
      (Clight.State linked_reader Sbreak (Clight.Kseq reader_scan_tail (reader_loop_cont k)) ve bad_te (m_dry jm))).
    { split.
      - fold bytes scan_te in AtScan. unfold after_scan in AtScan. fold scan_te in AtScan.
        destruct (first_zero bytes); [exact AtScan | contradiction]. 
      - rewrite <- Ledger. exact (conj NoOutput (conj KeptOpen (conj KeptLog KeptAlloc))). }
    destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log (parser_ids storage p)
      _ _ scanned Linked Exec Fairly (reader_breaks_to_report_at ge k ve bad_te (m_dry jm) reader_scan_tail) AtBreak)
      as (report_at & AtReport & ReportPath).
    destruct Pending as (Prefix & _ & (Sizes & _) & Slots).
    assert (ReportOwn : parser_storage cfg gv fb ep p storage err
      (reader_line_storage lb cb xb (LiveBuffer a) context * (reader_diag_frame gv log dslot fmt *
        (cstring Ers nul_message (Vptr nul_label Ptrofs.zero) * (delimiters_at (Vptr wb Ptrofs.zero) *
          (reader_local_literals gv label * (input_stream_at slot f (stream_state opened) * R))))))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. unfold getline_return_frame, fixed, reader_read_frame,
        reader_cells, parser_storage, phase_commit_resources, reader_line_storage, embedded_nul_literal.
      cbn [errno_cell getline_buffer_at]. rewrite Ledger. unfold parser_ids.
      rewrite NulAddr. cbn [buffer_at]. sep_apply (line_window_can_be_released line a ltac:(now rewrite line_bytes_size)).
      cancel; try apply VST.msl.seplog.derives_refl. }
    assert (Num : PTree.get _start_line bad_te = Some (Vlong (Int64.repr (number + 1))))
      by (unfold bad_te; rewrite PTree.gso by discriminate; apply PTree.gss).
    assert (Count : PTree.get _count bad_te = Some (size_word (Zlength (rp_saved p))))
      by (unfold bad_te, scan_te, scan_result_temps, scan_call_temps, temps, reader_length_temps;
        rewrite !PTree.gso by discriminate; exact (rl_count _ _ _ _ _ Locals)).
    assert (Result : PTree.get _result bad_te = Some (Vint Int.mone))
      by (unfold bad_te, scan_te, scan_result_temps, scan_call_temps, temps, reader_length_temps;
        rewrite !PTree.gso by discriminate; exact (rl_result _ _ _ _ _ Locals)).
    destruct (fair_reader_returns_before_commit points program call run ep opened log k lb fb cb xb bad_te jm
      cfg gv (rp_phase p) (rp_saved p) (rp_slots p) base (LiveBuffer a) context err fmt dslot (Vptr nul_label Ptrofs.zero)
      nul_message Ers (Int64.repr (number + 1)) _ report_at Linked Exec Fairly Owner DiagOwner ReportSites
      (PTree.gss _ _ _) Num Count Result Slots Sizes Buffer readable_Ers ltac:(rewrite Ledger in Heap; exact Heap) ReportOwn AtReport)
      as (j & after & log' & err' & events & Pointer & LogOwner & AtReturn & ReturnPath & FinalHeap & FinalOwn).
    split.
    { left. eapply embedded_nul_rejects_input; eassumption. }
    exists j, after, (rp_phase p), None, log', err', ([InputMemory (root_pid call) ScanBytes] ++ events).
    split; [now exists (rp_accepted p)|].
    refine (conj Pointer (conj LogOwner (conj AtReturn (conj _ (conj FinalHeap _))))).
    + exact (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ ScanPath
        (ProductionReaderDelay.reader_number_append _ _ _ _ [] events ReportPath ReturnPath)).
    + eapply WritevMemory.use_derives; [|exact FinalOwn]. unfold parser_return_storage, embedded_nul_literal.
      rewrite NulAddr. unfold nul_message. cancel; try apply VST.msl.seplog.derives_refl.
  - assert (CleanScan : first_zero bytes = None) by (apply (proj2 NulIff); exact NoNul).
    assert (Frame : getline_return_frame (process None ep (Running
      (after_scan linked_reader (reader_loop_cont k) ve temps (m_dry jm) (Vptr nul_label Ptrofs.zero)
        reader_scan_tail number (id_pointer a) bytes))) (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero)
      f slot (LiveBuffer a) (stream_state opened) err other (Some line)
      (context_at (Vptr xb Ptrofs.zero) context * delimiters_at (Vptr wb Ptrofs.zero) *
        (reader_cells cfg gv fb p * (reader_diag_frame gv log dslot fmt *
          (reader_local_literals gv label * (embedded_nul_literal gv * R)))))%logic (m_phi jm)).
    { unfold fixed, reader_read_frame in Owned.
      now rewrite VST.msl.seplog.sepcon_assoc. }
    destruct (fair_reader_starts_tokens points program call run ep opened log k lb fb cb xb wb te jm slot a err other _
      scanned number line context (Vptr nul_label Ptrofs.zero) Linked Exec Fairly AtScan NoOutput KeptOpen Owner KeptLog KeptAlloc
      (rls_white _ _ _ _ _ Sites) CleanScan Heap Frame)
      as (started & tok & after & Starts & StartEvents & AtTokens & Call & TokenImage & FinalHeap & FinalOwn & StillOpen &
        SameLog & SameLedger & In' & Out' & NoOutput').
    rewrite Ledger in FinalHeap, SameLedger.
    set (ts := token_return_temps true (id_pointer a) tok scan_te).
    assert (Ready : word_cursor_current call run ep opened log k lb fb cb xb wb label fmt b ofs gv
      slot dslot a base line (number + 1) (embedded_nul_literal gv * R)%logic p err 0 line tok ts after started).
    { split.
      - destruct Locals. constructor.
        all: unfold ts, token_return_temps, token_call_temps, token_return_tmp, scan_te, scan_result_temps, scan_call_temps,
          temps, reader_length_temps; repeat first [solve [apply PTree.gss] | rewrite PTree.gso by discriminate]; assumption.
      - rewrite line_address_start. split; [apply PTree.gss|]. split; [exact FinalHeap|]. split.
        + exact (conj AtTokens (conj NoOutput' (conj StillOpen (conj SameLog SameLedger)))).
        + eapply WritevMemory.use_derives; [|exact FinalOwn]. unfold word_cursor_frame, tokenizer_after, first_word_caller,
            reader_cells, parser_storage, phase_commit_resources. cbv zeta. rewrite Ledger. unfold parser_ids.
          assert (Empty : line_span a 0 0 = emp)
            by (unfold line_span, line_address; apply memory_block_zero_Vptr).
          rewrite Empty, line_address_start. unfold reader_capacity_cells.
          cbn [errno_cell]. fold cfg f other. cancel; try apply VST.msl.seplog.derives_refl. }
    assert (Cursor : line_cursor line 0 [] line)
      by (unfold line_cursor; cbn [app]; exact (conj (Z.le_refl 0) (conj eq_refl (conj NoNul eq_refl)))).
    assert (StartPath : reader_number_segment run scanned [InputMemory (root_pid call) TokenizeWord] started)
      by exact (conj (Nat.lt_le_incl _ _ Starts) (conj In' (conj Out' StartEvents))).
    pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ ScanPath StartPath) as Prefix.
    destruct (fair_reader_drains_token_loop points program call run ep opened log k lb fb cb xb wb label fmt b ofs gv
      slot dslot a base line (read_tokens lines) (number + 1) (embedded_nul_literal gv * R)%logic Linked Exec Fairly Owner
      DiagOwner Sites ReportSites FitsLine p err 0 [] line tok ts after started Pending ltac:(now rewrite app_nil_r)
      Cursor Call Ready) as [Early | Again].
    + left.
      assert (Early' : line_error_return call run ep opened log k wb label fmt b ofs gv slot dslot base line
        (read_tokens lines) (embedded_nul_literal gv * R)%logic n).
      { eapply ProductionReaderLine.line_error_prepend; [exact Prefix|exact Early]. }
      destruct Early' as (Rejected & Returned). split; [|exact Returned].
      eapply line_rejection_refines_input; eassumption.
    + right. exists a. refine (conj eq_refl (conj NoNul _)).
      eapply ProductionReaderLine.line_again_prepend; [exact Prefix| |exact Again].
      apply TokenImage. now right; right; right; left.
Qed.
