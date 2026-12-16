From Coq Require Import Relation_Operators Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigGetlineBuffer ConfigGetlineCall
  ConfigReadAssembly ConfigReadCleanup ConfigReadEOF ConfigReadEndStep ConfigReadErrorStep ConfigReadExit ConfigReadFields
  ConfigReadFlow ConfigReadIterationStep ConfigReadLoop ConfigReadPrefix ConfigReadReleaseStep ConfigReadReport ConfigReadReportIO
  ConfigReadScanStep
  ConfigReadStack ConfigReadStart ConfigReadState ConfigOwned ConfigHeapCalls ConfigScan DiagnosticHeap
  MainReadParser ProcessCore ProcessDiagnostics ProcessInput StdioToken.
From SemFlow Require ConfigLex ConfigNumber ConfigReadCaller ConfigReadFieldReleaseStep ConfigReadInvariant ConfigTask ConfigWords Input ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Close Scope string_scope.

Lemma positive_getline_accounts_for_bytes before bytes after status :
  getline_effect before (Some bytes) after status -> unread before = bytes ++ unread after.
Proof.
  intro Read. inversion Read; subst; try reflexivity.
  match goal with H : normal_read _ _ _ |- _ => inversion H; subst end.
  - cbn [unread]. now rewrite <- app_assoc.
  - cbn [unread]. symmetry. apply app_nil_r.
Qed.

Lemma reader_history_includes_unread initial before lines :
  reader_history initial before lines -> incl (unread before) (unread initial).
Proof.
  induction 1 as [|before lines bytes after status History IH Read NoNul].
  - apply incl_refl.
  - intros c Inside. apply IH. rewrite (positive_getline_accounts_for_bytes _ _ _ _ Read).
    apply in_or_app. now right.
Qed.

Theorem embedded_nul_rejects_input initial before lines bytes after status :
  reader_history initial before lines -> getline_effect before (Some bytes) after status -> In ConfigLex.nul bytes ->
  forall conf records, ~ Input.valid_input (unread initial) conf records.
Proof.
  intros History Read Nul conf records [Valid _]. apply Valid.
  apply (reader_history_includes_unread _ _ _ History).
  rewrite (positive_getline_accounts_for_bytes _ _ _ _ Read). apply in_or_app. now left.
Qed.

Definition nul_message := ConfigWords.bytes "embedded NUL"%string.
Definition nul_report_at gv file_slot stderr_slot f state log fmt msg p err R :=
  (input_stream_at file_slot f state * ConfigNumber.errno_at (errno_cell p) err *
   report_strings fmt Ers msg nul_message * stdio_at stderr_slot (stderr_pointer log) log *
   stderr_cell gv (stderr_pointer log) * R)%logic.

Definition nul_loop_frame gv cfg phase fields slots fb xb ctxv stderr_slot log fmt msg R :=
  (data_at Tsh field_array (field_slots fields slots) (Vptr fb Ptrofs.zero) * owned fields *
   data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * fold_right_sepcon (phase_cells cfg gv phase) *
   report_strings fmt Ers msg nul_message * stdio_at stderr_slot (stderr_pointer log) log *
   stderr_cell gv (stderr_pointer log) * R)%logic.

(* Reject bytes containing a NUL in the linked program. The diagnostic uses
   the incremented source line number. After any modeled diagnostic reply,
   the parser releases all temporary fields, its line, and its stack. *)
Theorem linked_reader_loop_rejects_nul program w log p f cfg gv initial stream state lines phase accepted saved expected
    caller_te caller_k te jm fb lb cb xb slots file_slot stderr_slot before buffer old current ctxv R returned
    bytes status number sc fmt eb sb so :
  let ge := Clight.globalenv program in
  let pid := stderr_owner log in
  let k := parser_cont caller_te caller_k in
  let ve := reader_stack_env lb fb cb xb in
  let line := Vptr lb Ptrofs.zero in let cap := Vptr cb Ptrofs.zero in
  let fields := map storage saved in
  let ids := phase_ids phase in
  let other := fields ++ ids in
  let fmtp := Vptr fmt Ptrofs.zero in let msg := Vptr eb Ptrofs.zero in
  let logged := Int64.repr (number + 1) in
  let start := replace_input_life w log pid p f stream (line_heap before other) (reader_loop_state k ve te (m_dry jm)) in
  let recv := getline_request line cap f (reader_read_k k ve te) (m_dry jm) in
  ProgramLink.linked = Some program -> mapping w = None ->
  isptr f -> PTree.get MainClight._input caller_te = Some f -> PTree.get MainClight._config caller_te = Some cfg ->
  PTree.get _input te = Some f -> PTree.get _line_no te = Some (size_word number) ->
  PTree.get _count te = Some (size_word (Zlength fields)) -> PTree.get _result te = Some (Vint Int.mone) ->
  Genv.find_symbol ge _stderr = Some sc -> gv _stderr = Vptr sc Ptrofs.zero ->
  Genv.find_symbol ge linked_report_fmt = Some fmt -> stderr_pointer log = Vptr sb so ->
  Genv.find_symbol ge (config_global ___stringlit_19) = Some eb ->
  reader_history initial stream lines -> prefix_matches accepted phase ->
  ConfigReadInvariant.pending_fields phase saved expected -> accepted ++ ConfigReadInvariant.pending_words saved = read_tokens lines ->
  In ConfigLex.nul bytes -> Zlength (field_slots fields slots) = 6 -> Forall (fun a => 0 < id_size a) fields ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame p line cap f file_slot before stream old other
    (nul_loop_frame gv cfg phase fields slots fb xb ctxv stderr_slot log fmtp msg R) (m_phi jm) ->
  libc_getline p line cap f before stream old recv (Some bytes) status buffer state current returned ->
  (forall conf records, ~ Input.valid_input (unread initial) conf records) /\
  reader_exit_evidence gv initial state phase saved StopNul /\
  exists scanned pending,
    input_path ge pid start [InputLine pid (Some bytes) status; InputMemory pid ScanBytes]
      (replace_input_life w log pid p f state (line_heap buffer other) pending) /\
    (exists kont, pending = Clight.Callstate report_external
      [stderr_pointer log; fmtp; Vlong logged; msg] kont (m_dry scanned)) /\
    forall reported emitted,
    libc_line_report p (stderr_pointer log) (stderr_bytes log) pending reported (stderr_bytes log ++ emitted) ->
    exists ret error release_events after,
      let log' := after_line_report log logged emitted in
      let errno' := match error with None => current | Some e => Int.repr e end in
      let resources := nul_report_at gv file_slot stderr_slot f state log' fmtp msg p errno' R in
      input_path ge pid start
        (InputLine pid (Some bytes) status :: InputMemory pid ScanBytes ::
         InputDiagnostic (DiagnosticLine pid (line_attempt logged emitted)) :: release_events)
        (replace_input_life w log' pid p f state ids (close_callstate f caller_te caller_k Int.mone (m_dry after))) /\
      report_effect (report_bytes logged nul_message) ret error emitted /\ heap_matches ids after /\
      (heap_ids ids * (fold_right_sepcon (phase_cells cfg gv phase) * resources))%logic (m_phi after) /\
      exists frame,
        (ConfigReadCaller.destroy_resources cfg (map ConfigTask.slot (phase_tasks phase)) *
         (ConfigTask.table_unused (phase_tasks phase) cfg * (frame * resources)))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Map F Input Arg Input' Number Count Result Stderr Global Format Pointer Label
    History Prefix Pending Tokens Nul FieldSlots FieldSizes Extent Heap Owned Called.
  set (ge := Clight.globalenv program) in *. set (pid := stderr_owner log) in *.
  set (k := parser_cont caller_te caller_k). set (ve := reader_stack_env lb fb cb xb) in *.
  set (fields := map storage saved) in *. set (ids := phase_ids phase) in *.
  set (other := fields ++ ids) in *. set (fmtp := Vptr fmt Ptrofs.zero) in *. set (msg := Vptr eb Ptrofs.zero) in *.
  set (extra := nul_loop_frame gv cfg phase fields slots fb xb ctxv stderr_slot log fmtp msg R) in *.
  destruct (linked_reader_loop_scans_line program w log pid p f k lb fb cb xb te jm file_slot before stream old other extra
    number bytes status buffer state current returned Linked Map Input' F Number Extent Heap Owned Called)
    as (a & label & scanned & -> & Named & Scan & Test & Read & Size & Fits & Live & Buffer).
  change (Genv.find_symbol ge (config_global ___stringlit_19) = Some label) in Named.
  rewrite Label in Named. injection Named as <-.
  assert (Exit : reader_exit_evidence gv initial state phase saved StopNul) by (eapply StoppedAtNul; eassumption).
  split; [eapply embedded_nul_rejects_input; eassumption | split; [exact Exit |]].
  set (bs := ConfigNumber.token_bytes bytes) in *.
  destruct (first_zero bs) as [i |] eqn:Found; [|exfalso; exact ((proj1 Test eq_refl) Nul)].
  set (logged := Int64.repr (number + 1)) in *.
  set (temps := scan_result_temps number (id_pointer a) bs (reader_length_temps (Some bytes) te)) in *.
  set (te' := PTree.set _error msg (PTree.set _start_line (Vlong logged) temps)) in *.
  unfold after_scan in Scan. rewrite Found in Scan. fold temps te' in Scan.
  set (remaining := (line_cells (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) (LiveBuffer a) *
    (line_window bytes a * (input_stream_at file_slot f state *
     (data_at Tsh field_array (field_slots fields slots) (Vptr fb Ptrofs.zero) * owned fields *
      data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * fold_right_sepcon (phase_cells cfg gv phase) * R))))%logic).
  assert (ReportFrame : line_report_heap_frame Ers p stderr_slot log fmtp msg nul_message current (line_heap (LiveBuffer a) other)
    (stderr_cell gv (stderr_pointer log) * remaining)%logic (m_phi scanned)).
  { eapply WritevMemory.use_derives; [|exact Buffer].
    unfold line_report_heap_frame, remaining, extra, nul_loop_frame, getline_return_frame. cbn [getline_buffer_at]. cancel. }
  assert (Error : PTree.get _error te' = Some msg) by apply PTree.gss.
  assert (RecordLine : PTree.get _start_line te' = Some (Vlong logged)).
  { unfold te'. rewrite PTree.gso by discriminate. apply PTree.gss. }
  destruct (linked_reader_error_report program w log p f state (line_heap (LiveBuffer a) other) scanned k te'
    lb fb cb xb stderr_slot gv sc fmt sb so eb Ptrofs.zero Ers nul_message logged current remaining
    Linked Map Stderr Global Format Pointer Error RecordLine Live readable_Ers ReportFrame) as (Reaches & Responds).
  set (waiting := pending_line_report_at linked_reader k ve te' (m_dry scanned)
    (stderr_pointer log) fmtp logged msg) in *.
  assert (ToCall : input_path ge pid
    (replace_input_life w log pid p f stream (line_heap before other) (reader_loop_state k ve te (m_dry jm)))
    [InputLine pid (Some bytes) status; InputMemory pid ScanBytes]
    (replace_input_life w log pid p f state (line_heap (LiveBuffer a) other) waiting)).
  { change [InputLine pid (Some bytes) status; InputMemory pid ScanBytes] with
      ([InputLine pid (Some bytes) status; InputMemory pid ScanBytes] ++ []) at 1.
    eapply input_path_append; [exact Scan |].
    apply InputSilent. eapply input_c_steps_append.
    - apply input_c_steps_replace; [exact Map | apply reader_breaks_to_report_at].
    - exact Reaches. }
  exists scanned, waiting. split; [exact ToCall | split; [eexists; reflexivity |]].
  intros reported emitted Reported.
  destruct (Responds reported emitted Reported) as (ret & error & cleaned & ReportPath & Effect & NewHeap & Post).
  set (log' := after_line_report log logged emitted) in *.
  set (errno' := match error with None => current | Some e => Int.repr e end) in *.
  set (cleaned_te := PTree.set _t'17 (stderr_pointer log) te') in *.
  set (resources := nul_report_at gv file_slot stderr_slot f state log' fmtp msg p errno' R) in *.
  assert (CleanupResources : reader_cleanup_frame fb (Vptr lb Ptrofs.zero) fields slots (LiveBuffer a) [] ids
    (data_at Tsh tulong (buffer_capacity (LiveBuffer a)) (Vptr cb Ptrofs.zero) *
     data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * (fold_right_sepcon (phase_cells cfg gv phase) * resources))%logic
      (m_phi cleaned)).
  { eapply WritevMemory.use_derives; [|exact Post]. unfold line_report_heap_frame, remaining, resources, nul_report_at,
      reader_cleanup_frame, ConfigReadFieldReleaseStep.field_release_frame, line_cells, line_heap, other.
    cbn [buffer_at buffer_members]. rewrite app_nil_r. cbn [after_line_report stderr_pointer] in *.
    sep_apply (line_window_can_be_released bytes a (conj Fits (proj2 Size))).
    unfold fmtp, msg. change (stderr_pointer log') with (stderr_pointer log).
    fold (fold_right_sepcon (phase_cells cfg gv phase)). cbn [app]. cancel. }
  assert (CountAfter : PTree.get _count cleaned_te = Some (size_word (Zlength fields))).
  { unfold cleaned_te, te', temps, scan_result_temps, scan_call_temps, reader_length_temps.
    repeat rewrite PTree.gso by discriminate. exact Count. }
  assert (ResultAfter : PTree.get _result cleaned_te = Some (Vint Int.mone)).
  { unfold cleaned_te, te', temps, scan_result_temps, scan_call_temps, reader_length_temps.
    repeat rewrite PTree.gso by discriminate. exact Result. }
  destruct (linked_read_input_parser_cleanup program w log' pid p f cfg initial state phase saved StopNul gv
    caller_te caller_k cleaned_te k cleaned fb lb cb xb slots (LiveBuffer a) (buffer_capacity (LiveBuffer a)) ctxv resources
    Linked Map F Input Arg eq_refl Exit CountAfter ResultAfter FieldSlots FieldSizes Size NewHeap CleanupResources)
    as (releases & after & Cleaned & HeapAfter & Frame & Destroy & _).
  exists ret, error, releases, after. cbn zeta. split.
  - eapply (input_path_append ge pid _ _ _ [InputLine pid (Some bytes) status; InputMemory pid ScanBytes]); [exact ToCall |].
    eapply (input_path_append ge pid _ _ _ [InputDiagnostic (DiagnosticLine pid (line_attempt logged emitted))]);
      [exact ReportPath | exact Cleaned].
  - exact (conj Effect (conj HeapAfter (conj Frame Destroy))).
Qed.
