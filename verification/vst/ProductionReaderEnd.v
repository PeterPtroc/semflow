From Coq Require Import Lia List Relation_Operators Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigEndDiagnostics ConfigGetline ConfigGetlineBuffer ConfigGetlineCall ConfigHeapCalls
  ConfigLineInput ConfigOwned ConfigReadAssembly ConfigReadCommit ConfigReadEndStep ConfigReadEOF ConfigReadExit
  ConfigReadFields ConfigReadFlow ConfigReadInvariant ConfigReadIterationStep ConfigReadLoop ConfigReadPrefix ConfigReadReleaseStep
  ConfigReadReport ConfigReadReportFrame ConfigReadStack ConfigReadStart ConfigReadState ConfigReadStatusStep ConfigReadWordStep ConfigScan
  ConfigTokenizer ConfigRecordDispatchStep DiagnosticHeap MainReadParser ProcessCore ProcessDiagnostics ProcessInput
  ProductionExecution ProductionReaderCommit ProductionReaderDelay ProductionReaderEndReply ProductionReaderEntry
  ProductionReaderLine ProductionReaderPositive ProductionReaderRelease ProductionReaderTokenStep StdioToken.
From SemFlow Require ClightLocal ClightStackInit ConfigNumber ConfigReadCleanup ConfigReadComplete ConfigWords Input
  ProductionDiagnostics ProgramLink WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition reader_end_symbols (ge : Clight.genv) gv :=
  return_address_matches ge gv ___stringlit_18 /\ return_address_matches ge gv ___stringlit_17 /\
  return_address_matches ge gv ___stringlit_16.

Definition reader_end_result why : int := match why with CompleteInput => Int.zero | _ => Int.mone end.

Definition reader_finished_ok run initial result phase :=
  (result = Int.zero /\ exists conf records actors entries,
    phase = AfterHeader conf records actors entries /\
    Input.valid_input (unread initial) conf records /\ prefix_matches (Input.lex [] (unread initial)) phase) \/
  (result = Int.mone /\ reader_input_rejected run initial /\ exists accepted, prefix_matches accepted phase).

Lemma reader_finished_prefix run initial result phase :
  reader_finished_ok run initial result phase -> exists accepted, prefix_matches accepted phase.
Proof.
  intros [(_ & conf & records & actors & entries & _ & _ & Prefix) | (_ & _ & Prefix)]; eauto.
Qed.

Definition reader_end_returned call run ep opened log k cfg gv p base result wb label fmt slot dslot R n before :=
  exists j after log' err events,
    stderr_pointer log' = stderr_pointer log /\ stderr_owner log' = root_pid call /\
    reader_number_current call run ep opened log' (base ++ phase_ids (rp_phase p)) j
      (Clight.Returnstate (Vint result) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ (result = Int.zero -> image_frame before (m_dry after)) /\ heap_matches (base ++ phase_ids (rp_phase p)) after /\
    parser_return_storage cfg gv (rp_phase p) None base ep err log' dslot fmt
      (delimiters_at (Vptr wb Ptrofs.zero) * (reader_local_literals gv label *
        (input_stream_at slot (stream_pointer opened) (stream_state opened) * (embedded_nul_literal gv *
          (fold_right_sepcon (end_literals gv) * R)))))%logic (m_phi after).

Lemma reader_eof_classification (gv : globals) run initial before lines final status p :
  reader_history initial before lines -> getline_effect before None final status ->
  reader_pending_ok p -> pending_tokens p = read_tokens lines ->
  status = CleanRead \/ failure_seen run ->
  reader_finished_ok run initial (reader_end_result (finish_read final (configured (rp_phase p)) (Zlength (rp_saved p)))) (rp_phase p).
Proof.
  intros History Read (Prefix & Pending & _ & _) Tokens CleanOrFault.
  assert (Exit := StoppedAtRead gv initial before lines (rp_accepted p) final status (rp_phase p) (rp_saved p)
    (rp_width p) History Read Prefix Pending Tokens).
  destruct (finish_read final (configured (rp_phase p)) (Zlength (rp_saved p))) eqn:Why.
  all: try rewrite Why in Exit.
  4: { left. split; [reflexivity|].
       destruct (complete_reader_exit_is_valid _ _ _ _ _ _ Exit eq_refl)
         as (conf & records & actors & entries & Phase & _ & Valid & Match).
       exists conf, records, actors, entries. exact (conj Phase (conj Valid Match)). }
  all: right; split; [reflexivity|]; split; [|now exists (rp_accepted p)].
  all: destruct CleanOrFault as [Clean | Fault]; [left|exact (or_intror Fault)].
  all: assert (StreamClean : has_error final = false)
       by (subst status; inversion Read; subst;
         match goal with H : normal_read _ None _ |- _ => inversion H; reflexivity end).
  all: intros conf records Legal;
       pose proof (ConfigReadComplete.legal_input_succeeds_at_normal_reader_exit _ _ _ _ _ _ _ _
         Exit Legal StreamClean I) as Success;
       discriminate.
Qed.

Theorem fair_reader_returns_without_line_report points program call run ep opened log k lb fb cb xb te jm
    cfg gv p base buffer context err dslot fmt result R n :
  let ve := reader_stack_env lb fb cb xb in
  let live := parser_ids (buffer_members buffer ++ base) p in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  PTree.get _error te = Some nullval -> PTree.get _count te = Some (size_word (Zlength (rp_saved p))) ->
  PTree.get _result te = Some (Vint result) -> reader_pending_ok p -> buffer_extent buffer ->
  heap_matches live jm ->
  parser_storage cfg gv fb ep p (buffer_members buffer ++ base) err
    (reader_line_storage lb cb xb buffer context * (reader_diag_frame gv log dslot fmt * R))%logic (m_phi jm) ->
  reader_number_current call run ep opened log live n
    (Clight.State linked_reader Sbreak (reader_end_cont k) ve te (m_dry jm)) ->
  exists j after events,
    reader_number_current call run ep opened log (base ++ phase_ids (rp_phase p)) j
      (Clight.Returnstate (Vint result) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches (base ++ phase_ids (rp_phase p)) after /\
    parser_return_storage cfg gv (rp_phase p) None base ep err log dslot fmt R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Error Count Result (_ & _ & (Sizes & _) & Slots) Extent Heap Owned At.
  set (ve := reader_stack_env lb fb cb xb) in *.
  set (live := parser_ids (buffer_members buffer ++ base) p) in *.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log live _ _ n
    Linked Exec Fairly (reader_break_reaches_cleanup _ k ve te (m_dry jm) Error) At)
    as (entered & (Ready & Open) & Prefix).
  pose proof linked_reader_cleanup as Cleanup. rewrite Linked in Cleanup.
  destruct Cleanup as (_ & Free). destruct (defmap_callable _ _ _ Free) as (fn & Symbol & Function).
  set (all := map storage (rp_saved p)) in *.
  set (left := (base ++ phase_ids (rp_phase p))%list).
  set (stay := (fold_right_sepcon (phase_cells cfg gv (rp_phase p)) *
    (ConfigNumber.errno_at ep err * (reader_diag_frame gv log dslot fmt * R)))%logic).
  assert (Actual : live = (((buffer_members buffer ++ left) ++ all) ++ [])%list)
    by (unfold live, left, parser_ids, physical_record_ids; now rewrite app_nil_r, app_assoc).
  rewrite Actual in Heap, Open.
  assert (Frame : reader_cleanup_frame fb (Vptr lb Ptrofs.zero) all (rp_slots p) buffer left []
    (data_at Tsh tulong (buffer_capacity buffer) (Vptr cb Ptrofs.zero) *
      data_at Tsh uchar_ptr context (Vptr xb Ptrofs.zero) * stay)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold parser_storage, phase_commit_resources,
      reader_line_storage, reader_cleanup_frame, ConfigReadFieldReleaseStep.field_release_frame, saved_slots,
      stay, line_cells, context_at. rewrite app_nil_r. fold all. unfold live, parser_ids in Actual. rewrite Actual, app_nil_r.
    sep_apply (saved_texts_can_be_released _ Sizes). fold all. cancel; try apply VST.msl.seplog.derives_refl. }
  assert (CountAll : PTree.get _count te = Some (size_word (Zlength all))) by (unfold all; now rewrite Zlength_map).
  destruct (fair_reader_cleanup_returns points program call run ep opened log linked_reader te k jm fb lb cb xb fn
    all (rp_slots p) buffer left [] (buffer_capacity buffer) context stay result entered Linked Exec Fairly
    Owner eq_refl Symbol Function CountAll Result Slots (saved_field_sizes _ Sizes) Extent Heap Frame Ready Open)
    as (j & events & after & Later & End & Rest & In & Out & Seen & _ & Image & Ledger & Post).
  rewrite app_nil_r in Rest, Ledger, Post.
  assert (Suffix : reader_number_segment run entered events j)
    by exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Seen))).
  exists j, after, events. refine (conj (conj End Rest)
    (conj (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Prefix Suffix) (conj Image (conj Ledger _)))).
  eapply WritevMemory.use_derives; [|exact Post]. unfold parser_return_storage, stay. cbn [reader_result_cells].
  fold left. cancel; try apply VST.msl.seplog.derives_refl.
Qed.

(* Follow all four outcomes of the generated checked-read exit. Both
   end diagnostics consume the reply selected by the production run. *)
Theorem fair_reader_returns_at_end points program call run ep opened log k lb fb cb xb wb label fmt cfg gv
    slot dslot p number te jm buffer context err base R n :
  let ge := Clight.globalenv program in let ve := reader_stack_env lb fb cb xb in
  let f := stream_pointer opened in let s := stream_state opened in
  let other := parser_ids base p in
  let why := finish_read s (configured (rp_phase p)) (Zlength (rp_saved p)) in
  let start := reader_after_read k ve te None s (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> stderr_owner log = root_pid call ->
  reader_report_bindings ge gv log fmt -> reader_end_symbols ge gv ->
  reader_pending_ok p -> ReaderLocals cfg f number p te ->
  buffer_extent buffer -> heap_matches (line_heap buffer other) jm ->
  getline_return_frame (process None ep (Running start)) (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f slot buffer
    s err other None (reader_read_frame cfg gv fb xb p context wb label log dslot fmt (fold_right_sepcon (end_literals gv) * R)%logic)
    (m_phi jm) ->
  reader_number_current call run ep opened log (line_heap buffer other) n start ->
  reader_end_returned call run ep opened log k cfg gv p base (reader_end_result why) wb label fmt slot dslot R n (m_dry jm).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner LogOwner Bindings ((read_b & ReadSymbol & ReadAddr) &
    (missing_b & MissingSymbol & MissingAddr) & (partial_b & PartialSymbol & PartialAddr)).
  intros Pending Locals Extent Heap Owned Root.
  set (ge := Clight.globalenv program) in *. set (ve := reader_stack_env lb fb cb xb) in *.
  set (f := stream_pointer opened) in *. set (s := stream_state opened) in *.
  set (why := finish_read s (configured (rp_phase p)) (Zlength (rp_saved p))) in *.
  set (other := parser_ids base p) in *.
  set (live := parser_ids (buffer_members buffer ++ base) p) in *.
  assert (Ledger : line_heap buffer other = live).
  { unfold line_heap, other, live, parser_ids, physical_record_ids. now rewrite !app_assoc. }
  rewrite Ledger in Heap, Root.
  set (temps := status_temps s (reader_length_temps None te)).
  set (kont := reader_end_cont k).
  set (preserved := (delimiters_at (Vptr wb Ptrofs.zero) * (reader_local_literals gv label *
    (input_stream_at slot f s * (embedded_nul_literal gv * (fold_right_sepcon (end_literals gv) * R)))))%logic).
  destruct Bindings as (cell & sb & so & Stream & Stderr & Cell & Format).
  assert (Pointer : isptr (stderr_pointer log)) by (rewrite Stream; exact I).
  assert (Load : Mem.loadv Mptr (m_dry jm) (Vptr cell Ptrofs.zero) = Some (stderr_pointer log)).
  { eapply load_stderr_cell with (R := VST.msl.seplog.TT); [exact Pointer | exact Cell |].
    eapply WritevMemory.use_derives; [|exact Owned].
    unfold getline_return_frame, reader_read_frame, reader_diag_frame. cancel. }
  pose proof linked_reader_end_handler as Sites. rewrite Linked in Sites. destruct Sites as (_ & Per & Print & _).
  destruct (defmap_callable _ _ _ Per) as (per_b & PerSymbol & PerFunction).
  destruct (defmap_callable _ _ _ Print) as (print_b & PrintSymbol & PrintFunction).
  assert (PerAt : ConfigReadEndStep.external_at ge config_global ve _perror (end_report_external ReadErrorReport))
    by (exists per_b; exact (conj (conj eq_refl PerSymbol) PerFunction)).
  assert (PrintAt : ConfigReadEndStep.external_at ge config_global ve _fprintf (end_report_external MissingConfigReport))
    by (exists print_b; exact (conj (conj eq_refl PrintSymbol) PrintFunction)).
  assert (KeptTemps : forall id, id <> _t'3 -> id <> _t'2 -> id <> _t'4 -> id <> _length -> id <> _t'1 ->
    PTree.get id temps = PTree.get id te).
  { intros id A B C D E. unfold temps, status_temps, reader_length_temps, assign_result.
    destruct (at_eof s); cbn [indicator_temp]; now rewrite !PTree.gso by congruence. }
  assert (Has : PTree.get _has_config temps = Some (Val.of_bool (configured (rp_phase p))))
    by (rewrite KeptTemps by discriminate; exact (rl_configured _ _ _ _ _ Locals)).
  assert (Count : PTree.get _count temps = Some (size_word (Zlength (rp_saved p))))
    by (rewrite KeptTemps by discriminate; exact (rl_count _ _ _ _ _ Locals)).
  assert (Error : PTree.get _error temps = Some nullval)
    by (rewrite KeptTemps by discriminate; exact (rl_error _ _ _ _ _ Locals)).
  assert (Result : PTree.get _result temps = Some (Vint Int.mone))
    by (rewrite KeptTemps by discriminate; exact (rl_result _ _ _ _ _ Locals)).
  assert (CountBound : 0 <= Zlength (rp_saved p) <= 6).
  { pose proof (pending_fields_fit _ _ _ (proj1 (proj2 Pending))). lia. }
  pose proof (reader_end_reaches_boundary ge linked_reader config_global ve kont temps (m_dry jm) s
    (configured (rp_phase p)) (Zlength (rp_saved p)) (stderr_pointer log) cell read_b missing_b partial_b
    (PTree.gss _ _ _) Has Count CountBound Pointer (conj eq_refl Stderr) Load PerAt PrintAt
    (conj eq_refl ReadSymbol) (conj eq_refl MissingSymbol) (conj eq_refl PartialSymbol)) as Boundary.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log live _ _ n
    Linked Exec Fairly Boundary Root) as (entered & AtEnd & Prefix). fold why in AtEnd.
  assert (FullFrame : parser_storage cfg gv fb ep p (buffer_members buffer ++ base) err
    (reader_line_storage lb cb xb buffer context * (reader_diag_frame gv log dslot fmt * preserved))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold parser_storage, phase_commit_resources, reader_line_storage,
      preserved, reader_read_frame, reader_cells, getline_return_frame.
    cbn [getline_buffer_at errno_cell]. rewrite Ledger. unfold live, parser_ids. cancel; try apply VST.msl.seplog.derives_refl. }
  assert (ReportThenReturn : forall (kind : EndReport) msg ts spare,
      kind = ReadErrorReport \/ kind = MissingConfigReport ->
      let c := end_report_cont linked_reader ve kind (stderr_pointer log) kont temps in
      PTree.get _error ts = Some nullval -> PTree.get _count ts = Some (size_word (Zlength (rp_saved p))) ->
      PTree.get _result ts = Some (Vint Int.mone) ->
      end_call_temps kind (stderr_pointer log) temps = ts ->
      reader_number_current call run ep opened log live entered (end_report_request kind (stderr_pointer log) msg c (m_dry jm)) ->
      fold_right_sepcon (end_literals gv) = (cstring Ers (ConfigWords.bytes (end_report_text kind)) msg * spare)%logic ->
      reader_end_returned call run ep opened log k cfg gv p base Int.mone wb label fmt slot dslot R n (m_dry jm)).
  { intros kind msg ts spare Allowed c NoError SameCount SameResult T At ReportLiteral.
    set (pr := process None ep (Running (end_report_request kind (stderr_pointer log) msg c (m_dry jm)))).
    set (kept := (reader_cells cfg gv fb p * (reader_line_storage lb cb xb buffer context *
      (stderr_cell gv (stderr_pointer log) * (cstring Ers (ConfigWords.bytes report_format) (Vptr fmt Ptrofs.zero) *
       (delimiters_at (Vptr wb Ptrofs.zero) * (reader_local_literals gv label *
        (input_stream_at slot f s * (embedded_nul_literal gv * (spare * R)))))))))%logic).
    assert (Args : diagnostic_heap_frame Ers pr dslot log kind msg err live kept (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact FullFrame].
      unfold diagnostic_heap_frame, end_report_frame_at, kept, parser_storage, phase_commit_resources,
        reader_cells, reader_diag_frame, preserved. cbn [errno_cell]. rewrite ReportLiteral.
      fold live. cancel; try apply VST.msl.seplog.derives_refl. }
    destruct (fair_reader_end_report_reply points program call run ep opened log live jm kind msg c dslot err kept entered
      Linked Exec Fairly Allowed Owner LogOwner Pointer Heap Args At)
      as (replied & attempt & emitted & value & err' & interim & Returned & ReplyPath & Kept & After).
    set (log' := after_end_report log attempt emitted) in *.
    assert (Steps : ClightStackInit.ordinary_steps ge (Clight.Returnstate value c (m_dry interim))
      (Clight.State linked_reader Sbreak kont ve ts (m_dry interim))).
    { unfold c, end_report_cont. rewrite T.
      eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_returnstate|].
      eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_skip_seq|constructor]. }
    destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log' live _ _ replied
      Linked Exec Fairly Steps Returned) as (broken & AtBreak & Tail).
    assert (Frame : parser_storage cfg gv fb ep p (buffer_members buffer ++ base) err'
      (reader_line_storage lb cb xb buffer context * (reader_diag_frame gv log' dslot fmt * preserved))%logic (m_phi interim)).
    { eapply WritevMemory.use_derives; [|exact After].
      unfold diagnostic_heap_frame, end_report_frame_at, kept, parser_storage, phase_commit_resources,
        reader_cells, reader_diag_frame, preserved. cbn [errno_cell]. rewrite ReportLiteral.
      change (stderr_pointer log') with (stderr_pointer log). fold live. cancel; try apply VST.msl.seplog.derives_refl. }
    destruct (fair_reader_returns_without_line_report points program call run ep opened log' k lb fb cb xb ts interim
      cfg gv p base buffer context err' dslot fmt Int.mone preserved broken Linked Exec Fairly Owner NoError SameCount SameResult
      Pending Extent Kept Frame AtBreak) as (j & after & events & Last & EndPath & _ & FinalHeap & Post).
    exists j, after, log', err', ([InputDiagnostic (DiagnosticEnd (root_pid call) attempt emitted)] ++ events).
    refine (conj eq_refl (conj LogOwner (conj Last (conj _ (conj (fun Eq : Int.mone = Int.zero => False_rect _ (ltac:(discriminate Eq))) (conj FinalHeap Post)))))).
    eapply (ProductionReaderDelay.reader_number_append _ _ _ _ []); [exact Prefix|].
    exact (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ ReplyPath
      (ProductionReaderDelay.reader_number_append _ _ _ _ [] _ Tail EndPath)). }
  destruct why; cbn [reader_end_boundary end_temps reader_end_result] in *.
  - eapply (ReportThenReturn ReadErrorReport (Vptr read_b Ptrofs.zero) temps
      (diagnostic_literal gv ___stringlit_17 missing_text * (diagnostic_literal gv ___stringlit_16 partial_record * emp))%logic);
      try eassumption; try reflexivity; [now left|].
    unfold end_literals. cbn [fold_right_sepcon end_report_text]. unfold diagnostic_literal at 1. now rewrite ReadAddr.
  - set (ts := PTree.set _t'22 (stderr_pointer log) temps).
    eapply (ReportThenReturn MissingConfigReport (Vptr missing_b Ptrofs.zero) ts
      (diagnostic_literal gv ___stringlit_18 read_label * (diagnostic_literal gv ___stringlit_16 partial_record * emp))%logic);
      try eassumption; try reflexivity; try (unfold ts; now rewrite PTree.gso by discriminate).
    + now right.
    + unfold end_literals. cbn [fold_right_sepcon end_report_text]. unfold diagnostic_literal.
      rewrite MissingAddr. apply VST.msl.seplog.pred_ext; cancel; try apply VST.msl.seplog.derives_refl.
  - set (ts := PTree.set _error (Vptr partial_b Ptrofs.zero) temps).
    destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log live _ _ entered
      Linked Exec Fairly (reader_breaks_to_report ge k ve ts (m_dry jm)) AtEnd) as (report_at & AtReport & ToReport).
    set (spare := (diagnostic_literal gv ___stringlit_18 read_label * (diagnostic_literal gv ___stringlit_17 missing_text * emp))%logic).
    assert (Message : fold_right_sepcon (end_literals gv) =
       (cstring Ers (ConfigWords.bytes partial_record) (Vptr partial_b Ptrofs.zero) * spare)%logic).
    { unfold end_literals, spare. cbn [fold_right_sepcon]. unfold diagnostic_literal.
      rewrite PartialAddr. apply VST.msl.seplog.pred_ext; cancel; try apply VST.msl.seplog.derives_refl. }
    set (keep := (delimiters_at (Vptr wb Ptrofs.zero) * (reader_local_literals gv label *
      (input_stream_at slot f s * (embedded_nul_literal gv * (spare * R)))))%logic).
    assert (Frame : parser_storage cfg gv fb ep p (buffer_members buffer ++ base) err
      (reader_line_storage lb cb xb buffer context * (reader_diag_frame gv log dslot fmt *
        (cstring Ers (ConfigWords.bytes partial_record) (Vptr partial_b Ptrofs.zero) * keep)))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact FullFrame]. unfold parser_storage, phase_commit_resources, preserved, keep.
      rewrite Message. cancel; try apply VST.msl.seplog.derives_refl. }
    assert (Start : PTree.get _start_line ts = Some (Vlong (Int64.repr (rp_start p)))).
    { unfold ts. rewrite PTree.gso by discriminate. rewrite KeptTemps by discriminate. exact (rl_start _ _ _ _ _ Locals). }
    destruct Pending as (_ & _ & (Sizes & _) & Slots).
    destruct (fair_reader_returns_before_commit points program call run ep opened log k lb fb cb xb ts jm
      cfg gv (rp_phase p) (rp_saved p) (rp_slots p) base buffer context err fmt dslot (Vptr partial_b Ptrofs.zero)
      (ConfigWords.bytes partial_record) Ers (Int64.repr (rp_start p)) keep report_at Linked Exec Fairly Owner LogOwner
      ltac:(exists cell, sb, so; auto) (PTree.gss _ _ _) Start
      ltac:(unfold ts; now rewrite PTree.gso by discriminate) ltac:(unfold ts; now rewrite PTree.gso by discriminate)
      Slots Sizes Extent readable_Ers Heap Frame AtReport)
      as (j & after & log' & e & events & LogPointer & FinalOwner & End & EndPath & FinalHeap & Post).
    exists j, after, log', e, events. refine (conj LogPointer (conj FinalOwner (conj End (conj _ (conj (fun Eq : Int.mone = Int.zero => False_rect _ (ltac:(discriminate Eq))) (conj FinalHeap _)))))).
    + eapply (ProductionReaderDelay.reader_number_append _ _ _ _ []); [exact Prefix|].
      exact (ProductionReaderDelay.reader_number_append _ _ _ _ [] _ ToReport EndPath).
    + eapply WritevMemory.use_derives; [|exact Post]. unfold parser_return_storage, preserved, keep. rewrite Message.
      cancel; try apply VST.msl.seplog.derives_refl.
  - set (ts := PTree.set _result (Vint Int.zero) temps).
    assert (NoError : PTree.get _error ts = Some nullval) by (unfold ts; now rewrite PTree.gso by discriminate).
    assert (SameCount : PTree.get _count ts = Some (size_word (Zlength (rp_saved p))))
      by (unfold ts; now rewrite PTree.gso by discriminate).
    destruct (fair_reader_returns_without_line_report points program call run ep opened log k lb fb cb xb ts jm
      cfg gv p base buffer context err dslot fmt Int.zero preserved entered Linked Exec Fairly Owner NoError SameCount
      (PTree.gss _ _ _) Pending Extent Heap FullFrame AtEnd)
      as (j & after & events & Last & Tail & Image & FinalHeap & Post).
    exists j, after, log, err, events. refine (conj eq_refl (conj LogOwner (conj Last (conj _ (conj (fun _ => Image) (conj FinalHeap Post)))))).
    exact (ProductionReaderDelay.reader_number_append _ _ _ _ [] _ Prefix Tail).
Qed.
