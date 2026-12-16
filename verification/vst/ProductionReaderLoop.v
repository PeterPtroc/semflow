From Coq Require Import Lia List Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionConfigImage ProductionReaderImage ConfigClight ConfigGetline ConfigGetlineBuffer ConfigGetlineCall ConfigHeapCalls
  ConfigLineInput ConfigOwned ConfigReadAssembly ConfigReadCommit ConfigReadEndStep ConfigReadEntryStep ConfigReadEOF ConfigReadFlow
  ConfigReadIterationStep ConfigReadLoop ConfigReadPrefix ConfigReadStack ConfigReadStart ConfigReadState ConfigReadWordStep ConfigReadFields
  ConfigRecordDispatchStep ConfigScan ConfigTokenizer MainReadParser ProcessCore ProcessDiagnostics ProcessInput
  ProductionExecution ProductionReaderCommit ProductionReaderDelay ProductionReaderEnd ProductionReaderEntry ProductionReaderIteration
  ProductionReaderLine ProductionReaderPositive ProductionReaderTaskReturn ProductionSingleRoot.
From SemFlow Require ConfigNumber ConfigTask ConfigWords Observation ProcessSleep ProductionDiagnostics ProductionInput
  ProcessInputClose ProgramLink WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition reader_final_resources gv wb label slot (file : OpenInput) R :=
  (delimiters_at (Vptr wb Ptrofs.zero) * (reader_local_literals gv label *
    (input_stream_at slot (stream_pointer file) (stream_state file) * (embedded_nul_literal gv *
      (fold_right_sepcon (end_literals gv) * R)))))%logic.

Definition parser_storage_at_line cfg gv fb ep p base buffer err lb cb xb context file log dslot slot wb label fmt R :=
  parser_storage cfg gv fb ep p (buffer_members buffer ++ base) err
    (reader_line_storage lb cb xb buffer context *
      (reader_diag_frame gv log dslot fmt * reader_final_resources gv wb label slot file R))%logic.

Lemma reader_line_heap_order buffer p base :
  line_heap buffer (parser_ids base p) = parser_ids (buffer_members buffer ++ base) p.
Proof. unfold line_heap, parser_ids, physical_record_ids. now rewrite !app_assoc. Qed.

Local Lemma positive_read_keeps_coherent before line after status :
  getline_effect before (Some line) after status -> at_eof after = true -> unread after = [].
Proof.
  intro Read. inversion Read; subst; [|discriminate].
  match goal with Normal : normal_read _ _ _ |- _ => inversion Normal; subst; cbn; congruence end.
Qed.

Local Lemma actual_getline_clean_or_fault run n j pid payload status rest :
  reader_events_between run n j (reader_read_events pid payload status rest) -> status = CleanRead \/ failure_seen run.
Proof.
  intro Seen. destruct status as [|why|]; [now left| |].
  all: right;
    lazymatch type of Seen with reader_events_between _ _ _ (reader_read_events _ _ ?st _) =>
      apply (observed_reader_failure run n j _ (InputLine pid payload st) pid Seen)
    end; [left; reflexivity | reflexivity].
Qed.

(* The caller can designate any previously closed text blocks. Only the
   parser's own slots can receive transient line or field pointers. *)
Definition reader_progress_image b scratch tasks origin m := forall extra,
  reader_images b [] extra [] origin -> reader_images b scratch extra tasks m.

Local Lemma reader_forget_slots b scratch extra tasks m :
  reader_images b scratch extra tasks m -> reader_images b [] extra tasks m.
Proof.
  intros (Live & Apart & Cfg & Text). split; [intros x [[]|Old]; apply Live; now right|].
  split; [split; [now simpl|exact (proj2 Apart)]|]. split; [exact Cfg|]. intros x Member.
  destruct (Text x Member) as (Other & _ & Closed). split; [exact Other|]. now split.
Qed.

Definition reader_run_return call run ep k b ofs gv wb label fmt slot dslot base initial log R disk_in disk_out origin j :=
  let cfg := Vptr b ofs in
  exists result file log' phase reply err after,
    stream_owner file = root_pid call /\ stream_pointer file = stream_pointer initial /\
    stderr_pointer log' = stderr_pointer log /\ stderr_owner log' = root_pid call /\
    reader_number_current call run ep file log' (base ++ phase_ids phase) j
      (Clight.Returnstate (Vint result) (Clight.call_cont k) (m_dry after)) /\
    disk_input (at_state run j) = disk_in /\ disk_output (at_state run j) = disk_out /\
    reader_finished_ok run (stream_state initial) result phase /\
    (result = Int.zero -> reply = None) /\
    (result = Int.zero -> reader_effect b [] [] (phase_tasks phase) origin (m_dry after)) /\ heap_matches (base ++ phase_ids phase) after /\
    parser_return_storage cfg gv phase reply base ep err log' dslot fmt
      (reader_final_resources gv wb label slot file R) (m_phi after).

Section Loop.
Context (points : ProcessSleep.TimedHost -> ProcessSleep.TimedEvent -> ProcessSleep.TimedHost -> list Observation.Point)
  (program : Clight.program) (call : Invocation) (run : ConcreteRun)
  (ep : val) (k : Clight.cont) (b lb fb cb xb wb label fmt : block) (ofs : ptrofs) (gv : globals)
  (slot dslot : nat) (base : list IdAllocation) (initial : OpenInput) (log : DiagnosticStream) (R : mpred).
Context (disk_in : list ascii) (disk_out : option (list ascii)) (origin : mem).
Let ge := Clight.globalenv program.
Let ve := reader_stack_env lb fb cb xb.
Let cfg := Vptr b ofs.
Let f := stream_pointer initial.
Let opened stream := open_input (root_pid call) f (stream_descriptor initial) (stream_attributes initial) stream.

Definition outer_reader_ready n stream :=
  exists p te jm buffer context err lines,
    reader_history (stream_state initial) stream lines /\ reader_pending_ok p /\
    pending_tokens p = read_tokens lines /\ ReaderLocals cfg f (Zlength lines) p te /\
    buffer_extent buffer /\ (at_eof stream = true -> unread stream = []) /\
    disk_input (at_state run n) = disk_in /\ disk_output (at_state run n) = disk_out /\
    reader_progress_image b (reader_scratch lb fb cb xb) (phase_tasks (rp_phase p)) origin (m_dry jm) /\
    heap_matches (parser_ids (buffer_members buffer ++ base) p) jm /\
    reader_number_current call run ep (opened stream) log (parser_ids (buffer_members buffer ++ base) p)
      n (reader_loop_state k ve te (m_dry jm)) /\
    parser_storage_at_line cfg gv fb ep p base buffer err lb cb xb context (opened stream) log dslot slot wb label fmt R (m_phi jm).

Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (ProductionDiagnostics.linux_integration points) call run.
Hypothesis Fairly : fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run.
Hypothesis Pointer : isptr f.
Hypothesis LogOwner : stderr_owner log = root_pid call.
Hypothesis Sites : ReaderLineSymbols ge gv wb label fmt.
Hypothesis ReportSites : reader_report_bindings ge gv log fmt.
Hypothesis NulSite : return_address_matches ge gv ___stringlit_19.
Hypothesis EndSites : reader_end_symbols ge gv.
Let finished j := reader_run_return call run ep k b ofs gv wb label fmt slot dslot base initial log R disk_in disk_out origin j.

(* Each real getline, including a partial read followed by a sticky error,
   either finishes the call or consumes a nonempty byte span. *)
Theorem fair_reader_outer_iteration n stream :
  outer_reader_ready n stream ->
  (exists j, (n <= j)%nat /\ finished j) \/
  (exists j bytes rest status, (n < j)%nat /\ getline_effect stream (Some bytes) rest status /\ outer_reader_ready j rest).
Proof.
  intros (p & te & jm & buffer & context & err & lines & History & Pending & Tokens & Locals & Extent & Coherent & DiskIn &
    DiskOut & BeforeImage & Heap & (At & Handle & Open & Log & Alloc) & Own).
  set (other := parser_ids base p) in *.
  set (reader_frame := reader_read_frame cfg gv fb xb p context wb label log dslot fmt (fold_right_sepcon (end_literals gv) * R)%logic).
  set (pending := getline_request (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) f (reader_read_k k ve te) (m_dry jm)).
  assert (ReadFrame : getline_frame (process None ep (Running pending)) (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero)
    f slot buffer stream err other reader_frame (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold getline_frame, line_storage, reader_frame, reader_read_frame,
      parser_storage_at_line, parser_storage, phase_commit_resources, reader_line_storage, reader_final_resources, reader_cells.
    cbv beta iota zeta. cbn [errno_cell]. unfold other. rewrite reader_line_heap_order. unfold parser_ids.
    cancel; try apply VST.msl.seplog.derives_refl. }
  rewrite <- reader_line_heap_order in Heap, Alloc. fold other in Heap, Alloc.
  destruct (fair_reader_loop_reads points program call run ep (opened stream) log k lb fb cb xb te jm slot buffer
    err other reader_frame n Linked Exec Fairly At Handle Open eq_refl Log Alloc (rl_input _ _ _ _ _ Locals)
    Pointer Coherent Extent Heap ReadFrame)
    as (j & payload & status & fitted & rest & current & after & Later & Seen & AfterRead & StillOpen & AfterIds &
      SameLog & SameIn & SameOut & NoOutput & ReadImage & Read & Errno & Space & Fits & AfterHeap & AfterFrame).
  assert (AfterImage : reader_progress_image b (reader_scratch lb fb cb xb) (phase_tasks (rp_phase p)) origin (m_dry after)).
  { intros extra Original. apply (ReadImage b (reader_scratch lb fb cb xb) _ (or_introl eq_refl)). now apply BeforeImage. }
  assert (Status : status = CleanRead \/ failure_seen run)
    by exact (actual_getline_clean_or_fault _ _ _ _ _ _ _ Seen).
  assert (OpenFrame : reader_open_frame (at_state run j) (opened rest) log (line_heap fitted other))
    by exact (conj NoOutput (conj StillOpen (conj SameLog AfterIds))).
  destruct payload as [line |].
  - assert (Clean : has_error rest = false \/ failure_seen run).
    { destruct Status as [-> | Fault]; [left|now right]. inversion Read; subst.
      match goal with H : normal_read _ _ _ |- _ => inversion H; reflexivity end. }
    destruct (fair_reader_consumes_positive_read points program call run ep (opened rest) log k lb fb cb xb wb label fmt b ofs gv
      slot dslot (stream_state initial) stream lines status p te after fitted context current base line
      (fold_right_sepcon (end_literals gv) * R)%logic j Linked Exec Fairly eq_refl LogOwner Sites ReportSites NulSite History
      Read Clean Pending Tokens Locals Space Fits AfterHeap AfterFrame (conj AfterRead OpenFrame))
      as [(Bad & final & done_mem & phase & reply & log' & e & events & Accepted & SamePointer & FinalOwner & End & Tail & EndHeap & Final)
        | (a & -> & NoNul & again & next & err' & te' & jm' & ctx & es & NewPending & MoreTokens & MoreLocals & NewHeap & More & Path & LineImage & Frame)].
    + left. exists final. destruct Tail as (EndOrder & EndIn & EndOut & _). split; [lia|].
      exists Int.mone, (opened rest), log', phase, reply, e, done_mem.
      rewrite EndIn, EndOut, SameIn, SameOut.
      assert (NotSuccess : Int.mone = Int.zero -> reply = None) by discriminate.
      assert (BadCode : Int.mone <> Int.zero) by discriminate.
      exact (conj eq_refl (conj eq_refl (conj SamePointer (conj FinalOwner (conj End (conj DiskIn (conj DiskOut
        (conj (or_intror (conj eq_refl (conj Bad Accepted))) (conj NotSuccess (conj (fun Eq => False_rect _ (BadCode Eq)) (conj EndHeap Final))))))))))).
    + right. exists again, line, rest, status.
      destruct Path as (EndOrder & EndIn & EndOut & _). split; [lia|]. split; [exact Read|].
      exists next, te', jm', (LiveBuffer a), ctx, err', (lines ++ [line]).
      assert (NewHistory : reader_history (stream_state initial) rest (lines ++ [line]))
        by (eapply ReaderAfterLine; eassumption).
      rewrite read_tokens_last.
      rewrite Zlength_app, Zlength_cons, Zlength_nil. change (Z.succ 0) with 1.
      rewrite EndIn, EndOut, SameIn, SameOut.
      assert (NextImage : reader_progress_image b (reader_scratch lb fb cb xb) (phase_tasks (rp_phase next)) origin (m_dry jm')).
      { intros extra Original. apply LineImage. now apply AfterImage. }
      exact (conj NewHistory (conj NewPending (conj MoreTokens (conj MoreLocals (conj Space
        (conj (positive_read_keeps_coherent _ _ _ _ Read) (conj DiskIn (conj DiskOut
          (conj NextImage (conj NewHeap (conj More Frame))))))))))).
  - left.
    destruct (fair_reader_returns_at_end points program call run ep (opened rest) log k lb fb cb xb wb label fmt cfg gv
      slot dslot p (Zlength lines) te after fitted context current base R j Linked Exec Fairly eq_refl LogOwner ReportSites EndSites
      Pending Locals Space AfterHeap AfterFrame (conj AfterRead OpenFrame))
      as (final & done_mem & log' & e & events & SamePointer & FinalOwner & End & Tail & Drop & EndHeap & Final).
    set (result := reader_end_result (finish_read rest (configured (rp_phase p)) (Zlength (rp_saved p)))) in *.
    destruct Tail as (EndOrder & EndIn & EndOut & _). exists final. split; [lia|].
    exists result, (opened rest), log', (rp_phase p), None, e, done_mem.
    rewrite EndIn, EndOut, SameIn, SameOut.
    assert (Returned : result = Int.zero -> reader_effect b [] [] (phase_tasks (rp_phase p)) origin (m_dry done_mem)).
    { intros Success extra Original. apply (reader_image_frame _ _ _ _ (Drop Success)).
      eapply reader_forget_slots. now apply AfterImage. }
    exact (conj eq_refl (conj eq_refl (conj SamePointer (conj FinalOwner (conj End (conj DiskIn (conj DiskOut
      (conj (reader_eof_classification gv _ _ _ _ _ _ _ History Read Pending Tokens Status)
        (conj (fun _ => eq_refl) (conj Returned (conj EndHeap Final))))))))))).
Qed.

Theorem fair_reader_outer_loop_returns n stream :
  outer_reader_ready n stream -> exists j, (n <= j)%nat /\ finished j.
Proof.
  apply (reader_iteration_progress_to_exit outer_reader_ready finished fair_reader_outer_iteration).
Qed.

End Loop.

Definition first_pending_record := reader_pending [] BeforeHeader [] (repeat Vundef 6) 0 0.

Definition reader_call_storage cfg gv ep opened log slot dslot wb label fmt base err R :=
  (fold_right_sepcon (phase_cells cfg gv BeforeHeader) * (heap_ids base *
    (ConfigNumber.errno_at ep err * (reader_diag_frame gv log dslot fmt *
      reader_final_resources gv wb label slot opened R))))%logic.

(* Complete source-level parser composition, including private stack entry
   and exit. The record proof, the token rank and the unread-byte rank
   are all applied to the same arbitrary allowed production execution. *)
Theorem fair_config_read_returns points program call run ep opened log caller_te caller_k jm
    b ofs gv wb label fmt slot dslot base err R n :
  let ge := Clight.globalenv program in let cfg := Vptr b ofs in let f := stream_pointer opened in
  let k := parser_cont caller_te caller_k in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> isptr f -> stderr_owner log = root_pid call ->
  ReaderLineSymbols ge gv wb label fmt -> reader_report_bindings ge gv log fmt ->
  return_address_matches ge gv ___stringlit_19 -> reader_end_symbols ge gv ->
  (at_eof (stream_state opened) = true -> unread (stream_state opened) = []) ->
  heap_matches base jm -> reader_call_storage cfg gv ep opened log slot dslot wb label fmt base err R (m_phi jm) ->
  reader_number_current call run ep opened log base n (parser_callstate f cfg caller_te caller_k (m_dry jm)) ->
  exists j, (n <= j)%nat /\
    reader_run_return call run ep k b ofs gv wb label fmt slot dslot base opened log R
      (disk_input (at_state run n)) (disk_output (at_state run n)) (m_dry jm) j.
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Pointer LogOwner Sites ReportSites NulSite EndSites Coherent Heap Owned (At & Open).
  set (cfg := Vptr b ofs) in *. set (f := stream_pointer opened) in *.
  set (k := parser_cont caller_te caller_k) in *.
  destruct (fair_parser_call_enters_loop program _ call run ep f cfg caller_te caller_k jm base
    (reader_call_storage cfg gv ep opened log slot dslot wb label fmt base err R)
    n Linked Exec Fairly At Heap Owned) as (start & lb & fb & cb & xb & after & Later & AtLoop & Resources & Fresh & Stack & Kept & Started).
  destruct Resources as (In & Out & Libc & _ & Handle & _).
  set (te := reader_initialized_temps (parser_parameter_temps f cfg)).
  set (buf := NoBuffer Int64.zero).
  assert (Empty : parser_ids (buffer_members buf ++ base) first_pending_record = base).
  { unfold parser_ids, physical_record_ids, first_pending_record, buf, phase_ids.
    cbn [rp_phase rp_saved phase_tasks ConfigTask.known_allocations buffer_members map app]. rewrite !app_nil_r. reflexivity. }
  assert (InitialFile : open_input (root_pid call) f (stream_descriptor opened) (stream_attributes opened)
    (stream_state opened) = opened).
  { unfold f. destruct opened as [pid pointer fd attr state].
    change (pid = root_pid call) in Owner. now subst pid. }
  assert (Ready : outer_reader_ready call run ep k b lb fb cb xb wb label fmt ofs gv slot dslot base opened log R
    (disk_input (at_state run n)) (disk_output (at_state run n)) (m_dry jm) start (stream_state opened)).
  { exists first_pending_record, te, after, buf, Vundef, err, [].
    assert (Pending : reader_pending_ok first_pending_record).
    { unfold reader_pending_ok, first_pending_record, well_saved, fields_extent. repeat split; try constructor; reflexivity. }
    assert (Locals : ReaderLocals cfg f (Zlength ([] : list ascii)) first_pending_record te)
      by (constructor; reflexivity).
    refine (conj (ReaderAtStart _) (conj Pending (conj eq_refl (conj Locals (conj I (conj Coherent
      (conj In (conj Out _)))))))).
    split.
    { intros extra (Live & Apart & Cfg & Text). split.
      - intros x [Member|Old]; [exact (proj2 (Fresh x Member))|].
        apply (image_live _ _ Stack), Live. now right.
      - split; [split; [intro Member; exact (proj1 (Fresh b Member) (proj1 Cfg))|exact (proj2 Apart)]|].
        split; [now apply Stack|]. intros x Member.
        destruct (Text x Member) as (Other & _ & Closed). split; [exact Other|]. split.
        + intro AtSlot. exact (proj1 (Fresh x AtSlot) (proj1 (Closed (fun _ => true)))).
        + intro d. now apply Stack. }
    unfold f in InitialFile. rewrite Empty, InitialFile. split; [exact Kept|]. split.
    - split; [exact AtLoop|]. unfold reader_open_frame. now rewrite Libc, Handle.
    - eapply WritevMemory.use_derives; [|exact Started].
      unfold parser_storage_at_line, parser_storage, phase_commit_resources, reader_started, reader_call_storage,
        reader_line_storage, saved_slots, saved_texts, context_at, reader_final_resources.
      change (physical_record_ids (rp_phase first_pending_record) (buffer_members buf ++ base) (rp_saved first_pending_record))
        with (parser_ids (buffer_members buf ++ base) first_pending_record). rewrite Empty.
      unfold first_pending_record, buf. cbn [rp_phase rp_saved rp_slots buffer_at map field_slots app fold_right_sepcon].
      change (repeat Vundef 6) with (default_val field_array).
      change Vundef with (default_val uchar_ptr). unfold data_at_. cancel; try apply VST.msl.seplog.derives_refl. }
  destruct (fair_reader_outer_loop_returns points program call run ep k b lb fb cb xb wb label fmt ofs gv slot dslot base
    opened log R (disk_input (at_state run n)) (disk_output (at_state run n)) (m_dry jm) Linked Exec Fairly Pointer LogOwner Sites
    ReportSites NulSite EndSites start (stream_state opened) Ready) as (j & End & Final).
  exists j. split; [lia|exact Final].
Qed.
