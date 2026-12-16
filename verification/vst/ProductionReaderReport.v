From Coq Require Import Lia List.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem binop_lemmas4.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigReadCleanup ConfigReadErrorStep ConfigReadFlow ConfigReadReport ConfigReadReportIO ConfigReadReportFrame ConfigHeapCalls DiagnosticHeap ConfigReadFields ConfigGetline ConfigOwned ConfigReadStart
  ConfigReadReportIO MainReadParser ProcessCore ProcessDiagnostics ProcessInput ProductionExecution
  ProductionReaderEntry ProductionSingleRoot.
From SemFlow Require ClightLocal ConfigNumber ConfigGetlineCall ConfigReadEOF ConfigReadStack ConfigWords ProcessInputClose
  ProgramLink ProductionDiagnostics ProductionInput ProductionReadRequests ProductionReaderRelease
  ConfigReadReleaseStep StdioToken WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Theorem fair_reader_enters_line_report points program call run ep k ve te m stream_cell sb so fmt fn number eb eo n :
  let ge := Clight.globalenv program in
  let message := Vptr eb eo in
  let stderr := Vptr sb so in
  let source := Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve te m in
  let target := pending_line_report_at linked_reader k ve te m stderr (Vptr fmt Ptrofs.zero) number message in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep source (at_state run n) ->
  PTree.get _error te = Some message -> Mem.weak_valid_pointer m eb (Ptrofs.unsigned eo) = true ->
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some stream_cell ->
  Mem.loadv Mptr m (Vptr stream_cell Ptrofs.zero) = Some stderr -> PTree.get _fprintf ve = None ->
  Genv.find_symbol ge _fprintf = Some fn -> Genv.find_funct_ptr ge fn = Some report_external ->
  PTree.get linked_report_fmt ve = None -> Genv.find_symbol ge linked_report_fmt = Some fmt ->
  PTree.get _start_line te = Some (Vlong number) ->
  exists j, (n <= j)%nat /\ single_root call ep target (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  cbn zeta. intros Linked Exec Fairly At Err Valid Unshadowed Stream Load Function Symbol External Format FormatSymbol Number.
  rewrite reader_report_generated in At.
  pose proof (report_control_reaches_call_at (Clight.globalenv program) linked_reader linked_report_fmt k ve te m
    stream_cell sb so fmt fn number eb eo Err Valid Unshadowed Stream Load Function Symbol External Format FormatSymbol Number) as Path.
  exact (fair_single_root_follows_local_kernel_steps program _ call run ep _ _ Linked Exec Fairly Path n At).
Qed.

Definition reader_line_request log fmt number message k m :=
  Clight.Callstate report_external [stderr_pointer log; fmt; Vlong number; message] k m.

Local Lemma reader_line_request_is_not_memory p kind log fmt number message k m returned :
  ~ input_memory_call p kind (reader_line_request log fmt number message k m) returned.
Proof. destruct kind; cbn [input_memory_call]; inversion 1. Qed.

Local Lemma selected_reader_line_report ge w log p f stream ids fmt number message k m event next code :
  PTree.get (stderr_owner log) (processes w) = Some p ->
  life p = Running (reader_line_request log fmt number message k m) ->
  ProcessInputClose.reader_session_step ge (ProcessInputClose.ReadingInput
    (input_host (diagnostic_host w log) (stderr_owner log) f stream ids)) event next ->
  ProductionInput.reader_reply event = Some (stderr_owner log, code) ->
  exists returned emitted,
    code = ExternalOK /\
    event = ProcessInputClose.ReaderInput (InputDiagnostic (DiagnosticLine (stderr_owner log) (line_attempt number emitted))) /\
    next = ProcessInputClose.ReadingInput
      (replace_input_life w (after_line_report log number emitted) (stderr_owner log) p f stream ids returned) /\
    libc_line_report p (stderr_pointer log) (stderr_bytes log)
      (reader_line_request log fmt number message k m) returned (stderr_bytes log ++ emitted).
Proof.
  intros At Live Step Class. inversion Step; subst; clear Step.
  - match goal with Run : input_step _ _ _ _ |- _ => inversion Run; subst; clear Run end.
    + match goal with Run : diagnostic_step _ _ _ _ |- _ => inversion Run; subst; clear Run end.
      * discriminate Class.
      * cbn [ProductionInput.reader_reply] in Class. injection Class as <-.
        match goal with Called : libc_line_report ?caller _ _ ?request ?returned _ |- _ =>
          assert (caller = p) as -> by congruence;
          assert (request = reader_line_request log fmt number message k m) as Same by congruence;
          inversion Same; subst; repeat eexists; exact Called
        end.
      * match goal with Live' : life ?caller = Running ?request |- _ =>
          assert (caller = p) as -> by congruence;
          assert (request = reader_line_request log fmt number message k m) as Same by congruence;
          destruct kind; discriminate Same
        end.
    + match goal with Live' : life ?caller = Running (ConfigGetlineCall.getline_request _ _ _ _ _) |- _ =>
        assert (caller = p) as -> by congruence;
        match type of Live' with life p = Running ?request =>
          assert (request = reader_line_request log fmt number message k m) as Same by congruence; discriminate Same
        end
      end.
    + match goal with Live' : life ?caller = Running (Clight.Callstate (indicator_external indicator) _ _ _) |- _ =>
        assert (caller = p) as -> by congruence;
        match type of Live' with life p = Running ?request =>
          assert (request = reader_line_request log fmt number message k m) as Same by congruence;
          destruct indicator; discriminate Same
        end
      end.
    + match goal with Call : input_memory_call ?caller ?kind ?request ?returned |- _ =>
        assert (caller = p) as -> by congruence;
        assert (request = reader_line_request log fmt number message k m) as -> by congruence;
        exact (False_rect _ (reader_line_request_is_not_memory _ _ _ _ _ _ _ _ _ Call))
      end.
  - match goal with Closed : ProcessInputClose.libc_fclose ?caller _ ?request _ _ |- _ =>
      assert (caller = p) as -> by congruence;
      assert (request = reader_line_request log fmt number message k m) as -> by congruence;
      inversion Closed
    end.
Qed.

Local Lemma reader_line_request_kernel_unsupported ge log fmt number message k m :
  kernel_unsupported ge (reader_line_request log fmt number message k m).
Proof.
  split.
  - intros pid p w action next w' Step. inversion Step; subst; contradiction.
  - intros now req Sleep. inversion Sleep.
Qed.

Theorem fair_reader_line_reply points program call run ep opened log ids fmt number message k m n :
  let request := reader_line_request log fmt number message k m in
  let p := process None ep (Running request) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep request (at_state run n) -> reader_open_frame (at_state run n) opened log ids ->
  stream_owner opened = root_pid call -> stderr_owner log = root_pid call ->
  (exists returned emitted, libc_line_report p (stderr_pointer log) (stderr_bytes log) request returned
    (stderr_bytes log ++ emitted)) ->
  exists j returned emitted,
    (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    libc_line_report p (stderr_pointer log) (stderr_bytes log) request returned (stderr_bytes log ++ emitted) /\
    single_root call ep returned (at_state run (S j)) /\
    reader_open_frame (at_state run (S j)) opened (after_line_report log number emitted) ids /\
    disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\
    acquired_resources (at_state run (S j)) = acquired_resources (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Fairly Root (Handle & Open & Log & Alloc) Owner StderrOwner (possible & output & CanReport).
  set (request := reader_line_request log fmt number message k m) in *.
  set (pid := root_pid call) in *.
  set (p := process None ep (Running request)) in *.
  set (s := at_state run n) in *.
  set (w := host_of s) in *.
  set (f := stream_pointer opened) in *.
  set (stream := stream_state opened) in *.
  set (source := input_host (diagnostic_host w log) pid f stream ids) in *.
  assert (Found : PTree.get pid (processes w) = Some p).
  { unfold w, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Active : ProductionInput.reader_of s = Some (ProcessInputClose.ReadingInput source)).
  { unfold ProductionInput.reader_of, ProductionInput.input_host_of. now rewrite Open, Log, Owner, Alloc. }
  assert (Available : exists event next reply,
      ProcessInputClose.reader_session_step (globalenv program) (ProcessInputClose.ReadingInput source) event next /\
      ProductionInput.reader_reply event = Some (pid, reply)).
  { exists (ProcessInputClose.ReaderInput (InputDiagnostic (DiagnosticLine pid (line_attempt number output)))),
      (ProcessInputClose.ReadingInput (replace_input_life w (after_line_report log number output) pid p f stream ids possible)),
      ExternalOK.
    assert (Report : diagnostic_step (globalenv program) (diagnostic_host w log)
        (DiagnosticLine (stderr_owner log) (line_attempt number output))
        (diagnostic_host (update_life w (stderr_owner log) p (Running possible)) (after_line_report log number output))).
    { eapply ScheduledLineReport; [exact (root_no_mapping _ _ _ _ Root) | now rewrite StderrOwner | reflexivity | exact CanReport]. }
    rewrite StderrOwner in Report. split; [|reflexivity].
    apply ProcessInputClose.SessionRead. apply InputDiagnosticStep. exact Report. }
  assert (Classify : forall before after code, single_root call ep request before -> output_handle before = None ->
    ProductionInput.reader_of before = Some (ProcessInputClose.ReadingInput source) ->
    external_call (ProductionDiagnostics.linux_integration points) program pid code before after ->
    ProductionInput.reader_external program pid code before after).
  { intros before after code Here NoOutput _ Ext.
    eapply ProductionReadRequests.linux_external_at_reader_line_report;
      [|exact (root_no_mapping _ _ _ _ Here) | exact NoOutput | exact Ext].
    unfold current_process. intros proc st Present RunningSource.
    rewrite (root_processes _ _ _ _ Here), PTree.gss in Present. injection Present as <-.
    injection RunningSource as <-. reflexivity. }
  pose proof (reader_line_request_kernel_unsupported (globalenv program) log fmt number message k m) as Kernel.
  change (single_root call ep (Callstate (Ctypes.External (EF_external "fprintf"%string report_sig)
    report_fixed_types tint ConfigReadEOF.fprintf_cc) [stderr_pointer log; fmt; Vlong number; message] k m) s) in Root.
  destruct (ProductionReaderEntry.fair_reader_reply_with_classification points program call run ep
      (EF_external "fprintf"%string report_sig) report_fixed_types tint ConfigReadEOF.fprintf_cc _ k m n
      (ProcessInputClose.ReadingInput source)
      Linked Exec Fairly Kernel Classify Root Handle Active Available)
    as (j & event & next & code & Later & AtCall & Frame & Seen & _ & Actual & Tagged & _ & Projected).
  assert (Live : life p = Running request) by reflexivity.
  assert (Selected : exists returned emitted,
      code = ExternalOK /\
      event = ProcessInputClose.ReaderInput (InputDiagnostic (DiagnosticLine pid (line_attempt number emitted))) /\
      next = ProcessInputClose.ReadingInput
        (replace_input_life w (after_line_report log number emitted) pid p f stream ids returned) /\
      libc_line_report p (stderr_pointer log) (stderr_bytes log) request returned (stderr_bytes log ++ emitted)).
  { assert (Found' : PTree.get (stderr_owner log) (processes w) = Some p) by now rewrite StderrOwner.
    unfold source in Actual. rewrite <- StderrOwner in Actual.
    unfold pid in StderrOwner. rewrite <- StderrOwner in Tagged.
    destruct (selected_reader_line_report _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Found' Live Actual Tagged)
      as (returned & emitted & Code & Event & Next & Called).
    rewrite StderrOwner in Event, Next. exists returned, emitted. exact (conj Code (conj Event (conj Next Called))). }
  destruct Selected as (returned & emitted & -> & -> & -> & Called).
  destruct Frame as (In & Out & BeforeLibc & Acq & Handle' & _).
  unfold s in Open, Alloc.
  exists j, returned, emitted. split; [exact Later |]. split; [exact Seen |]. split; [exact Called |].
  rewrite Projected. split.
  - constructor.
    + exact (root_invocation _ _ _ _ AtCall).
    + change (PTree.set pid (process None ep (Running returned)) (processes w) =
        PTree.set pid (process None ep (Running returned)) (PTree.empty _)).
      unfold w, pid. now rewrite (root_processes _ _ _ _ Root), PTree.set2.
    + exact (root_no_mapping _ _ _ _ Root).
    + exact (root_no_timer _ _ _ _ AtCall).
    + exact (root_no_output _ _ _ _ AtCall).
    + exact (root_not_detached _ _ _ _ AtCall).
    + apply input_phase_ledger_add_heap. exact (root_input_ledger _ _ _ _ AtCall).
  - unfold reader_open_frame. cbn [ProductionInput.project_reader replace_input_life input_diagnostics
       input_state input_heap diagnostic_stderr output_handle libc diagnostics allocations
       disk_input disk_output acquired_resources].
    split.
    + split; [exact (eq_trans Handle' Handle) |]. split; [|exact (conj eq_refl eq_refl)].
      change (option_map (fun file => open_input (stream_owner file) (stream_pointer file)
          (stream_descriptor file) (stream_attributes file) stream) (input_stream (libc (at_state run j))) = Some opened).
      rewrite BeforeLibc, Open. now destruct opened.
    + rewrite BeforeLibc, Alloc, ProductionReadRequests.unchanged_heap_acquires_nothing, app_nil_r.
      exact (conj In (conj Out Acq)).
Qed.

Local Lemma reader_line_reply_available sh p slot log fmt msg text number old ids R jm k :
  isptr (stderr_pointer log) -> readable_share sh ->
  line_report_heap_frame sh p slot log fmt msg text old ids R (m_phi jm) ->
  exists returned emitted,
    libc_line_report p (stderr_pointer log) (stderr_bytes log)
      (reader_line_request log fmt number msg k (m_dry jm)) returned (stderr_bytes log ++ emitted).
Proof.
  intros Stream Readable Owned.
  destruct (owned_line_report_arguments jm fmt sh msg text _ Readable Owned) as (Format & Message).
  set (bytes := report_bytes number text).
  destruct (Z_le_dec (Zlength bytes) Int.max_signed) as [Fits | Large].
  - exists (Returnstate (Vint (Int.repr (Zlength bytes))) k (m_dry jm)), bytes.
    apply RunLineReport with (message := text) (error := None); try assumption; [|reflexivity].
    now apply ReportWritten.
  - assert (Errno : (ConfigNumber.errno_at (errno_cell p) old *
        (report_strings fmt sh msg text * (StdioToken.stdio_at slot (stderr_pointer log) log * (ConfigOwned.heap_ids ids * R))))%logic
        (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. unfold line_report_heap_frame. cancel. }
    destruct (ProductionReaderEntry.errno_owned_access _ _ _ _ Errno) as (_ & b & ofs & At & Access).
    destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 1)) Access) as (m' & Stored).
    assert (StoreErr : set_errno p (m_dry jm) 1 = Some m') by (unfold set_errno; now rewrite At).
    exists (Returnstate (Vint Int.mone) k m'), (firstn 0 bytes).
    apply RunLineReport with (message := text) (error := Some 1); try assumption.
    + exact (ReportWriteFailed bytes 0 Int.mone 1 ltac:(lia)
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; split; congruence)).
Qed.

(* The enabled reply is used only for progress. The stream and errno in
   the postcondition are those of the reply taken by the execution. *)
Theorem fair_reader_line_report_to_cleanup points program call run ep opened log ids jm k ve te
    fmt number msg sh text slot old R n :
  let pid := root_pid call in
  let p := process None ep (Running (pending_line_report_at linked_reader k ve te (m_dry jm)
    (stderr_pointer log) fmt number msg)) in
  let te' := PTree.set _t'17 (stderr_pointer log) te in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (pending_line_report_at linked_reader k ve te (m_dry jm)
    (stderr_pointer log) fmt number msg) (at_state run n) ->
  reader_open_frame (at_state run n) opened log ids ->
  stream_owner opened = pid -> stderr_owner log = pid -> isptr (stderr_pointer log) ->
  heap_matches ids jm -> readable_share sh -> line_report_heap_frame sh p slot log fmt msg text old ids R (m_phi jm) ->
  exists j ret error emitted after,
    let log' := after_line_report log number emitted in
    (n < j)%nat /\ single_root call ep (Clight.State linked_reader reader_cleanup k ve te' (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log' ids /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    reader_events_between run n j [InputDiagnostic (DiagnosticLine pid (line_attempt number emitted))] /\
    report_effect (report_bytes number text) ret error emitted /\ heap_matches ids after /\
    line_report_heap_frame sh p slot log' fmt msg text
      (match error with None => old | Some e => Int.repr e end) ids R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly At Frame Owner DiagOwner Stream Heap Readable Resources.
  set (te' := PTree.set _t'17 (stderr_pointer log) te) in *.
  set (kont := Clight.Kcall None linked_reader ve te' (Clight.Kseq reader_cleanup k)).
  set (p := process None ep (Running (reader_line_request log fmt number msg kont (m_dry jm)))) in *.
  pose proof (reader_line_reply_available sh p slot log fmt msg text number old ids R jm kont Stream Readable Resources) as Available.
  destruct (fair_reader_line_reply points program call run ep opened log ids fmt number msg kont (m_dry jm) n
    Linked Exec Fairly At Frame Owner DiagOwner Available)
    as (reply & returned & emitted & Later & Seen & Called & Returned & ReplyFrame & In & Out & Acq).
  destruct (line_report_realizes_heap sh p slot log fmt msg text number old ids R jm kont returned emitted
    Heap Readable Resources Called) as (ret & error & after & -> & Effect & NewHeap & Post).
  assert (Cleanup : ProcessInput.ordinary_steps (globalenv program)
      (Returnstate (Vint ret) kont (m_dry after)) (Clight.State linked_reader reader_cleanup k ve te' (m_dry after))).
  { unfold kont. eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_returnstate |].
    eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_skip_seq | constructor]. }
  destruct (fair_single_root_follows_ordinary_steps program _ call run ep _ _ Linked Exec Fairly Cleanup (S reply) Returned)
    as (j & End & Final & (FinalIn & FinalOut & FinalLibc & FinalAcq & FinalHandle & _)).
  exists j, ret, error, emitted, after. cbn zeta. split; [lia |]. split; [exact Final |]. split.
  - unfold reader_open_frame. now rewrite FinalLibc, FinalHandle.
  - rewrite FinalIn, FinalOut, FinalAcq. split; [exact In |]. split; [exact Out |]. split; [exact Acq |]. split; [|tauto].
    eapply ReaderEventsCons with (at_reply := reply); [lia | reflexivity | exact Seen | constructor].
Qed.

Theorem fair_reader_reports_error points program call run ep opened log ids jm k te lb fb cb xb
    gv stream_cell sb so fmt number eb eo sh text slot old R n :
  let ge := globalenv program in
  let ve := ConfigReadStack.reader_stack_env lb fb cb xb in
  let msg := Vptr eb eo in
  let fmtp := Vptr fmt Ptrofs.zero in
  let source := State linked_reader reader_report (Kseq reader_cleanup k) ve te (m_dry jm) in
  let resources := (ConfigReadEOF.stderr_cell gv (stderr_pointer log) * R)%logic in
  let p := process None ep (Running source) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> stderr_owner log = root_pid call -> stderr_pointer log = Vptr sb so ->
  Genv.find_symbol ge _stderr = Some stream_cell -> gv _stderr = Vptr stream_cell Ptrofs.zero ->
  Genv.find_symbol ge linked_report_fmt = Some fmt -> PTree.get _error te = Some msg ->
  PTree.get _start_line te = Some (Vlong number) -> heap_matches ids jm -> readable_share sh ->
  line_report_heap_frame sh p slot log fmtp msg text old ids resources (m_phi jm) ->
  single_root call ep source (at_state run n) -> reader_open_frame (at_state run n) opened log ids ->
  exists j ret error emitted after,
    let log' := after_line_report log number emitted in
    let te' := PTree.set _t'17 (stderr_pointer log) te in
    (n < j)%nat /\ single_root call ep (State linked_reader reader_cleanup k ve te' (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log' ids /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    reader_events_between run n j [InputDiagnostic (DiagnosticLine (root_pid call) (line_attempt number emitted))] /\
    report_effect (report_bytes number text) ret error emitted /\ heap_matches ids after /\
    line_report_heap_frame sh p slot log' fmtp msg text
      (match error with None => old | Some e => Int.repr e end) ids resources (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner StderrOwner Stream Stderr Cell Format Err Number Heap Readable Resources Root Frame.
  pose proof linked_reader_report_symbols as Sites. rewrite Linked in Sites. destruct Sites as (Print & _).
  destruct (defmap_callable _ _ _ Print) as (fn & Function & External).
  set (ve := ConfigReadStack.reader_stack_env lb fb cb xb) in *.
  set (p := process None ep (Running (State linked_reader reader_report (Kseq reader_cleanup k) ve te (m_dry jm)))) in *.
  assert (StreamPtr : isptr (stderr_pointer log)) by (rewrite Stream; exact I).
  assert (Load : Mem.loadv Mptr (m_dry jm) (Vptr stream_cell Ptrofs.zero) = Some (stderr_pointer log)).
  { eapply load_stderr_cell with (R := line_report_heap_frame sh p slot log (Vptr fmt Ptrofs.zero) (Vptr eb eo) text old ids R); [exact StreamPtr | exact Cell |].
    eapply WritevMemory.use_derives; [|exact Resources]. unfold line_report_heap_frame. cancel. }
  assert (Valid : Mem.weak_valid_pointer (m_dry jm) eb (Ptrofs.unsigned eo) = true).
  { apply weak_valid_pointer_dry. eapply WritevMemory.use_derives; [|exact Resources].
    eapply VST.msl.seplog.derives_trans with (Q := (cstring sh text (Vptr eb eo) * VST.msl.seplog.TT)%logic).
    - unfold line_report_heap_frame, report_strings. cancel.
    - apply valid_pointer_weak', sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity; exact Readable. }
  destruct (fair_reader_enters_line_report points program call run ep k _ te (m_dry jm) stream_cell sb so fmt fn
    number eb eo n Linked Exec Fairly Root Err Valid eq_refl Stderr ltac:(now rewrite <- Stream)
    eq_refl Function External eq_refl Format Number)
    as (entered & Later & At & Same).
  rewrite <- Stream in At.
  assert (Frame' : reader_open_frame (at_state run entered) opened log ids).
  { destruct Same as (_ & _ & Libc & _ & Handle & _). unfold reader_open_frame. now rewrite Libc, Handle. }
  destruct (fair_reader_line_report_to_cleanup points program call run ep opened log ids jm k _ te
    (Vptr fmt Ptrofs.zero) number (Vptr eb eo) sh text slot old _ entered
    Linked Exec Fairly At Frame' Owner StderrOwner StreamPtr Heap Readable Resources)
    as (j & ret & error & emitted & after & End & Final & FinalFrame & In & Out & Acq & Events & Effect & NewHeap & Post).
  destruct Same as (EarlierIn & EarlierOut & _ & EarlierAcq & _).
  exists j, ret, error, emitted, after. cbn zeta. split; [lia |]. split; [exact Final |]. split; [exact FinalFrame |].
  rewrite In, Out, Acq. split; [exact EarlierIn |]. split; [exact EarlierOut |]. split; [exact EarlierAcq |].
  split; [eapply reader_events_prepend_silent; eassumption | tauto].
Qed.

Theorem fair_reader_skips_empty_report points program call run ep k ve te m n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (State linked_reader reader_report (Kseq reader_cleanup k) ve te m) (at_state run n) ->
  PTree.get _error te = Some (Vptrofs Ptrofs.zero) ->
  exists j, (n <= j)%nat /\ single_root call ep (State linked_reader reader_cleanup k ve te m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly At Empty.
  eapply fair_single_root_follows_ordinary_steps; [exact Linked | exact Exec | exact Fairly | | exact At].
  rewrite reader_report_generated.
  eapply Relation_Operators.rt1n_trans.
  - eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Val.of_bool false); [|reflexivity].
    unfold report_statement_at. unfold report_guard.
    eapply eval_Ebinop with (v1 := Vptrofs Ptrofs.zero) (v2 := Vptrofs Ptrofs.zero).
    + now apply eval_Etempvar.
    + apply ConfigReadReport.report_null_operand.
    + reflexivity.
  - eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_skip_seq | constructor].
Qed.

(* The diagnostic and epilogue share one heap token. The live configuration
   and the caller's frame survive both, including when fprintf writes errno. *)
Theorem fair_reader_returns_reported_error points program call run ep opened log jm k te lb fb cb xb
    gv stream_cell sb so fmt number eb eo sh text slot old all slots buffer base keep capv ctxv R n :
  let ge := globalenv program in
  let ve := ConfigReadStack.reader_stack_env lb fb cb xb in
  let msg := Vptr eb eo in
  let fmtp := Vptr fmt Ptrofs.zero in
  let cell := fun t v b => data_at Tsh t v (Vptr b Ptrofs.zero) in
  let source := State linked_reader reader_report (Kseq reader_cleanup k) ve te (m_dry jm) in
  let p := process None ep (Running source) in
  let ids := (((buffer_members buffer ++ base) ++ all) ++ keep) in
  let stack := (cell field_array (field_slots all slots) fb * owned all *
    cell uchar_ptr (buffer_pointer buffer) lb * buffer_at buffer * cell tulong capv cb * cell uchar_ptr ctxv xb)%logic in
  let stderr_cell := ConfigReadEOF.stderr_cell gv (stderr_pointer log) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> stderr_owner log = root_pid call -> stderr_pointer log = Vptr sb so ->
  Genv.find_symbol ge _stderr = Some stream_cell -> gv _stderr = Vptr stream_cell Ptrofs.zero ->
  Genv.find_symbol ge linked_report_fmt = Some fmt -> PTree.get _error te = Some msg ->
  PTree.get _start_line te = Some (Vlong number) -> heap_matches ids jm -> readable_share sh ->
  PTree.get _count te = Some (size_word (Zlength all)) -> PTree.get _result te = Some (Vint Int.mone) ->
  Zlength (field_slots all slots) = 6 -> Forall (fun a => 0 < id_size a) all -> buffer_extent buffer ->
  line_report_heap_frame sh p slot log fmtp msg text old ids (stderr_cell * (stack * R))%logic (m_phi jm) ->
  single_root call ep source (at_state run n) -> reader_open_frame (at_state run n) opened log ids ->
  exists j ret error emitted releases after,
    let log' := after_line_report log number emitted in
    let err := match error with None => old | Some e => Int.repr e end in
    (n < j)%nat /\ single_root call ep (Returnstate (Vint Int.mone) (Clight.call_cont k) (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log' (base ++ keep) /\ heap_matches (base ++ keep) after /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j (InputDiagnostic (DiagnosticLine (root_pid call) (line_attempt number emitted)) :: releases) /\
    List.length releases = S (List.length all) /\ report_effect (report_bytes number text) ret error emitted /\
    line_report_heap_frame sh p slot log' fmtp msg text err (base ++ keep) (stderr_cell * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner StderrOwner Stream Stderr Cell Format Err Number Heap Readable
    Count Result Extent Positive Size Resources Root Frame.
  destruct (fair_reader_reports_error points program call run ep opened log _ jm k te lb fb cb xb gv stream_cell sb so
    fmt number eb eo sh text slot old _ n Linked Exec Fairly Owner StderrOwner Stream Stderr Cell Format Err Number
    Heap Readable Resources Root Frame)
    as (reported & ret & error & emitted & interim & Later & At & Open & In & Out & _ & Events & Effect & NewHeap & Post).
  cbn zeta in *.
  set (log' := after_line_report log number emitted) in *.
  set (te' := PTree.set _t'17 (stderr_pointer log) te) in *.
  set (err := match error with None => old | Some e => Int.repr e end) in *.
  set (frame := (report_strings (Vptr fmt Ptrofs.zero) sh (Vptr eb eo) text * ConfigNumber.errno_at ep err *
    StdioToken.stdio_at slot (stderr_pointer log') log' * ConfigReadEOF.stderr_cell gv (stderr_pointer log) * R)%logic).
  assert (Clean : ConfigReadReleaseStep.reader_cleanup_frame fb (Vptr lb Ptrofs.zero) all slots buffer base keep
      (data_at Tsh tulong capv (Vptr cb Ptrofs.zero) * data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * frame)%logic
      (m_phi interim)).
  { eapply WritevMemory.use_derives; [|exact Post].
    unfold ConfigReadReleaseStep.reader_cleanup_frame, ConfigReadFieldReleaseStep.field_release_frame,
      frame, line_report_heap_frame. cbn [errno_cell]. cancel. }
  pose proof ConfigReadReleaseStep.linked_reader_cleanup as CleanupSymbols. rewrite Linked in CleanupSymbols.
  destruct CleanupSymbols as (_ & Free).
  destruct (defmap_callable _ _ _ Free) as (free_block & FreeSymbol & FreeExternal).
  assert (Count' : PTree.get _count te' = Some (size_word (Zlength all))).
  { unfold te'. now rewrite PTree.gso by discriminate. }
  assert (Result' : PTree.get _result te' = Some (Vint Int.mone)).
  { unfold te'. now rewrite PTree.gso by discriminate. }
  destruct (ProductionReaderRelease.fair_reader_cleanup_returns points program call run ep opened log' linked_reader te' k interim
    fb lb cb xb free_block all slots buffer base keep capv ctxv frame Int.mone reported
    Linked Exec Fairly Owner eq_refl FreeSymbol FreeExternal Count' Result' Extent Positive Size NewHeap Clean At Open)
    as (j & releases & after & End & Final & FinalFrame & FinalIn & FinalOut & More & Releases & _ & AfterHeap & Owned).
  exists j, ret, error, emitted, releases, after. split; [lia |]. split; [exact Final |]. split; [exact FinalFrame |].
  split; [exact AfterHeap |]. rewrite FinalIn, FinalOut. split; [exact In |]. split; [exact Out |]. split.
  - change (reader_events_between run n j ([InputDiagnostic (DiagnosticLine (root_pid call) (line_attempt number emitted))] ++ releases)).
    eapply reader_events_append with (middle := reported); [lia | exact Events | exact More].
  - split; [exact Releases |]. split; [exact Effect |].
    eapply WritevMemory.use_derives; [|exact Owned]. unfold frame, line_report_heap_frame. cbn [errno_cell]. fold err log'. cancel.
Qed.
