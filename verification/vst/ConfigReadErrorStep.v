From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem binop_lemmas4.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigReadReport ConfigReadReportIO ConfigReadReportFrame
  ConfigReadCleanup ConfigReadStack ConfigReadEndStep ConfigReadFlow MainReadParser ProcessCore ProcessDiagnostics ProcessInput
  DiagnosticHeap ConfigHeapCalls.
From SemFlow Require ClightLocal ConfigWords ConfigReadEOF ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition linked_report_fmt := config_global ___stringlit_23.

Lemma reader_report_generated : reader_report = report_statement_at linked_report_fmt.
Proof. reflexivity. Qed.

Theorem linked_reader_report_symbols :
  match ProgramLink.linked with
  | Some program => PTree.get _fprintf (prog_defmap program) = Some (Gfun report_external) /\
      PTree.get linked_report_fmt (prog_defmap program) = Some (Gvar v___stringlit_23)
  | None => False
  end.
Proof. vm_compute. auto. Qed.

Local Lemma report_steps_replace ge pid w log p f state ids s t :
  mapping w = None -> report_c_steps ge pid p w s t ->
  input_c_steps ge pid (replace_input_life w log pid p f state ids s) (replace_input_life w log pid p f state ids t).
Proof.
  intros Map Steps. apply lift_diagnostic_c_steps. unfold replace_input_life.
  rewrite <- (replace_current_life w pid p (Running s) (Running t)).
  eapply report_c_steps_schedule; [exact Steps | reflexivity | exact Map | apply PTree.gss | reflexivity].
Qed.

(* The renamed literal is the actual format argument in the linked unit.
   Reuse the variadic call rule and carry temporary fields through the
   diagnostic without changing the heap ledger needed for cleanup. *)
Theorem linked_reader_error_report program w log p f state ids jm k te lb fb cb xb slot gv sc fmt sb so
    eb eo sh text number old R :
  let ge := Clight.globalenv program in
  let pid := stderr_owner log in
  let ve := reader_stack_env lb fb cb xb in
  let fmtp := Vptr fmt Ptrofs.zero in
  let msg := Vptr eb eo in
  let te' := PTree.set _t'17 (stderr_pointer log) te in
  let pending := pending_line_report_at linked_reader k ve te (m_dry jm) (stderr_pointer log) fmtp number msg in
  let frame := (ConfigReadEOF.stderr_cell gv (stderr_pointer log) * R)%logic in
  ProgramLink.linked = Some program -> mapping w = None ->
  Genv.find_symbol ge _stderr = Some sc -> gv _stderr = Vptr sc Ptrofs.zero ->
  Genv.find_symbol ge linked_report_fmt = Some fmt -> stderr_pointer log = Vptr sb so ->
  PTree.get _error te = Some msg -> PTree.get _start_line te = Some (Vlong number) ->
  heap_matches ids jm -> readable_share sh -> line_report_heap_frame sh p slot log fmtp msg text old ids frame (m_phi jm) ->
  input_c_steps ge pid
    (replace_input_life w log pid p f state ids
      (Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve te (m_dry jm)))
    (replace_input_life w log pid p f state ids pending) /\
  forall returned emitted,
    libc_line_report p (stderr_pointer log) (stderr_bytes log) pending returned (stderr_bytes log ++ emitted) ->
    exists ret error after,
      let log' := after_line_report log number emitted in
      input_path ge pid (replace_input_life w log pid p f state ids pending)
        [InputDiagnostic (DiagnosticLine pid (line_attempt number emitted))]
        (replace_input_life w log' pid p f state ids (Clight.State linked_reader reader_cleanup k ve te' (m_dry after))) /\
      report_effect (report_bytes number text) ret error emitted /\ heap_matches ids after /\
      line_report_heap_frame sh p slot log' fmtp msg text
        (match error with None => old | Some e => Int.repr e end) ids frame (m_phi after).
Proof.
  cbn zeta. intros Linked Map Stream Global Format Pointer Err Number Heap Readable Resources.
  pose proof linked_reader_report_symbols as Sites. rewrite Linked in Sites. destruct Sites as (Print & _).
  destruct (defmap_callable _ _ _ Print) as (fn & Function & External).
  set (ge := Clight.globalenv program) in *. set (pid := stderr_owner log) in *.
  set (ve := reader_stack_env lb fb cb xb) in *. set (msg := Vptr eb eo) in *.
  set (fmtp := Vptr fmt Ptrofs.zero) in *.
  set (frame := (ConfigReadEOF.stderr_cell gv (stderr_pointer log) * R)%logic) in *.
  assert (Load : Mem.loadv Mptr (m_dry jm) (Vptr sc Ptrofs.zero) = Some (stderr_pointer log)).
  { eapply load_stderr_cell with (R := line_report_heap_frame sh p slot log fmtp msg text old ids R);
      [rewrite Pointer; exact I | exact Global |].
    eapply WritevMemory.use_derives; [|exact Resources].
    unfold line_report_heap_frame, frame. cancel. }
  assert (Valid : Mem.weak_valid_pointer (m_dry jm) eb (Ptrofs.unsigned eo) = true).
  { apply weak_valid_pointer_dry. eapply WritevMemory.use_derives; [|exact Resources].
    eapply VST.msl.seplog.derives_trans with (Q := (cstring sh text msg * VST.msl.seplog.TT)%logic).
    - unfold line_report_heap_frame, report_strings. cancel.
    - apply valid_pointer_weak', sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity; exact Readable. }
  split.
  - apply report_steps_replace; [exact Map |]. rewrite reader_report_generated, Pointer.
    eapply report_reaches_call_at; try eassumption; try reflexivity. now rewrite Pointer in Load.
  - intros returned emitted Called.
    set (kont := Clight.Kcall None linked_reader ve (PTree.set _t'17 (stderr_pointer log) te) (Clight.Kseq reader_cleanup k)).
    destruct (line_report_scheduled_with_heap ge w log p slot fmtp sh msg number text old ids frame jm kont returned emitted
      Map Heap Readable Resources Called) as (ret & error & after & Report & Effect & NewHeap & Post).
    exists ret, error, after. cbn zeta. split; [|tauto].
    eapply InputEmit with (resumed := replace_input_life w (after_line_report log number emitted) pid p f state ids
      (Clight.Returnstate (Vint ret) kont (m_dry after))).
    + apply done.
    + apply InputDiagnosticStep. exact Report.
    + apply InputSilent, input_c_steps_replace; [exact Map |]. unfold kont.
      eapply next; [apply ClightLocal.step_returnstate |].
      eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.
