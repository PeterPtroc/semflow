From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadStart ConfigReadCleanup
  ConfigReadReport ConfigReadEndStep ConfigReadCheckedStep ProcessCore ProcessDiagnostics ProcessInput
  MainReadParser ConfigReadEntryStep ClightStepDeterminism.
From SemFlow Require Import ConfigEndDiagnostics ConfigHeapCalls ConfigGetlineBuffer ConfigOwned ConfigReadEOF ConfigReadExit ConfigReadFields ConfigReadLoop
  ConfigReadPrefix ConfigReadReleaseStep ConfigReadStack ConfigReadState.
From SemFlow Require ClightLocal ConfigReadAssembly ConfigReadInvariant ConfigWords Input MainClight ProcessInputSafety ProgramLink.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition reader_loop_parts := match fst reader_loop_site with
  | Sloop body inc => (body, inc)
  | _ => (Sskip, Sskip)
  end.
Definition reader_finish_cont k := Clight.Kseq (snd reader_loop_site) k.
Definition reader_loop_cont k := Clight.Kloop1 (fst reader_loop_parts) (snd reader_loop_parts) (reader_finish_cont k).

Definition reader_iteration := match fst reader_loop_parts with
  | Ssequence Sskip read => read
  | _ => Sskip
  end.
Definition reader_after_length := match reader_iteration with
  | Ssequence _ (Ssequence _ following) => following
  | _ => Sskip
  end.
Definition reader_report := ProgramLink.rename_stmt config_global report_statement.

Theorem reader_iteration_generated :
  reader_iteration = Ssequence getline_fragment (Ssequence (checked_length_guard (end_handler config_global)) reader_after_length) /\
  snd reader_loop_site = Ssequence reader_report reader_cleanup.
Proof. split; reflexivity. Qed.

Lemma reader_loop_enters_read ge k ve te m :
  ordinary_steps ge
    (Clight.State linked_reader (fst reader_loop_site) (reader_finish_cont k) ve te m)
    (Clight.State linked_reader reader_iteration (reader_loop_cont k) ve te m).
Proof.
  eapply next; [apply ClightLocal.step_loop |].
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Lemma reader_loop_iterates ge k ve te m :
  ordinary_steps ge
    (Clight.State linked_reader Sskip (reader_loop_cont k) ve te m)
    (Clight.State linked_reader (fst reader_loop_site) (reader_finish_cont k) ve te m).
Proof.
  eapply next; [apply ClightLocal.step_skip_or_continue_loop1; now left |].
  eapply next; [apply ClightLocal.step_skip_loop2 | apply done].
Qed.

Lemma reader_breaks_to_report_at ge k ve te m pending :
  ordinary_steps ge
    (Clight.State linked_reader Sbreak (Clight.Kseq pending (reader_loop_cont k)) ve te m)
    (Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve te m).
Proof.
  eapply next; [apply ClightLocal.step_break_seq |].
  eapply next; [apply ClightLocal.step_break_loop1 |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  rewrite (proj2 reader_iteration_generated).
  eapply next; [apply ClightLocal.step_seq | apply done].
Qed.

Lemma reader_breaks_to_report ge k ve te m :
  ordinary_steps ge
    (Clight.State linked_reader Sbreak (Clight.Kseq reader_after_length (reader_loop_cont k)) ve te m)
    (Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve te m).
Proof. exact (reader_breaks_to_report_at ge k ve te m reader_after_length). Qed.

Local Lemma linked_report_skips_empty ge code k ve te m :
  PTree.get _error te = Some nullval ->
  ClightLocal.ordinary_step ge (Clight.State code reader_report k ve te m)
    (Clight.State code Sskip k ve te m).
Proof.
  intro Empty.
  pose proof (line_report_skips_empty_error ge code k ve te m Empty) as Plain.
  inversion Plain; subst;
    try solve [match goal with H : _ \/ _ |- _ => destruct H; discriminate end].
  match goal with
  | Case : (if ?b then _ else _) = Sskip |- _ => destruct b; [discriminate |]
  end.
  unfold reader_report, report_statement, report_statement_at in *. cbn [ProgramLink.rename_stmt ProgramLink.rename_expr].
  eapply ClightLocal.step_ifthenelse with (b := false); eassumption.
Qed.

Theorem reader_break_reaches_cleanup ge k ve te m :
  PTree.get _error te = Some nullval ->
  ordinary_steps ge
    (Clight.State linked_reader Sbreak (Clight.Kseq reader_after_length (reader_loop_cont k)) ve te m)
    (Clight.State linked_reader reader_cleanup k ve te m).
Proof.
  intro Empty.
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
  - apply reader_breaks_to_report.
  - eapply next; [now apply linked_report_skips_empty |].
    eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

(* The opening control step is the same in every scheduled execution of
   this process. The subsequent ordinary prefix exposes the read site. *)
Theorem reader_loop_step_forced ge w log pid p stream state ids k ve te m event after :
  let s := Clight.State linked_reader (fst reader_loop_site) (reader_finish_cont k) ve te m in
  let t := Clight.State linked_reader (fst reader_loop_parts) (reader_loop_cont k) ve te m in
  mapping w = None -> PTree.get pid (processes w) = Some p -> life p = Running s ->
  ProcessInputSafety.input_event_pid event = pid ->
  input_step ge (input_host (diagnostic_host w log) pid stream state ids) event after ->
  event = InputDiagnostic (DiagnosticCore pid CStep) /\ after = replace_input_life w log pid p stream state ids t.
Proof. cbn zeta. intros. eapply ordinary_input_step_forced; try eassumption. apply ClightLocal.step_loop. Qed.

Definition reader_end_cont k := Clight.Kseq reader_after_length (reader_loop_cont k).

Local Lemma reader_clean_eof_reaches_cleanup ge k ve te m state :
  finish_read state true 0 = CompleteInput ->
  PTree.get _t'3 te = Some (Val.of_bool (bad_read state)) ->
  PTree.get _has_config te = Some Vtrue -> PTree.get _count te = Some (size_word 0) ->
  PTree.get _error te = Some nullval ->
  ordinary_steps ge
    (Clight.State linked_reader (end_handler config_global) (Clight.Kseq Sbreak (reader_end_cont k)) ve te m)
    (Clight.State linked_reader reader_cleanup k ve (PTree.set _result (Vint Int.zero) te) m).
Proof.
  intros Done Bad Config Count Error.
  pose proof (reader_end_reaches_boundary_under ge linked_reader config_global ve (reader_end_cont k) te m state true 0
    nullval 1%positive 1%positive 1%positive 1%positive Bad Config Count ltac:(lia)
    ltac:(rewrite Done; exact I)) as Prefix.
  rewrite Done in Prefix. cbn [reader_end_boundary end_temps] in Prefix.
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
  - exact Prefix.
  - apply reader_break_reaches_cleanup. now rewrite PTree.gso by discriminate.
Qed.

(* The clean EOF branch uses the same return path as the caller's other
   parser outcomes. Its success receipt comes from the read history and
   the accepted prefix, which together account for the entire input. *)
Theorem linked_read_input_clean_eof_to_close program w log pid p f cfg gv initial before state lines
    conf records actors entries caller_te caller_k te jm fb lb cb xb slots buffer ctxv R :
  let ge := Clight.globalenv program in
  let k := parser_cont caller_te caller_k in
  let ve := reader_stack_env lb fb cb xb in
  let phase := AfterHeader conf records actors entries in
  let ids := phase_ids phase in
  let retained := (fold_right_sepcon (phase_cells cfg gv phase) * R)%logic in
  ProgramLink.linked = Some program -> mapping w = None ->
  isptr f -> PTree.get MainClight._input caller_te = Some f -> PTree.get MainClight._config caller_te = Some cfg ->
  reader_history initial before lines -> getline_effect before None state CleanRead ->
  prefix_matches (read_tokens lines) phase ->
  PTree.get _t'3 te = Some (Val.of_bool (bad_read state)) -> PTree.get _has_config te = Some Vtrue ->
  PTree.get _count te = Some (size_word 0) -> PTree.get _error te = Some nullval ->
  Zlength slots = 6 -> buffer_extent buffer -> heap_matches (line_heap buffer ids) jm ->
  reader_cleanup_frame fb (Vptr lb Ptrofs.zero) [] slots buffer [] ids
    (data_at Tsh tulong (buffer_capacity buffer) (Vptr cb Ptrofs.zero) *
     data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * retained)%logic (m_phi jm) ->
  exists events after,
    input_path ge pid
      (replace_input_life w log pid p f state (((buffer_members buffer ++ []) ++ []) ++ ids)
        (Clight.State linked_reader (end_handler config_global) (Clight.Kseq Sbreak (reader_end_cont k)) ve te (m_dry jm))) events
      (replace_input_life w log pid p f state ids (close_callstate f caller_te caller_k Int.zero (m_dry after))) /\
    heap_matches ids after /\ (heap_ids ids * retained)%logic (m_phi after) /\
    exists conf records, Input.valid_input (unread initial) conf records.
Proof.
  cbn zeta. intros Linked Map Stream Input Arg History EOF Grammar Bad Config Count Error Extent Size Heap Own.
  assert (Clean : at_eof state = true /\ has_error state = false).
  { inversion EOF; subst. match goal with H : normal_read _ None _ |- _ => inversion H; subst; auto end. }
  assert (Complete : finish_read state true 0 = CompleteInput).
  { unfold finish_read, bad_read. rewrite (proj1 Clean), (proj2 Clean). reflexivity. }
  assert (Receipt : reader_exit_evidence gv initial state (AfterHeader conf records actors entries) [] (StopRead CompleteInput)).
  { rewrite <- Complete. eapply StoppedAtRead with (expected := 0) (status := CleanRead)
      (accepted := read_tokens lines); try eassumption; try reflexivity. apply app_nil_r. }
  set (cleaned_te := PTree.set _result (Vint Int.zero) te).
  assert (CountAfter : PTree.get _count cleaned_te = Some (size_word (Zlength (map ConfigReadAssembly.storage [])))).
  { rewrite Zlength_nil. unfold cleaned_te. now rewrite PTree.gso by discriminate. }
  pose proof (reader_clean_eof_reaches_cleanup (Clight.globalenv program) (parser_cont caller_te caller_k)
    (reader_stack_env lb fb cb xb) te (m_dry jm) state Complete Bad Config Count Error) as Guard.
  assert (Heap' : heap_matches (((buffer_members buffer ++ []) ++ map ConfigReadAssembly.storage []) ++
    phase_ids (AfterHeader conf records actors entries)) jm).
  { cbn [map]. now rewrite !app_nil_r. }
  destruct (linked_read_input_parser_cleanup program w log pid p f cfg initial state (AfterHeader conf records actors entries)
    [] (StopRead CompleteInput) gv caller_te caller_k cleaned_te (parser_cont caller_te caller_k) jm
    fb lb cb xb slots buffer (buffer_capacity buffer) ctxv R Linked Map Stream Input Arg eq_refl Receipt
    CountAfter (PTree.gss _ _ _) Extent (Forall_nil _) Size Heap' Own)
    as (events & after & Cleanup & HeapAfter & Frame & Destroy & Valid).
  exists events, after. split; [|exact (conj HeapAfter (conj Frame (Valid eq_refl)))].
  change events with ([] ++ events) at 1. eapply input_path_append; [|exact Cleanup].
  apply InputSilent, input_c_steps_replace; assumption.
Qed.
