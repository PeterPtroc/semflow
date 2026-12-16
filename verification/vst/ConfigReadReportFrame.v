From Coq Require Import Strings.String.
From VST.msl Require Import predicates_hered.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem binop_lemmas4.
From SemFlow Require Import ConfigClight ConfigOwned ConfigGetline ConfigLineInput ConfigReadStart
  ConfigReadIO ConfigReadIteration ConfigReadPrefix ConfigReadState ConfigReadWord ConfigReadAdvance ConfigReadOpen
  ConfigReadEOF ConfigReadExit ConfigReadReject ConfigReadCommit ConfigReadAssembly ConfigReadClose ConfigReadFields ConfigReadInvariant ConfigReadCleanup
  ConfigReadReport ConfigReadReportIO ConfigScan ConfigTokenizer ProcessCore.
From SemFlow Require ConfigWords ConfigNumber WritevMemory.
From compcert Require Import Globalenvs Maps.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Close Scope string_scope.
Import LiftNotation.

Definition line_report_literal gv := diagnostic_literal gv ___stringlit_23 report_format.

(* Only these cells can supply the message pointer at the common loop exit. *)
Definition exit_message_cells cfg gv phase reason :=
  [embedded_nul_literal gv; fold_right_sepcon (stopped_config cfg gv phase reason);
   alloc_message_at gv; fold_right_sepcon (keyword_resources gv); fold_right_sepcon (end_literals gv)].

Lemma exit_message_partition cfg gv initial state phase saved reason pointer message :
  reader_exit_evidence gv initial state phase saved reason -> stopped_error gv phase reason = Some (pointer, message) ->
  exists sh R, readable_share sh /\
    fold_right_sepcon (exit_message_cells cfg gv phase reason) = (cstring sh message pointer * R)%logic.
Proof.
  intros Evidence At. destruct Evidence as
    [before lines accepted final status p fields expected History Read Prefix Pending Tokens
    | before lines accepted final status bs p fields expected History Read Prefix Pending Tokens Nul
    | before lines accepted final status bs p fields rejected History Read Nul Prefix Rejected].
  - destruct (finish_read final (configured p) (Zlength fields)); cbn [stopped_error] in At; try discriminate.
    injection At as <- <-. exists Ers. eexists. split; [apply readable_Ers |].
    unfold exit_message_cells, end_literals, diagnostic_literal. cbn [fold_right_sepcon].
    apply pred_ext; cancel; apply derives_refl.
  - cbn [stopped_error] in At. injection At as <- <-. exists Ers. eexists.
    split; [apply readable_Ers |].
    unfold exit_message_cells, embedded_nul_literal. cbn [fold_right_sepcon].
    apply pred_ext; cancel; apply derives_refl.
  - destruct rejected as [why raw | req reply].
    + destruct why; cbn [stopped_error token_report] in At; unfold advance_label, advance_error in At.
      * unfold exit_message_cells, keyword_resources.
        destruct (configured p); injection At as <- <-; exists Ers; eexists;
          (split; [apply readable_Ers |]);
          unfold keyword_error_at; cbn [fold_right_sepcon bad_keyword_message bad_keyword_symbol];
          apply pred_ext; cancel; apply derives_refl.
      * injection At as <- <-. exists Ers. eexists. split; [apply readable_Ers |].
        unfold exit_message_cells, alloc_message_at. cbn [fold_right_sepcon].
        apply pred_ext; cancel; apply derives_refl.
    + destruct Rejected as (_ & Request & Words & Reply & Refines & HasReport & Rejected).
      cbn [stopped_error token_report] in At.
      destruct (report_partition cfg gv req reply Reply) as [rest Partition].
      destruct (record_partition_after_rejection cfg gv p req reply [] fields Request Reply) as (_ & Cells & Ledger);
        [congruence |].
      exists Ers. eexists. split; [apply readable_Ers |].
      unfold exit_message_cells. cbn [fold_right_sepcon stopped_config rejection_phase_cells].
      rewrite <- Cells, app_assoc, fold_right_sepcon_app, Partition, At.
      cbn [report_string]. apply pred_ext; cancel; apply derives_refl.
Qed.

Lemma load_stderr_cell jm gv b stream R :
  isptr stream -> gv _stderr = Vptr b Ptrofs.zero ->
  (stderr_cell gv stream * R)%logic (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) (Vptr b Ptrofs.zero) = Some stream.
Proof.
  intros Stream Cell Owned. unfold stderr_cell in Owned. rewrite Cell in Owned.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Fit.
  rewrite <- (@mapsto_data_at' ConfigWords.CompSpecs Ers (tptr t_file) stream stream
    (Vptr b Ptrofs.zero) eq_refl eq_refl Fit (JMeq_refl _)) in Owned.
  cbn [Mem.loadv]. apply (WritevMemory.readable_mapsto_load jm Ers (tptr t_file));
    try reflexivity; [apply readable_Ers | destruct stream; try contradiction; discriminate |].
  eapply WritevMemory.from_frame; [apply derives_refl | exact Owned].
Qed.

Local Lemma cstring_valid_for_report jm sh bytes b ofs R : readable_share sh ->
  (cstring sh bytes (Vptr b ofs) * R)%logic (m_phi jm) ->
  Mem.weak_valid_pointer (m_dry jm) b (Ptrofs.unsigned ofs) = true.
Proof.
  intros Read Owned. apply weak_valid_pointer_dry.
  eapply WritevMemory.use_derives; [|exact Owned].
  apply valid_pointer_weak', sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity; exact Read.
Qed.

Section Frame.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation).
Context (initial : InputStream).

Definition exit_local_values start reason phase :=
  [temp _input f; temp _config cfg; gvars gv; lvar _capacity tulong cap; lvar _context uchar_ptr ctx;
   temp _start_line (size_word start); temp _error (report_pointer (stopped_error gv phase reason))].

Local Lemma exit_frame_layout state phase reason buffer start e log context :
  reader_exit_frame stream_at diagnostics_at f cap ctx cfg gv ep stderr state phase reason buffer start e log context =
   (LOCALx (exit_local_values start reason phase)
     (SEPx [stderr_cell gv stderr; ConfigNumber.errno_at ep e;
            fold_right_sepcon (exit_message_cells cfg gv phase reason); stream_at f state;
            data_at Tsh tulong (buffer_capacity buffer) cap; context_at ctx context;
            delimiters_at (gv _whitespace); diagnostics_at stderr log]))%assert.
Proof.
  unfold reader_exit_frame, exit_local_values, exit_message_cells, diagnostic_resources.
  f_equal. apply functional_extensionality. intro rho. unfold SEPx.
  rewrite fold_right_sepcon_app. cbn [fold_right_sepcon]. apply pred_ext; cancel.
Qed.

Theorem reader_exit_report_partition state phase saved reason buffer start log context pointer message :
  reader_exit_evidence gv initial state phase saved reason -> stopped_error gv phase reason = Some (pointer, message) ->
  exists sh R, readable_share sh /\ forall e,
    reader_exit_frame stream_at diagnostics_at f cap ctx cfg gv ep stderr
      state phase reason buffer start e log context =
    (LOCALx (exit_local_values start reason phase)
      (SEPx [cstring sh message pointer; ConfigNumber.errno_at ep e; stderr_cell gv stderr; R]))%assert.
Proof.
  intros Evidence At. destruct (exit_message_partition cfg gv initial state phase saved reason pointer message Evidence At)
    as (sh & Rest & Read & Partition).
  exists sh, (fold_right_sepcon [Rest; stream_at f state; data_at Tsh tulong (buffer_capacity buffer) cap;
    context_at ctx context; delimiters_at (gv _whitespace); diagnostics_at stderr log]).
  split; [exact Read |]. intro e. rewrite exit_frame_layout, Partition.
  f_equal. apply functional_extensionality. intro rho. unfold SEPx.
  cbn [fold_right_sepcon]. apply pred_ext; cancel.
Qed.
End Frame.

Local Definition reader_exit_stack saved result line ptr :=
  [lvar _fields field_array ptr; temp _count (size_word (Zlength (map storage saved)));
   lvar _line uchar_ptr line; temp _result (Vint result)].

Local Definition reader_exit_heap ptr saved slots line buffer base persistent :=
  [data_at Tsh field_array (field_slots (map storage saved) slots) ptr;
    owned (map storage saved); data_at Tsh uchar_ptr (buffer_pointer buffer) line; buffer_at buffer;
    heap_ids (((buffer_members buffer ++ base) ++ map storage saved) ++ persistent)].

Local Definition locals_hold qs rho : Prop :=
  fold_right (fun v P => locald_denote v rho /\ P) True qs.

Local Lemma locals_hold_eval qs rho :
  locals_hold qs rho = fold_right (`and) (`True) (map locald_denote qs) rho.
Proof.
  induction qs as [|q qs IH]; [reflexivity |].
  change ((locald_denote q rho /\ locals_hold qs rho) =
          (locald_denote q rho /\ fold_right (`and) (`True) (map locald_denote qs) rho)).
  now rewrite IH.
Qed.

Local Lemma exit_report_layout rho frame_locals saved slots ptr line buffer base persistent result
    fmt sh message pointer ep e stream_cell rest R :
  ((reader_cleanup_input ptr (map storage saved) slots line buffer base persistent result *
     LOCALx frame_locals (SEPx [cstring sh message pointer; ConfigNumber.errno_at ep e; stream_cell; rest]))%logic rho *
     (cstring Ers (ConfigWords.bytes report_format) fmt * R))%logic =
   (!! locals_hold (reader_exit_stack saved result line ptr ++ frame_locals) rho &&
    (report_strings fmt sh pointer message * (ConfigNumber.errno_at ep e *
      (stream_cell * (fold_right_sepcon (reader_exit_heap ptr saved slots line buffer base persistent) * (rest * R))))))%logic.
Proof.
  unfold reader_cleanup_input. rewrite <- frame_locals_and_resources.
  fold (reader_exit_stack saved result line ptr).
  unfold PROPx, LOCALx, SEPx, local, lift1. cbv beta.
  match goal with |- _ = ?rhs =>
    change ((((!! True && (!! (fold_right (`and) (`True)
    (map locald_denote (reader_exit_stack saved result line ptr ++ frame_locals)) rho) &&
      fold_right_sepcon (reader_exit_heap ptr saved slots line buffer base persistent ++
        [cstring sh message pointer; ConfigNumber.errno_at ep e; stream_cell; rest]))) *
      (cstring Ers (ConfigWords.bytes report_format) fmt * R)) = rhs)%logic)
  end.
  rewrite <- locals_hold_eval. unfold reader_exit_heap, reader_exit_stack, report_strings.
  rewrite fold_right_sepcon_app. cbn [fold_right_sepcon].
  rewrite prop_true_andp by exact I.
  rewrite corable_andp_sepcon1 by apply corable_prop.
  f_equal. apply pred_ext; cancel.
Qed.

Local Lemma known_temp ge ve te id v :
  locald_denote (temp id v) (construct_rho (filter_genv ge) ve te) -> PTree.get id te = Some v.
Proof.
  change (v = force_val (PTree.get id te) /\ v <> Vundef -> PTree.get id te = Some v).
  destruct (PTree.get id te); simpl; intuition congruence.
Qed.

Local Lemma exit_locals_after_stderr ge ve te f cap ctx cfg gv start reason phase saved result line ptr stderr :
  let qs := reader_exit_stack saved result line ptr ++ exit_local_values f cap ctx cfg gv start reason phase in
  locals_hold qs (construct_rho (filter_genv ge) ve te) ->
  locals_hold qs (construct_rho (filter_genv ge) ve (PTree.set _t'17 stderr te)).
Proof.
  cbn [reader_exit_stack exit_local_values app locals_hold fold_right locald_denote].
  unfold_lift. unfold lvar_denote, gvars_denote, eval_id, construct_rho, make_tenv, make_venv.
  cbn [Map.get te_of ve_of ge_of]. repeat rewrite PTree.gso by discriminate. auto.
Qed.

Section Resume.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (stderr : val) (base : list IdAllocation).
Context (initial : InputStream).

Definition finished_with_report ep rho R :=
  (reader_loop_finished stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial rho *
    (line_report_literal gv * R))%logic.

(* The incoming assertion is the actual outer loop's postcondition after
   reader_loop_exit_can_cleanup. Both arms restore the cleanup assertion. *)
Theorem config_read_report_to_cleanup (ge : Clight.genv) pid pr w k ve te jm old R sb so fb fn stream_cell :
  stderr = Vptr sb so ->
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some stream_cell ->
  PTree.get _fprintf ve = None -> Genv.find_symbol ge _fprintf = Some fn ->
  Genv.find_funct_ptr ge fn = Some report_external ->
  PTree.get ___stringlit_23 ve = None -> Genv.find_symbol ge ___stringlit_23 = Some fb ->
  finished_with_report (errno_cell pr) (construct_rho (filter_genv ge) ve te) R (m_phi jm) ->
  let report_state := Clight.State f_config_read report_statement (Clight.Kseq reader_cleanup k) ve te (m_dry jm) in
  report_c_steps ge pid pr w report_state (Clight.State f_config_read reader_cleanup k ve te (m_dry jm)) \/
  exists b ofs number message,
    let pending := pending_line_report k ve te (m_dry jm) stderr (Vptr fb Ptrofs.zero) number (Vptr b ofs) in
    report_c_steps ge pid pr w report_state pending /\
    (forall returned new, libc_line_report pr stderr old pending returned new ->
     exists ret error emitted jm',
       report_c_steps ge pid pr w returned
         (Clight.State f_config_read reader_cleanup k ve (PTree.set _t'17 stderr te) (m_dry jm')) /\
       new = old ++ emitted /\ report_effect (report_bytes number message) ret error emitted /\
       finished_with_report (errno_cell pr) (construct_rho (filter_genv ge) ve (PTree.set _t'17 stderr te)) R (m_phi jm')).
Proof.
  intros Stream StderrLocal StderrGlobal FprintfLocal FprintfGlobal Ext FmtLocal FmtGlobal Owned. cbn zeta.
  unfold finished_with_report, reader_loop_finished in Owned.
  destruct Owned as (reader & frame & Join & Parser & Frame).
  destruct Parser as (state & phase & saved & slots & buffer & reason & start & e & log & context & Pure & Parser).
  destruct Pure as (Evidence & Slots & Saved & Extent).
  set (rho := construct_rho (filter_genv ge) ve te) in *.
  set (cleanup := reader_cleanup_input ptr (map storage saved) slots line buffer base (phase_ids phase) (stopped_result reason)).
  set (reader_frame := reader_exit_frame stream_at diagnostics_at f cap ctx cfg gv (errno_cell pr) stderr
    state phase reason buffer start).
  assert (Owned : (((cleanup * reader_frame e log context)%logic rho) * (line_report_literal gv * R))%logic (m_phi jm)).
  { exists reader, frame. tauto. }
  destruct (stopped_error gv phase reason) as [[p message] |] eqn:Report.
  - destruct (reader_exit_report_partition stream_at diagnostics_at f cap ctx cfg gv (errno_cell pr) stderr initial
      state phase saved reason buffer start log context p message Evidence Report) as (sh & Rest & Read & Partition).
    unfold cleanup, reader_frame in Owned. rewrite Partition in Owned.
    unfold line_report_literal, diagnostic_literal in Owned. rewrite exit_report_layout in Owned.
    destruct Owned as [Locals Mem].
    change (locals_hold (reader_exit_stack saved (stopped_result reason) line ptr ++
      exit_local_values f cap ctx cfg gv start reason phase) rho) in Locals.
    pose proof Locals as Values.
    cbn [reader_exit_stack exit_local_values app locals_hold fold_right] in Values.
    rewrite Report in Values. cbn [report_pointer] in Values.
    assert (Error : locald_denote (temp _error p) rho) by tauto.
    assert (Number : PTree.get _start_line te = Some (size_word start))
      by (apply (known_temp ge ve te); tauto).
    assert (Globals : gvars_denote gv rho) by tauto.
    unfold gvars_denote in Globals.
    assert (Format : gv ___stringlit_23 = Vptr fb Ptrofs.zero).
    { rewrite Globals. change (match Genv.find_symbol ge ___stringlit_23 with Some b => Vptr b Ptrofs.zero | None => Vundef end = Vptr fb Ptrofs.zero).
      now rewrite FmtGlobal. }
    assert (Cell : gv _stderr = Vptr stream_cell Ptrofs.zero).
    { rewrite Globals. change (match Genv.find_symbol ge _stderr with Some b => Vptr b Ptrofs.zero | None => Vundef end = Vptr stream_cell Ptrofs.zero).
      now rewrite StderrGlobal. }
    assert (StringMem : (cstring sh message p * TT)%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Mem]. unfold report_strings. cancel. }
    assert (Ptr : isptr p).
    { assert ((!! isptr p : mpred)%logic (m_phi jm)) as Pure; [|exact Pure].
      eapply WritevMemory.use_derives; [|exact StringMem].
      eapply derives_trans; [apply sepcon_derives; [apply cstring_local_facts | apply derives_refl] |].
      rewrite <- (andp_TT (!! (isptr p /\ Zlength message + 1 < Ptrofs.modulus))) at 1.
      rewrite sepcon_comm, sepcon_andp_prop. apply andp_left1, prop_derives. tauto. }
    destruct p as [| | | | |b ofs]; try contradiction. unfold size_word in Number.
    right. exists b, ofs, (Int64.repr start), message. cbn zeta.
    split.
    + rewrite Stream. eapply report_reaches_call; try eassumption.
      * now apply (known_temp ge ve te).
      * eapply cstring_valid_for_report; eassumption.
      * rewrite <- Stream. eapply load_stderr_cell; [now rewrite Stream | exact Cell |].
        eapply WritevMemory.use_derives; [|exact Mem]. unfold report_strings. cancel. apply derives_refl.
    + intros returned new Call. rewrite Format in Mem.
      destruct (report_call_resumes_cleanup ge pid pr w k ve te jm stderr (Vptr fb Ptrofs.zero) sh (Vptr b ofs)
        (Int64.repr start) message old e _ returned new Read Mem Call) as (ret & error & emitted & jm' & Steps & Bytes & Effect & After).
      exists ret, error, emitted, jm'. split; [exact Steps |]. split; [exact Bytes |]. split; [exact Effect |].
      set (e' := match error with None => e | Some n => Int.repr n end).
      set (rho' := construct_rho (filter_genv ge) ve (PTree.set _t'17 stderr te)).
      assert (Ready : (((cleanup * reader_frame e' log context)%logic rho') * (line_report_literal gv * R))%logic (m_phi jm')).
      { unfold cleanup, reader_frame, line_report_literal, diagnostic_literal.
        rewrite Partition, exit_report_layout. split.
        - now apply exit_locals_after_stderr.
        - now rewrite Format. }
      destruct Ready as (reader' & frame' & Join' & Parser' & Frame').
      unfold finished_with_report, reader_loop_finished. exists reader', frame'.
      split; [exact Join' |]. split; [|exact Frame'].
      exists state, phase, saved, slots, buffer, reason, start, e', log, context.
      split; [exact (conj Evidence (conj Slots (conj Saved Extent))) | exact Parser'].
  - left. apply report_skip_reaches_cleanup, (known_temp ge ve te).
    unfold reader_cleanup_input, reader_exit_frame in Parser. rewrite <- frame_locals_and_resources in Parser.
    destruct Parser as [_ [Locals _]].
    change (fold_right (`and) (`True) (map locald_denote
      (reader_exit_stack saved (stopped_result reason) line ptr ++ exit_local_values f cap ctx cfg gv start reason phase)) rho) in Locals.
    rewrite <- locals_hold_eval in Locals.
    cbn [reader_exit_stack exit_local_values app locals_hold fold_right] in Locals.
    rewrite Report in Locals. cbn [report_pointer] in Locals. tauto.
Qed.
End Resume.
