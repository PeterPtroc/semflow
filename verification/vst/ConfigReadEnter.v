From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigGetline ConfigLineInput ConfigReadStart
  ConfigReadIO ConfigReadIteration ConfigReadPrefix ConfigReadState ConfigReadWordStep ConfigReadAssembly
  ConfigReadCommit ConfigReadFields ConfigReadEOF ConfigReadInvariant ConfigReadLoop ConfigReadOuter
  ConfigReadReport ConfigReadCleanup ConfigReadAdvance ConfigReadWord ConfigScan ConfigTokenizer.
From SemFlow Require ConfigWords ConfigTask.

#[local] Existing Instance ConfigWords.CompSpecs.

(* first_loop_prefix ends with a dummy skip. The actual function goes
   straight from the last initializer to the loop. *)
Definition reader_setup := fold_seq (removelast (unfold_seq reader_prologue)).
Definition reader_before_report := Ssequence reader_setup reader_outer_loop.

Theorem reader_body_generated :
  unfold_seq (fn_body f_config_read) =
  unfold_seq (Ssequence reader_before_report (Ssequence report_statement reader_cleanup)).
Proof. reflexivity. Qed.

Section Enter.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation).
Context (initial : InputStream) (past : list DiagnosticAttempt) (err : int).

Definition reader_caller_frame :=
  (LOCALx [gvars gv]
   (SEPx ([stream_at f initial; heap_ids base; embedded_nul_literal gv;
           fold_right_sepcon (phase_cells cfg gv BeforeHeader);
           delimiters_at (gv _whitespace); alloc_message_at gv;
           fold_right_sepcon (keyword_resources gv)] ++
          diagnostic_resources diagnostics_at gv stderr ep err past)))%assert.

Definition reader_entry :=
  (PROPx [] (LOCALx ([temp _input f; temp _config cfg] ++ reader_stack line ptr cap ctx)
   (SEPx [data_at_ Tsh uchar_ptr line; data_at_ Tsh field_array ptr;
          data_at_ Tsh tulong cap; data_at_ Tsh uchar_ptr ctx])) * reader_caller_frame)%logic.

Local Definition initialized_stack :=
  (PROPx [] (LOCALx (initial_reader_temps f cfg ++ reader_stack line ptr cap ctx)
   (SEPx [data_at Tsh uchar_ptr nullval line; data_at_ Tsh field_array ptr;
          data_at Tsh tulong (Vlong Int64.zero) cap; data_at_ Tsh uchar_ptr ctx])))%assert.

Local Lemma initialized_reader_has_head :
  (initialized_stack * reader_caller_frame |--
   reader_loop_head stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial past)%logic.
Proof.
  unfold reader_loop_head. Exists initial (@nil (list ascii)) (NoBuffer Int64.zero).
  apply andp_right; [apply prop_right; split; [constructor | exact I] |].
  unfold head_at. Exists (@nil string) BeforeHeader (@nil SavedField)
    (default_val field_array) 0 0 err.
  apply andp_right.
  { apply prop_right. unfold prefix_matches, pending_fields, well_saved, fields_extent, field_slots,
      pending_words, read_tokens. repeat split; try constructor; reflexivity. }
  unfold initialized_stack, reader_caller_frame, reader_line_input, reader_phase_frame, front_input,
    before_scan, initial_reader_temps, reader_stack. rewrite <- !frame_locals_and_resources.
  unfold io_locals, read_running, header_locals, end_locals, checked_read_cells, io_resources,
    diagnostic_resources, buffer_capacity, buffer_pointer, getline_buffer_at, buffer_at, buffer_members,
    phase_ledger, phase_ids, phase_tasks, configured, saved_slots, field_slots, saved_texts, context_at.
  cbn [map ConfigTask.known_allocations app fold_right_sepcon]. rewrite !Zlength_nil, !app_nil_r.
  go_lowerx. apply andp_right.
  - apply prop_right. repeat (apply conj; [assumption |]); trivial.
  - unfold data_at_. cancel.
Qed.

Theorem config_read_enters_loop {Espec : OracleKind} :
  semax (reader_step_context stream_at diagnostics_at) reader_entry reader_setup
    (normal_ret_assert (reader_loop_head stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial past)).
Proof.
  pose proof (@config_read_initializes_reader Espec line ptr cap ctx f cfg) as Start.
  assert (Prologue : semax prologue_context
      (PROPx [] (LOCALx ([temp _input f; temp _config cfg] ++ reader_stack line ptr cap ctx)
       (SEPx [data_at_ Tsh uchar_ptr line; data_at_ Tsh field_array ptr;
              data_at_ Tsh tulong cap; data_at_ Tsh uchar_ptr ctx])))%assert
      reader_setup (normal_ret_assert initialized_stack)).
  { apply <- semax_seq_skip. eapply semax_unfold_seq; [|exact Start]. reflexivity. }
  assert (Environment : tycontext_sub prologue_context (reader_step_context stream_at diagnostics_at)).
  { unfold prologue_context, reader_step_context. apply tycontext_sub_Gprog_nil.
    apply ids_distinct_norepet. vm_compute. reflexivity. }
  eapply semax_Delta_subsumption in Prologue; [|exact Environment].
  assert (Closed : closed_wrt_modvars reader_setup reader_caller_frame).
  { unfold reader_caller_frame. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Closed Prologue) as Framed.
  eapply semax_pre_post; [| | | | |exact Framed].
  - apply andp_left2, derives_refl.
  - apply andp_left2, initialized_reader_has_head.
  - cbn [RA_break frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - cbn [RA_continue frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - intro v. cbn [RA_return frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.

Theorem config_read_reaches_postloop {Espec : OracleKind} :
  isptr f -> isptr stderr ->
  semax (reader_step_context stream_at diagnostics_at) reader_entry reader_before_report
    (normal_ret_assert (reader_outer_exit stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial past)).
Proof.
  intros File Stderr. unfold reader_before_report.
  pose proof config_read_enters_loop as Init.
  eapply semax_seq; [|apply config_read_runs_outer_loop; assumption].
  eapply semax_pre_post; [| | | | |exact Init];
    first [apply andp_left2, derives_refl | intro v; apply andp_left2, derives_refl].
Qed.
End Enter.
