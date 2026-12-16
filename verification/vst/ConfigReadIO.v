From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadEOF ConfigReadAdvance ConfigReadStart ConfigOwned.
From SemFlow Require ConfigWords ConfigNumber.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition read_end_branch := Ssequence (Ssequence file_status_fragment handle_end) Sbreak.
Definition read_length_guard := Sifthenelse length_test read_end_branch Sskip.

(* Extract the adjacent read and length guard without reassociating the
   statements that follow the guard in the generated loop body. *)
Fixpoint find_checked_reads (s : statement) : list (statement * statement) :=
  match s with
  | Ssequence (Ssequence (Scall _ (Evar id _) _) (Sset _ _) as call)
      (Ssequence (Sifthenelse (Ebinop Olt (Etempvar n _) _ _) _ _ as guard) _) =>
      if andb (Pos.eqb id _getline) (Pos.eqb n _length) then [(call, guard)] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_checked_reads p ++ find_checked_reads q
  | _ => []
  end.

Theorem checked_reads_generated : find_checked_reads (fn_body f_config_read) = [(getline_fragment, read_length_guard)].
Proof. reflexivity. Qed.

Section ReadIO.
Context (stream_at : val -> InputStream -> mpred).
Context (diagnostics_at : val -> list DiagnosticAttempt -> mpred).

Definition reader_diagnostic_specs := [perror_read_spec diagnostics_at; fprintf_missing_spec diagnostics_at].
Definition reader_io_specs := file_environment stream_at ++ reader_diagnostic_specs.
Definition reader_io_context := func_tycontext f_config_read ConfigWords.Vprog reader_io_specs nil.

Local Lemma reader_io_names : list_norepet (map fst ConfigWords.Vprog ++ map fst reader_io_specs).
Proof. apply ids_distinct_norepet. vm_compute. reflexivity. Qed.

Local Lemma file_in_io : tycontext_sub (file_context stream_at) reader_io_context.
Proof.
  apply tycontext_sub_Gprog_app1; [|exact reader_io_names].
  apply ids_distinct_norepet. vm_compute. reflexivity.
Qed.

Local Lemma end_in_io : tycontext_sub (end_context diagnostics_at) reader_io_context.
Proof.
  apply tycontext_sub_Gprog_app2; [|exact reader_io_names].
  apply ids_distinct_norepet. vm_compute. reflexivity.
Qed.

Definition io_locals f line cap := [lvar _line uchar_ptr line; lvar _capacity tulong cap; temp _input f].
Definition io_resources f line cap state reply buffer other :=
  [data_at Tsh uchar_ptr (buffer_pointer buffer) line; data_at Tsh tulong (buffer_capacity buffer) cap;
   stream_at f state; getline_buffer_at reply buffer; heap_ids (buffer_members buffer ++ other)].
Definition diagnostic_resources gv stderr ep e log :=
  stderr_cell gv stderr :: diagnostics_at stderr log :: ConfigNumber.errno_at ep e :: end_literals gv.
Definition header_locals configured count := [temp _has_config (Val.of_bool configured); temp _count (size_word count)].
Definition end_locals gv error result := [temp _error error; temp _result result; gvars gv].
Definition read_running gv configured count := header_locals configured count ++ end_locals gv nullval (Vint Int.mone).

Local Lemma config_read_on_negative {Espec : OracleKind} f gv stderr ep old past state configured count :
  isptr f -> isptr stderr -> 0 <= count <= 6 ->
  let why := finish_read state configured count in
  semax reader_io_context
    (PROP ()
     (LOCALx (temp _input f :: read_running gv configured count)
       (SEPx (stream_at f state :: diagnostic_resources gv stderr ep old past))))
    read_end_branch
    {| RA_normal := VST.msl.seplog.FF;
       RA_break := EX e : int, PROP ()
                   (LOCALx (temp _input f :: header_locals configured count ++
                            end_locals gv (end_error gv why) (end_result why))
                    (SEPx (stream_at f state :: diagnostic_resources gv stderr ep e (past ++ end_attempt why old))));
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  intros File Stderr Count. cbn zeta. unfold read_end_branch. rewrite <- seq_assoc.
  pose proof (@config_read_tests_eof_and_error stream_at Espec f state) as Status.
  rewrite file_status_fragment_generated in Status. cbn [hd] in Status.
  eapply semax_Delta_subsumption in Status; [|exact file_in_io].
  set (frame := (LOCALx (read_running gv configured count) (SEPx (diagnostic_resources gv stderr ep old past)))%assert).
  assert (Closed : closed_wrt_modvars file_status_fragment frame).
  { unfold file_status_fragment, file_indicator, frame, read_running, header_locals, end_locals.
    cbn [app]. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Closed Status) as StatusFramed.
  eapply semax_seq with (Q := (PROP () LOCAL (temp _input f; temp _t'3 (Val.of_bool (bad_read state)))
      SEP (stream_at f state) * frame)%logic).
  - eapply semax_pre_post; [| | | | |exact StatusFramed].
    + unfold frame. rewrite <- frame_locals_and_resources.
      unfold read_running, header_locals, end_locals, diagnostic_resources. cbn [app]. entailer!.
    + apply andp_left2, derives_refl.
    + cbn [RA_break overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_continue overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - pose proof (@config_read_finishes_read diagnostics_at Espec gv stderr past ep old state configured count) as Finish.
    cbn zeta in Finish. rewrite handle_end_generated in Finish. cbn [hd] in Finish.
    eapply semax_Delta_subsumption in Finish; [|exact end_in_io].
    set (keep := (LOCALx (gvars gv :: temp _input f :: header_locals configured count) (SEPx [stream_at f state]))%assert).
    assert (Kept : closed_wrt_modvars (Ssequence handle_end Sbreak) keep).
    { unfold handle_end, keep, header_locals. cbn [app]. auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Kept Finish) as FinishFramed.
    eapply semax_pre_post; [| | | | |exact FinishFramed].
    + unfold frame, keep, diagnostic_resources. rewrite <- !frame_locals_and_resources.
      unfold read_running, header_locals, end_locals, end_literals. cbn [app]. entailer!.
    + cbn [RA_normal frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_break frame_ret_assert]. rewrite exp_sepcon1. Intros e.
      unfold keep. rewrite <- frame_locals_and_resources. Exists e.
      unfold header_locals, end_locals, diagnostic_resources, end_literals. cbn [app]. entailer!.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
Definition checked_read_cells f line cap state reply buffer other gv stderr ep e log :=
  io_resources f line cap state reply buffer other ++ diagnostic_resources gv stderr ep e log.

Definition after_getline f line cap state reply buffer other gv stderr ep old past configured count :=
  (PROP ()
   (LOCALx (temp _length (getline_value reply) :: io_locals f line cap ++ read_running gv configured count)
    (SEPx (checked_read_cells f line cap state reply buffer other gv stderr ep old past))))%assert.

Definition read_stopped f line cap before other gv stderr ep old past configured count :=
  (EX state : InputStream, EX status : ReadStatus, EX buffer : LineBuffer, EX read_error : int, EX e : int,
    let why := finish_read state configured count in
    PROP (getline_effect before None state status; getline_errno status old read_error; buffer_extent buffer)
    (LOCALx (io_locals f line cap ++ header_locals configured count ++
             end_locals gv (end_error gv why) (end_result why))
      (SEPx (checked_read_cells f line cap state None buffer other gv stderr ep e (past ++ end_attempt why read_error)))) )%assert.

Definition read_continues f line cap before other gv stderr ep old past configured count :=
  (EX bytes : list ascii, EX state : InputStream, EX status : ReadStatus, EX buffer : LineBuffer, EX current : int,
    PROP (getline_effect before (Some bytes) state status; getline_errno status old current; buffer_extent buffer; getline_buffer_fits (Some bytes) buffer)
    (LOCALx (temp _length (getline_value (Some bytes)) :: io_locals f line cap ++ read_running gv configured count)
      (SEPx (checked_read_cells f line cap state (Some bytes) buffer other gv stderr ep current past))))%assert.

Definition checked_read_post f line cap before other gv stderr ep old past configured count :=
  {| RA_normal := read_continues f line cap before other gv stderr ep old past configured count;
     RA_break := read_stopped f line cap before other gv stderr ep old past configured count;
     RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.

Local Lemma config_read_checks_length {Espec : OracleKind} f line cap before state reply status buffer other
    gv stderr ep old current past configured count :
  isptr f -> isptr stderr -> 0 <= count <= 6 ->
  getline_effect before reply state status -> getline_errno status old current -> buffer_extent buffer -> getline_buffer_fits reply buffer ->
  semax reader_io_context
    (after_getline f line cap state reply buffer other gv stderr ep current past configured count)
    read_length_guard (checked_read_post f line cap before other gv stderr ep old past configured count).
Proof.
  intros File Stderr Count Read Errno Extent Fits.
  assert (Len : reply_fits reply) by (destruct Read; cbn [reply_fits]; auto).
  unfold read_length_guard, length_test, after_getline, checked_read_cells, io_locals, io_resources,
    read_running, header_locals, end_locals, diagnostic_resources. cbn [app].
  destruct reply as [bytes |]; unfold getline_value, getline_count;
    unfold reader_io_context, checked_read_post; simplify_func_tycontext; abbreviate_semax; Intros;
    forward_if.
  - exfalso.
    change (Int64.signed (Int64.repr (getline_count (Some bytes))) < Int64.signed Int64.zero) in H.
    rewrite (getline_count_signed _ Len) in H.
    change (Zlength bytes < 0) in H. pose proof (Zlength_nonneg bytes). lia.
  - forward. cbn [RA_normal].
    unfold read_continues, checked_read_cells, io_locals, io_resources,
      read_running, header_locals, end_locals, diagnostic_resources. cbn [app].
    Exists bytes state status buffer current. entailer!.
  - pose proof (@config_read_on_negative Espec f gv stderr ep current past state configured count File Stderr Count) as Negative.
    cbn zeta in Negative.
    set (keep_buffer := (LOCALx [lvar _line uchar_ptr line; lvar _capacity tulong cap]
      (SEPx [data_at Tsh uchar_ptr (buffer_pointer buffer) line; data_at Tsh tulong (buffer_capacity buffer) cap;
             buffer_at buffer; heap_ids (buffer_members buffer ++ other)]))%assert).
    assert (Kept : closed_wrt_modvars read_end_branch keep_buffer).
    { unfold read_end_branch, file_status_fragment, file_indicator, handle_end, keep_buffer. auto 50 with closed. }
    pose proof (semax_frame _ _ _ _ _ Kept Negative) as NegativeFramed.
    eapply semax_pre_post; [| | | | |exact NegativeFramed].
    + unfold keep_buffer, read_running, header_locals, end_locals, diagnostic_resources, end_literals.
      rewrite <- frame_locals_and_resources. cbn [app getline_buffer_at]. entailer!.
    + cbn [RA_normal frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_break frame_ret_assert]. rewrite exp_sepcon1. Intros e.
      unfold keep_buffer. rewrite <- frame_locals_and_resources.
      try unfold POSTCONDITION, abbreviate. cbn [RA_break]. unfold read_stopped. Exists state status buffer current e.
      unfold checked_read_cells, io_locals, io_resources, header_locals, end_locals,
        diagnostic_resources, end_literals. cbn [app getline_buffer_at]. entailer!.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - exfalso. vm_compute in H. intuition congruence.
Qed.
Definition checked_read_statement (pair : statement * statement) := let '(call, guard) := pair in Ssequence call guard.

Theorem config_read_checked_getline {Espec : OracleKind} f line cap before buffer other
    gv stderr ep old past configured count :
  isptr f -> isptr stderr -> 0 <= count <= 6 -> buffer_extent buffer ->
  semax reader_io_context
    (PROP ()
     (LOCALx (io_locals f line cap ++ read_running gv configured count)
       (SEPx (checked_read_cells f line cap before None buffer other gv stderr ep old past))))
    (checked_read_statement (hd (Sskip, Sskip) (find_checked_reads (fn_body f_config_read))))
    (checked_read_post f line cap before other gv stderr ep old past configured count).
Proof.
  intros File Stderr Count Extent. rewrite checked_reads_generated. cbn [hd checked_read_statement].
  pose proof (@config_read_getline stream_at Espec f line cap before buffer other ep old) as Get.
  rewrite getline_fragment_generated in Get. cbn [hd] in Get.
  eapply semax_Delta_subsumption in Get; [|exact file_in_io].
  set (keep := (LOCALx (read_running gv configured count)
    (SEPx (stderr_cell gv stderr :: diagnostics_at stderr past :: end_literals gv)))%assert).
  assert (Kept : closed_wrt_modvars getline_fragment keep).
  { unfold getline_fragment, keep, read_running, header_locals, end_locals. cbn [app]. auto 50 with closed. }
  pose proof (semax_frame _ _ _ _ _ Kept Get) as GetFramed.
  match type of GetFramed with semax _ _ _ ?post => eapply semax_seq with (Q := RA_normal post) end.
  - eapply semax_pre_post; [| | | | |exact GetFramed].
    + unfold keep. rewrite <- frame_locals_and_resources.
      unfold io_locals, checked_read_cells, io_resources, read_running, header_locals, end_locals,
        diagnostic_resources. cbn [app getline_buffer_at]. entailer!.
    + apply andp_left2, derives_refl.
    + cbn [RA_break overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_continue overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return overridePost frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - cbn [RA_normal frame_ret_assert normal_ret_assert]. rewrite !exp_sepcon1.
    unfold keep. Intros reply state status updated current.
    rewrite <- frame_locals_and_resources. Intros.
    eapply semax_pre; [|apply (config_read_checks_length f line cap before state reply status updated other
        gv stderr ep old current past configured count); assumption].
    unfold after_getline, checked_read_cells, io_locals, io_resources, read_running, header_locals, end_locals,
      diagnostic_resources. cbn [app]. entailer!.
Qed.
End ReadIO.
