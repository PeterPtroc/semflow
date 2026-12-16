From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadIO ConfigReadAdvance ConfigReadStart
  ConfigOwned ConfigReadEOF ConfigScan ConfigReadLineScan ConfigReadPrefix ConfigReadState ConfigReadWord
  ConfigReadWordStep ConfigReadTokenLoop ConfigReadTokenStep ConfigTokenizer ConfigReadClose ConfigReadAssembly
  ConfigReadIteration ConfigReadTokenExit ConfigReadLoop ConfigReadReject ConfigReadInvariant.
From SemFlow Require ConfigWords ConfigLex Input.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Fixpoint first_reader_loop s := match s with
  | Ssequence (Sloop _ _ as loop) _ => loop
  | Ssequence _ next => first_reader_loop next
  | _ => Sskip
  end.

Definition reader_outer_loop := first_reader_loop (fn_body f_config_read).

Theorem reader_outer_loop_generated :
  reader_outer_loop = Sloop
    (Ssequence Sskip (Ssequence getline_fragment (Ssequence read_length_guard (Ssequence increment_line
      (Ssequence (Ssequence scan_line nul_exit) reader_tail))))) Sskip.
Proof. reflexivity. Qed.

Section Outer.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation).
Context (initial : InputStream) (past : list DiagnosticAttempt).

Local Definition reader_head := reader_loop_head stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base initial past.
Local Definition step_context := reader_step_context stream_at diagnostics_at.

Definition reader_early_exit :=
  (EX before : InputStream, EX lines : list (list ascii), EX accepted : list string, EX prefix : ReaderPrefix,
   EX saved : list SavedField, EX slots : list val, EX expected : Z, EX start : Z, EX e : int,
   !! (reader_history initial before lines /\ prefix_matches accepted prefix /\ pending_fields prefix saved expected /\
       well_saved saved /\ fields_extent saved slots /\ accepted ++ pending_words saved = read_tokens lines) &&
   reader_line_early_stop stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base past before
     (Zlength lines) expected start prefix saved slots e)%logic.

Definition reader_token_exit :=
  (EX before : InputStream, EX lines : list (list ascii), EX bytes : list ascii,
   EX state : InputStream, EX status : ReadStatus, EX a : IdAllocation,
   !! (reader_history initial before lines /\ getline_effect before (Some bytes) state status /\
       Zlength bytes + 1 <= id_size a < Ptrofs.modulus /\ ~ In ConfigLex.nul bytes) &&
   (rejected_line cfg ptr ep ctx gv (a :: base) a (Zlength lines + 1) (read_tokens lines ++ Input.lex [] bytes) *
     (line_pointer_frame a line * after_read_frame stream_at diagnostics_at f cap gv stderr past state a)))%logic.

Definition reader_outer_exit := orp reader_early_exit reader_token_exit.
Definition outer_iteration := Ssequence (Ssequence reader_front (hd Sskip (find_line_words (fn_body f_config_read)))) check_record.

Definition outer_step_post :=
  {| RA_normal := reader_head; RA_break := reader_outer_exit;
     RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.

Local Lemma config_read_completes_iteration {Espec : OracleKind} before lines bytes state status a :
  reader_history initial before lines -> getline_effect before (Some bytes) state status ->
  Zlength bytes + 1 <= id_size a < Ptrofs.modulus -> ~ In ConfigLex.nul bytes ->
  semax step_context
    ((line_result cfg ptr ep ctx gv (a :: base) a bytes (Zlength lines + 1) (read_tokens lines) *
      line_pointer_frame a line) * after_read_frame stream_at diagnostics_at f cap gv stderr past state a)%logic
    check_record outer_step_post.
Proof.
  intros History Read Fits NoNul. unfold line_result. rewrite !distrib_orp_sepcon.
  match goal with
  | |- semax _ (orp ?P ?Q) _ _ =>
      eapply semax_pre with (P' := (EX done : bool, if done then P else Q)%assert)
  end.
  { apply andp_left2, orp_left; [apply (exp_right true) | apply (exp_right false)]; apply derives_refl. }
  Intros done. destruct done.
  - eapply semax_pre_post; [| | | | | eapply config_read_restarts_after_line; eassumption].
    + apply andp_left2, derives_refl.
    + apply andp_left2, derives_refl.
    + apply andp_left2, FF_left.
    + apply andp_left2, FF_left.
    + intro v. apply andp_left2, FF_left.
  - set (kept := (line_pointer_frame a line * after_read_frame stream_at diagnostics_at f cap gv stderr past state a)%logic).
    pose proof (@config_read_breaks_after_rejected_token stream_at diagnostics_at Espec
      cfg ptr ep ctx gv (a :: base) a (Zlength lines + 1) (read_tokens lines ++ Input.lex [] bytes)) as Reject.
    pose proof (semax_frame _ _ _ _ _ (reader_guard_frame kept) Reject) as Framed.
    eapply semax_pre_post; [| | | | |exact Framed].
    + apply andp_left2. unfold kept. rewrite <- sepcon_assoc.
      apply sepcon_derives; [apply sepcon_derives; [apply line_failed_can_exit, Fits | apply derives_refl] | apply derives_refl].
    + cbn [RA_normal frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + cbn [RA_break frame_ret_assert outer_step_post]. apply andp_left2, orp_right2.
      unfold reader_token_exit. Exists before lines bytes state status a. rewrite prop_true_andp by tauto.
      apply derives_refl.
    + cbn [RA_continue frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
    + intro v. cbn [RA_return frame_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.

Theorem config_read_outer_iteration {Espec : OracleKind} :
  isptr f -> isptr stderr -> semax step_context reader_head outer_iteration outer_step_post.
Proof.
  intros File Stderr. unfold reader_head, reader_loop_head. Intros before lines buffer.
  apply semax_extract_prop. intros (History & Buffer).
  unfold head_at. Intros accepted prefix saved slots expected start e.
  apply semax_extract_prop. intros (Prefix & Pending & Saved & Slots & Tokens).
  pose proof (@config_read_reads_and_tokenizes stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base past
    before (Zlength lines) expected start accepted prefix saved slots e Espec buffer File Stderr Buffer Prefix Pending Saved Slots) as Iteration.
  unfold outer_iteration.
  match type of Iteration with semax _ _ _ ?post => eapply semax_seq with (Q := RA_normal post) end.
  - eapply semax_pre_post; [| | | | |exact Iteration].
    + apply andp_left2, derives_refl.
    + apply andp_left2, derives_refl.
    + apply andp_left2. cbn [RA_break outer_step_post overridePost]. apply orp_right1.
      unfold reader_early_exit. Exists before lines accepted prefix saved slots expected start e.
      rewrite prop_true_andp by tauto. apply derives_refl.
    + apply andp_left2, FF_left.
    + intro v. apply andp_left2, FF_left.
  - cbn [RA_normal]. unfold reader_line_tokenized. rewrite Tokens. Intros bytes state status a.
    apply semax_extract_prop. intros (Read & Fits & NoNul).
    eapply config_read_completes_iteration; eassumption.
Qed.

Theorem config_read_runs_outer_loop {Espec : OracleKind} :
  isptr f -> isptr stderr -> semax step_context reader_head reader_outer_loop (normal_ret_assert reader_outer_exit).
Proof.
  intros File Stderr. rewrite reader_outer_loop_generated. apply semax_loop_noincr. apply -> semax_skip_seq.
  pose proof (config_read_outer_iteration File Stderr) as Iteration.
  match goal with
  | |- semax _ _ ?body _ => assert (Aligned : semax step_context reader_head body outer_step_post)
  end.
  { eapply semax_unfold_seq; [|exact Iteration].
    unfold outer_iteration. rewrite reader_front_generated, reader_tail_generated. reflexivity. }
  eapply semax_pre_post; [| | | | |exact Aligned].
  - apply andp_left2, derives_refl.
  - apply andp_left2, derives_refl.
  - apply andp_left2, derives_refl.
  - apply andp_left2, FF_left.
  - intro v. apply andp_left2, FF_left.
Qed.
End Outer.
