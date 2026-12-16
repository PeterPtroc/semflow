From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigReadIO ConfigReadAdvance ConfigReadStart
  ConfigOwned ConfigReadEOF ConfigScan ConfigReadLineScan ConfigReadPrefix ConfigReadState ConfigReadWord ConfigReadCommit
  ConfigReadWordStep ConfigReadTokenLoop ConfigReadTokenStep ConfigTokenizer ConfigReadClose ConfigReadAssembly
  ConfigReadInvariant ConfigReadIteration ConfigReadTokenExit.
From SemFlow Require ConfigWords ConfigLex ConfigNumber Input.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

(* Complete iterations can include a positive partial read. The stream
   indicator remains set in that case, so a later successful end of input
   reconstructs an entirely normal file read. *)
Inductive reader_history (initial : InputStream) : InputStream -> list (list ascii) -> Prop :=
| ReaderAtStart : reader_history initial initial []
| ReaderAfterLine before lines bytes after status :
    reader_history initial before lines -> getline_effect before (Some bytes) after status ->
    ~ In ConfigLex.nul bytes -> reader_history initial after (lines ++ [bytes]).

Definition read_tokens (lines : list (list ascii)) := concat (map (Input.lex []) lines).

Lemma read_tokens_last lines bytes :
  read_tokens (lines ++ [bytes]) = read_tokens lines ++ Input.lex [] bytes.
Proof. unfold read_tokens. rewrite map_app, concat_app. cbn. now rewrite app_nil_r. Qed.

Lemma file_reads_start_clean s lines : normal_file_reads s lines -> has_error s = false.
Proof. intros Reads. destruct Reads as [from last R | from bytes middle more R _]; inversion R; reflexivity. Qed.

Lemma history_adds_normal_prefix initial before lines : reader_history initial before lines ->
  forall rest, normal_file_reads before rest -> normal_file_reads initial (lines ++ rest).
Proof.
  intros H. induction H as [|before lines bytes after status H IH Read NoNul]; intros rest Finish.
  - exact Finish.
  - pose proof (file_reads_start_clean _ _ Finish) as Clean.
    assert (Normal : normal_read before (Some bytes) after) by (inversion Read; subst; auto; discriminate).
    rewrite <- app_assoc. apply IH. exact (FileReadLine _ _ _ _ Normal Finish).
Qed.

Theorem reader_history_at_clean_eof initial before lines after status :
  reader_history initial before lines -> getline_effect before None after status ->
  at_eof after = true -> has_error after = false ->
  Input.lex [] (unread initial) = read_tokens lines /\ Forall (fun l => ~ In ConfigLex.nul l) lines.
Proof.
  intros H Read EOF Clean. destruct (proj1 (getline_only_clean_eof _ _ _ Read) (conj EOF Clean)) as [_ ->].
  assert (End : normal_read before None after) by (inversion Read; subst; auto).
  split.
  - unfold read_tokens. apply normal_file_reads_lex.
    rewrite <- (app_nil_r lines). eapply history_adds_normal_prefix; [exact H | exact (FileReadEnd _ _ End)].
  - clear - H. induction H; [constructor |]. apply Forall_app. split; [assumption | now repeat constructor].
Qed.

Theorem positive_getline_decreases before bytes after status :
  getline_effect before (Some bytes) after status ->
  (Datatypes.length (unread after) < Datatypes.length (unread before))%nat.
Proof.
  intro Read. inversion Read; subst.
  - eapply nonempty_normal_read_decreases; eassumption.
  - cbn [unread]. rewrite app_length. unfold ssize_line in *.
    match goal with H : 0 < Zlength bytes < _ |- _ => rewrite Zlength_correct in H end.
    lia.
Qed.

Section ReaderLoop.
Context (stream_at : val -> InputStream -> mpred) (diagnostics_at : val -> list DiagnosticAttempt -> mpred).
Context (f line cap ctx cfg ptr : val) (gv : globals) (ep stderr : val) (base : list IdAllocation).
Context (initial : InputStream) (past : list DiagnosticAttempt).

Definition head_at before lines buffer :=
  (EX accepted : list string, EX prefix : ReaderPrefix, EX saved : list SavedField, EX slots : list val,
   EX expected : Z, EX start : Z, EX e : int,
   !! (prefix_matches accepted prefix /\ pending_fields prefix saved expected /\ well_saved saved /\ fields_extent saved slots /\
       accepted ++ pending_words saved = read_tokens lines) &&
   reader_line_input stream_at diagnostics_at f line cap ctx cfg ptr gv ep stderr base past before
     (Zlength lines) expected start prefix saved slots e buffer)%logic.

Definition reader_loop_head :=
  (EX before : InputStream, EX lines : list (list ascii), EX buffer : LineBuffer,
   !! (reader_history initial before lines /\ buffer_extent buffer) && head_at before lines buffer)%logic.

Local Lemma context_can_reset saved : context_at ctx saved |-- context_at ctx Vundef.
Proof. unfold context_at. change Vundef with (default_val (tptr tuchar)). apply data_at_data_at_. Qed.

Theorem normal_line_rejoins before lines bytes state status a :
  reader_history initial before lines -> getline_effect before (Some bytes) state status ->
  Zlength bytes + 1 <= id_size a < Ptrofs.modulus -> ~ In ConfigLex.nul bytes ->
  ((line_done cfg ptr ep ctx gv (a :: base) a bytes (Zlength lines + 1) (read_tokens lines) *
    line_pointer_frame a line) * after_read_frame stream_at diagnostics_at f cap gv stderr past state a
    |-- reader_loop_head)%logic.
Proof.
  intros History Read Fits NoNul. unfold line_done. rewrite !exp_sepcon1. Intros expected start context.
  unfold compare_normal. rewrite !exp_sepcon1. Intros accepted prefix saved slots e.
  unfold line_pointer_frame, line_fixed, after_read_frame, after_read_locals, after_read_cells.
  rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app].
  rewrite <- !insert_prop. repeat (apply derives_extract_prop; intro).
  Exists state (lines ++ [bytes]) (LiveBuffer a). apply andp_right.
  { apply prop_right. split.
    - econstructor; eassumption.
    - cbn [buffer_extent]. pose proof (Zlength_nonneg bytes). lia. }
  unfold head_at. Exists accepted prefix saved slots expected start e. apply andp_right.
  { rewrite read_tokens_last. apply prop_right. tauto. }
  unfold reader_line_input, reader_phase_frame, front_input, before_scan.
  rewrite <- !frame_locals_and_resources.
  unfold reader_locals, word_cells, io_locals, checked_read_cells, io_resources, read_running,
    header_locals, end_locals, diagnostic_resources. cbn [app getline_buffer_at buffer_at buffer_members].
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  change (phase_ledger prefix (a :: base) saved) with (a :: phase_ledger prefix base saved).
  go_lowerx. apply andp_right; [apply prop_right; tauto |].
  cancel. apply context_can_reset.
Qed.

Local Lemma guard_assertion p rho :
  error_guard_input p [] rho = (!! locald_denote (temp _error p) rho && emp)%logic.
Proof.
  unfold error_guard_input, PROPx, LOCALx, local, lift1, SEPx. unfold_lift.
  simpl. apply pred_ext; normalize.
Qed.

Local Lemma normal_line_knows_error bytes lines state a :
  (((line_done cfg ptr ep ctx gv (a :: base) a bytes (Zlength lines + 1) (read_tokens lines) *
    line_pointer_frame a line) * after_read_frame stream_at diagnostics_at f cap gv stderr past state a)
  |-- local (locald_denote (temp _error nullval)))%logic.
Proof.
  unfold line_done. rewrite !exp_sepcon1. Intros expected start context.
  unfold compare_normal. rewrite !exp_sepcon1. Intros accepted prefix saved slots e.
  unfold line_fixed, line_pointer_frame, after_read_frame, after_read_locals.
  rewrite <- !frame_locals_and_resources. unfold reader_locals, word_cells. cbn [app].
  go_lowerx. try (apply prop_right; assumption).
Qed.

Theorem config_read_restarts_after_line {Espec : OracleKind} before lines bytes state status a :
  reader_history initial before lines -> getline_effect before (Some bytes) state status ->
  Zlength bytes + 1 <= id_size a < Ptrofs.modulus -> ~ In ConfigLex.nul bytes ->
  semax (reader_step_context stream_at diagnostics_at)
    ((line_done cfg ptr ep ctx gv (a :: base) a bytes (Zlength lines + 1) (read_tokens lines) *
      line_pointer_frame a line) * after_read_frame stream_at diagnostics_at f cap gv stderr past state a)%logic
    check_record (normal_ret_assert reader_loop_head).
Proof.
  intros History Read Fits NoNul.
  set (P := ((line_done cfg ptr ep ctx gv (a :: base) a bytes (Zlength lines + 1) (read_tokens lines) *
    line_pointer_frame a line) * after_read_frame stream_at diagnostics_at f cap gv stderr past state a)%logic).
  pose proof (@reader_guard_continues stream_at diagnostics_at Espec) as Test.
  pose proof (semax_frame _ _ _ _ _ (reader_guard_frame P) Test) as Framed.
  eapply semax_pre_post; [| | | | |exact Framed].
  - apply andp_left2. intro rho. unfold_lift.
    change (P rho |-- error_guard_input nullval [] rho * P rho).
    rewrite guard_assertion. normalize. apply andp_right; [apply normal_line_knows_error | apply derives_refl].
  - apply andp_left2. cbn [RA_normal frame_ret_assert normal_ret_assert].
    eapply derives_trans; [|apply (normal_line_rejoins before lines bytes state status a); assumption].
    intro rho. unfold_lift. change (error_guard_input nullval [] rho * P rho |-- P rho).
    rewrite guard_assertion. normalize.
  - cbn [RA_break frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - cbn [RA_continue frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
  - intro v. cbn [RA_return frame_ret_assert normal_ret_assert]. rewrite FF_sepcon. apply andp_left2, FF_left.
Qed.
End ReaderLoop.
