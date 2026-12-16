From Coq Require Import Relation_Operators Operators_Properties Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import MainClight MainReadParser ProcessInput ProcessInputClose ProcessCore ProcessDiagnostics ConfigHeapCalls
  DiagnosticHeap StdioToken.
From SemFlow Require ClightLocal ConfigEndDiagnostics ConfigReadReportIO ConfigNumber ConfigWords ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition fclose_cont te k := Clight.Kcall (Some _t'5) linked_reader_caller caller_env te (after_close k).
Definition read_close_cont te k result := fclose_cont (parser_result te result) k.
Definition fclose_reply_temps te reply := PTree.set _t'5 (Vint (close_code reply)) te.
Definition after_close_temps te result reply := fclose_reply_temps (parser_result te result) reply.
Definition read_close_diagnostic := match fst close_parts with Sifthenelse _ f _ => f | _ => Sskip end.
Definition read_return := Sreturn (Some (Etempvar _result tint)).
Definition set_read_failure := Sset _result (Eunop Oneg (Econst_int Int.one tint) tint).
Definition read_close_label := read_global ___stringlit_3.
Definition read_close_kind := ConfigEndDiagnostics.FileErrorReport "close input"%string.
Definition read_close_perror := ConfigEndDiagnostics.end_report_external read_close_kind.
Definition report_close_statement := Scall None (Evar _perror (Tfunction [tptr tuchar] tvoid cc_default))
  [Evar read_close_label (tarray tuchar 12)].
Definition fclose_perror_cont te k err :=
  Clight.Kcall None linked_reader_caller caller_env (fclose_reply_temps te (CloseFailed err))
    (Clight.Kseq set_read_failure (Clight.Kseq read_return k)).
Definition close_perror_cont te k result err := fclose_perror_cont (parser_result te result) k err.
Definition fclose_perror_request label te k err m := Clight.Callstate read_close_perror [label] (fclose_perror_cont te k err) m.
Definition report_close_request label te k result err m :=
  fclose_perror_request label (parser_result te result) k err m.

Theorem linked_reader_close_symbols :
  match ProgramLink.linked with
  | Some program => PTree.get _perror (prog_defmap program) = Some (Gfun read_close_perror) /\
      PTree.get read_close_label (prog_defmap program) = Some (Gvar v___stringlit_3)
  | None => False
  end.
Proof. vm_compute. auto. Qed.

Local Lemma return_context_guard ge te k m reply :
  ordinary_steps ge
    (Clight.Returnstate (Vint (close_code reply)) (fclose_cont te k) m)
    (Clight.State linked_reader_caller (match reply with CloseSucceeded _ => Sskip | CloseFailed _ => read_close_diagnostic end)
      (Clight.Kseq read_return k) caller_env (fclose_reply_temps te reply) m).
Proof.
  unfold fclose_cont, after_close. eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  set (test := Ebinop Oeq (Etempvar _t'5 tint) (Eunop Oneg (Econst_int Int.one tint) tint) tint).
  assert (Test : Clight.eval_expr ge caller_env (fclose_reply_temps te reply) m test
    (match reply with CloseSucceeded _ => Vfalse | CloseFailed _ => Vtrue end)).
  { unfold test. eapply eval_Ebinop with (v1 := Vint (close_code reply)) (v2 := Vint Int.mone).
    - apply eval_Etempvar, PTree.gss.
    - eapply eval_Eunop; [constructor | reflexivity].
    - destruct reply; reflexivity. }
  change (fst close_parts) with (Sifthenelse test read_close_diagnostic Sskip).
  destruct reply.
  - eapply next; [eapply ClightLocal.step_ifthenelse with (b := false); [exact Test | reflexivity] | apply done].
  - eapply next; [eapply ClightLocal.step_ifthenelse with (b := true); [exact Test | reflexivity] | apply done].
Qed.

Local Lemma read_return_value ge te k m code :
  PTree.get _result te = Some (Vint code) ->
  ClightLocal.ordinary_step ge (Clight.State linked_reader_caller read_return k caller_env te m)
    (Clight.Returnstate (Vint code) (Clight.call_cont k) m).
Proof.
  intros Result. unfold read_return. eapply ClightLocal.step_return_1 with (v := Vint code).
  - now apply eval_Etempvar.
  - reflexivity.
  - reflexivity.
Qed.

Theorem read_input_returns_after_fclose_success ge te k m result :
  PTree.get _result te = Some (Vint result) ->
  ordinary_steps ge (Clight.Returnstate (Vint Int.zero) (fclose_cont te k) m)
    (Clight.Returnstate (Vint result) (Clight.call_cont k) m).
Proof.
  intro Result. pose proof (return_context_guard ge te k m (CloseSucceeded None)) as Guard.
  apply Operators_Properties.clos_rt_rt1n. eapply rt_trans; apply Operators_Properties.clos_rt1n_rt.
  - exact Guard.
  - eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [apply read_return_value | apply done].
    unfold fclose_reply_temps. now rewrite PTree.gso by discriminate.
Qed.

Theorem read_input_returns_after_close_success ge te k m result :
  ordinary_steps ge (Clight.Returnstate (Vint Int.zero) (read_close_cont te k result) m)
    (Clight.Returnstate (Vint result) (Clight.call_cont k) m).
Proof.
  apply read_input_returns_after_fclose_success. apply PTree.gss.
Qed.

Local Lemma eval_read_global (ge : Clight.genv) te m id t b :
  Genv.find_symbol ge id = Some b -> access_mode t = By_reference ->
  Clight.eval_expr ge caller_env te m (Evar id t) (Vptr b Ptrofs.zero).
Proof.
  intros Symbol Access. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_global; [apply PTree.gempty | exact Symbol].
  - now apply deref_loc_reference.
Qed.

Theorem read_input_reports_failed_fclose program te k m err :
  ProgramLink.linked = Some program ->
  exists label,
    let ge := Clight.globalenv program in
    Genv.find_symbol ge read_close_label = Some label /\
    ordinary_steps ge (Clight.Returnstate (Vint Int.mone) (fclose_cont te k) m)
      (fclose_perror_request (Vptr label Ptrofs.zero) te k err m).
Proof.
  intros Linked. pose proof linked_reader_close_symbols as Sites. rewrite Linked in Sites.
  destruct Sites as (Reported & Label). apply Genv.find_def_symbol in Label as (label & Symbol & _).
  destruct (defmap_callable _ _ _ Reported) as (fn & Perror & Function).
  exists label. cbn zeta. split; [exact Symbol |].
  pose proof (return_context_guard (Clight.globalenv program) te k m (CloseFailed err)) as Guard.
  apply Operators_Properties.clos_rt_rt1n. eapply rt_trans; apply Operators_Properties.clos_rt1n_rt.
  - exact Guard.
  - change read_close_diagnostic with (Ssequence report_close_statement set_read_failure).
    eapply next; [apply ClightLocal.step_seq |]. eapply next; [|apply done].
    unfold report_close_statement, fclose_perror_request, fclose_perror_cont.
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
    + now apply eval_read_global.
    + eapply eval_Econs with (v1 := Vptr label Ptrofs.zero); [now apply eval_read_global | reflexivity | constructor].
    + now cbn [Genv.find_funct].
Qed.

Theorem read_input_reports_failed_close program te k m result err :
  ProgramLink.linked = Some program ->
  exists label,
    let ge := Clight.globalenv program in
    Genv.find_symbol ge read_close_label = Some label /\
    ordinary_steps ge (Clight.Returnstate (Vint Int.mone) (read_close_cont te k result) m)
      (report_close_request (Vptr label Ptrofs.zero) te k result err m).
Proof. apply read_input_reports_failed_fclose. Qed.

(* After perror returns, the actual handler overwrites the parser result
   with -1 before returning to main. *)
Theorem read_input_returns_after_fclose_report ge te k m err :
  ordinary_steps ge (Clight.Returnstate Vundef (fclose_perror_cont te k err) m)
    (Clight.Returnstate (Vint Int.mone) (Clight.call_cont k) m).
Proof.
  unfold fclose_perror_cont. eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  { unfold set_read_failure. apply ClightLocal.step_set with (v := Vint Int.mone).
    eapply eval_Eunop; [constructor | reflexivity]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply read_return_value, PTree.gss | apply done].
Qed.

Theorem read_input_returns_after_close_report ge te k m result err :
  ordinary_steps ge (Clight.Returnstate Vundef (close_perror_cont te k result err) m)
    (Clight.Returnstate (Vint Int.mone) (Clight.call_cont k) m).
Proof. apply read_input_returns_after_fclose_report. Qed.

Definition closed_read_life w log pid p next_state := diagnostic_host (update_life w pid p (Running next_state)) log.

Local Lemma closed_read_ordinary_steps ge w log pid p s t :
  mapping w = None -> ordinary_steps ge s t ->
  diagnostic_c_steps ge pid (closed_read_life w log pid p s) (closed_read_life w log pid p t).
Proof.
  intros Map Steps. unfold closed_read_life.
  rewrite <- (replace_current_life w pid p (Running s) (Running t)).
  eapply ordinary_diagnostic_steps_schedule; [exact Steps | exact Map | apply PTree.gss | reflexivity].
Qed.

(* The scheduled close consumes the reader state. The concrete continuation
   either returns the parser result or reaches its close-failure diagnostic. *)
Theorem linked_read_input_closes program w log pid p f state ids jm te k result slot old R reply returned :
  let ge := Clight.globalenv program in
  let pending := close_callstate f te k result (m_dry jm) in
  let resumed after := Clight.Returnstate (Vint (close_code reply)) (read_close_cont te k result) (m_dry after) in
  ProgramLink.linked = Some program -> mapping w = None ->
  heap_matches ids jm -> close_input_frame p slot f state old ids R (m_phi jm) ->
  libc_fclose p f pending reply returned ->
  exists after,
    reader_session_step ge (ReadingInput (replace_input_life w log pid p f state ids pending))
      (ReaderFclose pid reply) (ClosedInput (closed_read_life w log pid p (resumed after)) ids) /\
    heap_matches ids after /\ closed_input_frame p slot state (close_errno_after reply old) ids R (m_phi after) /\
    match reply with
    | CloseSucceeded _ => diagnostic_c_steps ge pid (closed_read_life w log pid p (resumed after))
        (closed_read_life w log pid p (Clight.Returnstate (Vint result) (Clight.call_cont k) (m_dry after)))
    | CloseFailed err => exists label, Genv.find_symbol ge read_close_label = Some label /\
        diagnostic_c_steps ge pid (closed_read_life w log pid p (resumed after))
          (closed_read_life w log pid p (report_close_request (Vptr label Ptrofs.zero) te k result err (m_dry after)))
    end.
Proof.
  cbn zeta. intros Linked Map Heap Frame Called.
  destruct (input_fclose_scheduled (Clight.globalenv program) w log pid p f state ids jm (read_close_cont te k result)
    slot old R reply returned Map Heap Frame Called) as (after & Close & Consistent & Resources).
  exists after. split; [exact Close | split; [exact Consistent | split; [exact Resources |]]].
  destruct reply as [changed | err].
  - apply closed_read_ordinary_steps; [exact Map | apply read_input_returns_after_close_success].
  - destruct (read_input_reports_failed_close program te k (m_dry after) result err Linked) as (b & Symbol & Reaches).
    exists b. split; [exact Symbol | now apply closed_read_ordinary_steps].
Qed.

Definition close_report_resources sh msg stderr_slot log R :=
  (stdio_at stderr_slot (stderr_pointer log) log *
   (cstring sh (ConfigWords.bytes (ConfigEndDiagnostics.end_report_text read_close_kind)) msg * R))%logic.

(* The diagnostic runs on the same process after its FILE has been closed.
   The consumed FILE token and caller resources survive even a short write. *)
Theorem read_input_scheduled_close_report ge w log p te k result err msg state ids jm
    sh file_slot stderr_slot R attempt emitted returned :
  let pid := stderr_owner log in
  let kont := close_perror_cont te k result err in
  let pending := report_close_request msg te k result err (m_dry jm) in
  mapping w = None -> heap_matches ids jm ->
  closed_input_frame p file_slot state (Int.repr err) ids
    (close_report_resources sh msg stderr_slot log R) (m_phi jm) ->
  ConfigEndDiagnostics.libc_end_report p (stderr_pointer log) (stderr_error_text log) read_close_kind
    pending attempt emitted returned ->
  exists ret error after,
    let log' := after_end_report log attempt emitted in
    let resumed := Clight.Returnstate Vundef kont (m_dry after) in
    reader_session_step ge (ClosedInput (closed_read_life w log pid p pending) ids)
      (ReaderAfterClose (DiagnosticEnd pid attempt emitted))
      (ClosedInput (closed_read_life w log' pid p resumed) ids) /\
    diagnostic_c_steps ge pid (closed_read_life w log' pid p resumed)
      (closed_read_life w log' pid p (Clight.Returnstate (Vint Int.mone) (Clight.call_cont k) (m_dry after))) /\
    attempt = ConfigEndDiagnostics.end_report_attempt read_close_kind (Int.repr err) /\
    ConfigReadReportIO.report_effect
      (ConfigEndDiagnostics.end_report_bytes (stderr_error_text log) read_close_kind (Int.repr err)) ret error emitted /\
    heap_matches ids after /\
    closed_input_frame p file_slot state (match error with None => Int.repr err | Some e => Int.repr e end) ids
      (close_report_resources sh msg stderr_slot log' R) (m_phi after).
Proof.
  cbn zeta. intros Map Heap Owned Called.
  set (frame := (closed_input_at file_slot state * R)%logic).
  assert (Before : diagnostic_heap_frame sh p stderr_slot log read_close_kind msg (Int.repr err) ids frame (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned].
    unfold diagnostic_heap_frame, ConfigEndDiagnostics.end_report_frame_at, closed_input_frame, close_report_resources, frame.
    cancel. }
  destruct (end_report_scheduled_with_heap ge w log sh p stderr_slot read_close_kind msg (Int.repr err) ids frame jm
    (close_perror_cont te k result err) attempt emitted returned Map Heap Before Called)
    as (ret & error & after & Report & Attempt & Effect & NewHeap & Resources).
  exists ret, error, after. cbn zeta. split.
  - apply SessionClosedStep. exact Report.
  - split.
    + apply closed_read_ordinary_steps; [exact Map | apply read_input_returns_after_close_report].
    + split; [exact Attempt | split; [exact Effect | split; [exact NewHeap |]]].
      eapply WritevMemory.use_derives; [|exact Resources].
      unfold diagnostic_heap_frame, ConfigEndDiagnostics.end_report_frame_at, closed_input_frame, close_report_resources, frame.
      cancel.
Qed.

(* The generated close-failure guard leads to the very call whose reply
   is handled by read_input_scheduled_close_report. *)
Theorem linked_read_input_close_failure program w log p f state ids jm te k result err label
    sh file_slot stderr_slot old R returned :
  let ge := Clight.globalenv program in
  let pid := stderr_owner log in
  let msg := Vptr label Ptrofs.zero in
  let pending := close_callstate f te k result (m_dry jm) in
  let resumed after := Clight.Returnstate (Vint Int.mone) (read_close_cont te k result) (m_dry after) in
  ProgramLink.linked = Some program -> Genv.find_symbol ge read_close_label = Some label -> mapping w = None ->
  heap_matches ids jm -> close_input_frame p file_slot f state old ids
    (close_report_resources sh msg stderr_slot log R) (m_phi jm) ->
  libc_fclose p f pending (CloseFailed err) returned ->
  exists after,
    reader_session_step ge (ReadingInput (replace_input_life w log pid p f state ids pending))
      (ReaderFclose pid (CloseFailed err)) (ClosedInput (closed_read_life w log pid p (resumed after)) ids) /\
    diagnostic_c_steps ge pid (closed_read_life w log pid p (resumed after))
      (closed_read_life w log pid p (report_close_request msg te k result err (m_dry after))) /\
    heap_matches ids after /\
    closed_input_frame p file_slot state (Int.repr err) ids
      (close_report_resources sh msg stderr_slot log R) (m_phi after).
Proof.
  cbn zeta. intros Linked Symbol Map Heap Owned Called.
  destruct (linked_read_input_closes program w log (stderr_owner log) p f state ids jm te k result file_slot old
    (close_report_resources sh (Vptr label Ptrofs.zero) stderr_slot log R) (CloseFailed err) returned
    Linked Map Heap Owned Called) as (after & Close & NewHeap & Frame & b & Label & Guard).
  rewrite Symbol in Label. injection Label as <-.
  exists after. split; [exact Close | split; [exact Guard | auto]].
Qed.
