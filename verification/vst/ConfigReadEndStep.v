From Coq Require Import Lia Relations.Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigOwned ConfigReadStart ConfigReadEOF
  ConfigEndDiagnostics ConfigReadReport ConfigReadReportIO ProcessCore ProcessDiagnostics ProcessInput
  ProgramLink StdioToken.
From SemFlow Require ClightLocal ConfigNumber ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition end_handler ren := rename_stmt ren handle_end.
Definition config_global := renamed_global ConfigClight.prog (ceiling units) 2%positive.

Theorem linked_reader_end_handler :
  match linked with
  | Some program =>
      (match PTree.get _config_read (prog_defmap program) with
       | Some (Gfun (Ctypes.Internal code)) =>
           find_handle_end (fn_body code) = [Ssequence (end_handler config_global) Sbreak]
       | _ => False
       end) /\
      PTree.get _perror (prog_defmap program) = Some (Gfun (end_report_external ReadErrorReport)) /\
      PTree.get _fprintf (prog_defmap program) = Some (Gfun (end_report_external MissingConfigReport)) /\
      map (fun id => PTree.get (config_global id) (prog_defmap program))
        [___stringlit_18; ___stringlit_17; ___stringlit_16] =
        map (fun v => Some (Gvar v)) [v___stringlit_18; v___stringlit_17; v___stringlit_16]
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Section EndHandler.
Context (ge : Clight.genv) (code : Clight.function) (ren : ident -> ident) (ve : Clight.env).

Local Definition global_ref symbol b :=
  PTree.get (ren symbol) ve = None /\ Genv.find_symbol ge (ren symbol) = Some b.
Local Definition external_at symbol ef :=
  exists b, global_ref symbol b /\ Genv.find_funct_ptr ge b = Some ef.

Local Lemma eval_global_reference te m id t b :
  global_ref id b -> access_mode t = By_reference ->
  Clight.eval_expr ge ve te m (Evar (ren id) t) (Vptr b Ptrofs.zero).
Proof.
  intros [Shadow Symbol] Access.
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_global.
  - now apply deref_loc_reference.
Qed.

Local Lemma next s mid t : ClightLocal.ordinary_step ge s mid -> ordinary_steps ge mid t -> ordinary_steps ge s t.
Proof. intros Step Rest. eapply Relation_Operators.rt1n_trans; eassumption. Qed.

Definition end_temps why stderr partial te : Clight.temp_env := match why with
  | FailedRead => te
  | MissingHeader => PTree.set _t'22 stderr te
  | PartialRecord => PTree.set _error partial te
  | CompleteInput => PTree.set _result (Vint Int.zero) te
  end.
Definition end_call_temps kind (stderr : val) (te : Clight.temp_env) := match kind with
  | ReadErrorReport | FileErrorReport _ => te
  | MissingConfigReport => PTree.set _t'22 stderr te
  end.
Definition end_report_cont kind stderr k te := Clight.Kcall None code ve
  (end_call_temps kind stderr te) (Clight.Kseq Sbreak k).

Definition reader_end_boundary why k te m stderr label missing partial := match why with
  | FailedRead => end_report_request ReadErrorReport stderr label (end_report_cont ReadErrorReport stderr k te) m
  | MissingHeader => end_report_request MissingConfigReport stderr missing (end_report_cont MissingConfigReport stderr k te) m
  | _ => Clight.State code Sbreak k ve (end_temps why stderr partial te) m
  end.

Definition end_branch_bindings why m stderr sb lb mb pb := match why with
  | FailedRead => external_at _perror (end_report_external ReadErrorReport) /\ global_ref ___stringlit_18 lb
  | MissingHeader => isptr stderr /\ global_ref _stderr sb /\ Mem.loadv Mptr m (Vptr sb Ptrofs.zero) = Some stderr /\
      external_at _fprintf (end_report_external MissingConfigReport) /\ global_ref ___stringlit_17 mb
  | PartialRecord => global_ref ___stringlit_16 pb
  | CompleteInput => True
  end.

(* Split the generated handler at the two external calls. The clean and
   incomplete-record branches reach the actual break without libc. *)
Theorem reader_end_reaches_boundary_under k te m state configured count stderr sb lb mb pb :
  PTree.get _t'3 te = Some (Val.of_bool (bad_read state)) ->
  PTree.get _has_config te = Some (Val.of_bool configured) ->
  PTree.get _count te = Some (size_word count) -> 0 <= count <= 6 ->
  end_branch_bindings (finish_read state configured count) m stderr sb lb mb pb ->
  ordinary_steps ge (Clight.State code (end_handler ren) (Clight.Kseq Sbreak k) ve te m)
    (reader_end_boundary (finish_read state configured count) k te m stderr
      (Vptr lb Ptrofs.zero) (Vptr mb Ptrofs.zero) (Vptr pb Ptrofs.zero)).
Proof.
  intros Bad Config Count Bounds Bindings.
  unfold finish_read in Bindings. unfold finish_read, end_handler. cbn [handle_end rename_stmt rename_expr].
  eapply next; [eapply ClightLocal.step_ifthenelse with (b := bad_read state) (v1 := Val.of_bool (bad_read state)) |].
  - now apply eval_Etempvar.
  - destruct (bad_read state); reflexivity.
  - destruct (bad_read state) eqn:BadRead; cbn [reader_end_boundary].
    + destruct Bindings as ((fn & Perror & PerrorDef) & Label).
      eapply next; [|constructor]. unfold end_report_request, end_report_cont, end_call_temps.
      eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
      * now apply eval_global_reference.
      * eapply eval_Econs with (v1 := Vptr lb Ptrofs.zero); [now apply eval_global_reference | reflexivity | constructor].
      * now cbn [Genv.find_funct].
    + eapply next; [eapply ClightLocal.step_ifthenelse with (b := negb configured) (v1 := Val.of_bool (negb configured)) |].
      * eapply eval_Eunop with (v1 := Val.of_bool configured); [now apply eval_Etempvar | destruct configured; reflexivity].
      * destruct configured; reflexivity.
      * destruct configured; cbn [negb reader_end_boundary].
        -- assert (Test : Int64.eq (Int64.repr count) Int64.zero = Z.eqb count 0).
           { unfold Int64.eq. rewrite Int64.unsigned_repr, Int64.unsigned_zero by rep_lia.
             destruct (zeq count 0) as [E | N].
             - symmetry. apply Z.eqb_eq. exact E.
             - symmetry. apply Z.eqb_neq. exact N. }
           eapply next; [eapply ClightLocal.step_ifthenelse with (b := negb (Z.eqb count 0))
             (v1 := Val.of_bool (negb (Z.eqb count 0))) |].
           ++ eapply eval_Ebinop with (v1 := size_word count) (v2 := Vint Int.zero).
              ** now apply eval_Etempvar.
              ** apply eval_Econst_int.
              ** change (Some (Val.of_bool (negb (Int64.eq (Int64.repr count) Int64.zero))) =
                          Some (Val.of_bool (negb (Z.eqb count 0)))).
                 rewrite Test. destruct (Z.eqb count 0); reflexivity.
           ++ destruct (Z.eqb count 0); reflexivity.
           ++ destruct (Z.eqb count 0); cbn [reader_end_boundary end_temps];
                eapply next; [|eapply next; [apply ClightLocal.step_skip_seq | constructor]
                             | |eapply next; [apply ClightLocal.step_skip_seq | constructor]].
              ** apply ClightLocal.step_set, eval_Econst_int.
              ** apply ClightLocal.step_set. now apply eval_global_reference.
        -- destruct Bindings as (LiveStderr & Stderr & Load & (fmt & Printf & PrintfDef) & Missing).
           eapply next; [apply ClightLocal.step_seq |].
           eapply next; [|eapply next; [apply ClightLocal.step_skip_seq |]].
           ++ apply ClightLocal.step_set. destruct Stderr as (Shadow & Symbol).
              eapply eval_Elvalue with (loc := sb) (ofs := Ptrofs.zero) (bf := Full); [now apply eval_Evar_global |].
              eapply deref_loc_value; [reflexivity | exact Load].
           ++ eapply next; [|constructor]. unfold end_report_request, end_report_cont.
              cbn [end_call_temps]. eapply ClightLocal.step_call with (vf := Vptr fmt Ptrofs.zero); try reflexivity.
              ** now apply eval_global_reference.
              ** eapply eval_Econs with (v1 := stderr); [apply eval_Etempvar, PTree.gss | |].
                 --- destruct stderr; try contradiction; reflexivity.
                 --- eapply eval_Econs with (v1 := Vptr mb Ptrofs.zero); [now apply eval_global_reference | reflexivity | constructor].
              ** now cbn [Genv.find_funct].
Qed.

Theorem reader_end_reaches_boundary k te m state configured count stderr sb lb mb pb :
  PTree.get _t'3 te = Some (Val.of_bool (bad_read state)) ->
  PTree.get _has_config te = Some (Val.of_bool configured) ->
  PTree.get _count te = Some (size_word count) -> 0 <= count <= 6 ->
  isptr stderr -> global_ref _stderr sb -> Mem.loadv Mptr m (Vptr sb Ptrofs.zero) = Some stderr ->
  external_at _perror (end_report_external ReadErrorReport) ->
  external_at _fprintf (end_report_external MissingConfigReport) ->
  global_ref ___stringlit_18 lb -> global_ref ___stringlit_17 mb -> global_ref ___stringlit_16 pb ->
  ordinary_steps ge (Clight.State code (end_handler ren) (Clight.Kseq Sbreak k) ve te m)
    (reader_end_boundary (finish_read state configured count) k te m stderr
      (Vptr lb Ptrofs.zero) (Vptr mb Ptrofs.zero) (Vptr pb Ptrofs.zero)).
Proof.
  intros Bad Config Count Bounds Ptr Stderr Load Perror Printf Label Missing Partial.
  apply reader_end_reaches_boundary_under with (sb := sb); try assumption.
  destruct (finish_read state configured count); cbn [end_branch_bindings]; tauto.
Qed.

End EndHandler.

Definition stderr_call_frame p slot log kind msg err R :=
  end_report_frame p kind msg err (stdio_at slot (stderr_pointer log) log * R)%logic.

Local Lemma advance_stderr_call_frame jm p slot log kind msg err R attempt emitted :
  stderr_call_frame p slot log kind msg err R (m_phi jm) ->
  exists jm', m_dry jm' = m_dry jm /\
    stderr_call_frame p slot (after_end_report log attempt emitted) kind msg err R (m_phi jm').
Proof.
  intro Owned. unfold stderr_call_frame, end_report_frame, end_report_frame_at in *.
  set (unchanged := (ConfigNumber.errno_at (errno_cell p) err *
    (cstring Ers (ConfigWords.bytes (end_report_text kind)) msg * R))%logic).
  assert (Frame : (stdio_at slot (stderr_pointer log) log * unchanged)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold unchanged. cancel. }
  destruct (stdio_update_preserves_frame _ slot (stderr_pointer log) log
    (after_end_report log attempt emitted) unchanged Frame) as (jm' & (Dry & _ & _) & Post).
  exists jm'. split; [exact Dry |]. eapply WritevMemory.use_derives; [|exact Post].
  unfold unchanged. change (stderr_pointer (after_end_report log attempt emitted)) with (stderr_pointer log).
  cancel.
Qed.

Theorem end_report_scheduled_to_break ge code ve k te w p log f state ids slot kind msg jm old R attempt emitted returned :
  let pid := stderr_owner log in
  let stderr := stderr_pointer log in
  let kont := end_report_cont code ve kind stderr k te in
  let pending := end_report_request kind stderr msg kont (m_dry jm) in
  mapping w = None ->
  stderr_call_frame p slot log kind msg old R (m_phi jm) ->
  libc_end_report p stderr (stderr_error_text log) kind pending attempt emitted returned ->
  exists ret error jm',
    let log' := after_end_report log attempt emitted in
    let brk := Clight.State code Sbreak k ve (end_call_temps kind stderr te) (m_dry jm') in
    input_path ge pid (replace_input_life w log pid p f state ids pending)
      [InputDiagnostic (DiagnosticEnd pid attempt emitted)] (replace_input_life w log' pid p f state ids brk) /\
    attempt = end_report_attempt kind old /\
    report_effect (end_report_bytes (stderr_error_text log) kind old) ret error emitted /\
    stderr_call_frame p slot log' kind msg (match error with None => old | Some e => Int.repr e end) R (m_phi jm').
Proof.
  cbn zeta. intros Map Owned Called.
  destruct (end_report_realizes_call _ _ _ _ _ _ _ _ _ _ _ _ Owned Called)
    as (ret & error & j & Attempt & Return & Effect & _ & Kept).
  destruct (advance_stderr_call_frame _ _ _ _ _ _ _ _ attempt emitted Kept) as (jm' & Dry & Post).
  exists ret, error, jm'. cbn zeta. split; [|tauto].
  set (pid := stderr_owner log). set (stderr := stderr_pointer log).
  set (pending := end_report_request kind stderr msg (end_report_cont code ve kind stderr k te) (m_dry jm)) in *.
  set (log' := after_end_report log attempt emitted).
  eapply InputEmit with (pending := replace_input_life w log pid p f state ids pending)
    (resumed := replace_input_life w log' pid p f state ids returned).
  - apply Relation_Operators.rt1n_refl.
  - apply InputDiagnosticStep. unfold replace_input_life.
    rewrite <- (replace_current_life w pid p (Running pending) (Running returned)).
    unfold pid, log', pending. eapply ScheduledEndReport; cbn; try exact Map; try apply PTree.gss; try reflexivity.
    unfold pending in Called. destruct kind; inversion Called; subst; econstructor; cbn; eassumption.
  - apply InputSilent. apply input_c_steps_replace; [exact Map |].
    rewrite Return, Dry. unfold end_report_cont.
    eapply next; [apply ClightLocal.step_returnstate |].
    eapply next; [apply ClightLocal.step_skip_seq | constructor].
Qed.

Definition end_report_target why (label missing : val) : option (EndReport * val) := match why with
  | FailedRead => Some (ReadErrorReport, label)
  | MissingHeader => Some (MissingConfigReport, missing)
  | _ => None
  end.

(* Combine the ordinary guard steps and each modeled diagnostic reply in
   the same input path used for getline and the short-circuited FILE checks. *)
Theorem reader_end_checks_and_diagnoses ge code ren ve k te w p log f state ids jm configured count sb lb mb pb slot old R :
  let pid := stderr_owner log in
  let stderr := stderr_pointer log in
  let why := finish_read state configured count in
  let handler := Clight.State code (end_handler ren) (Clight.Kseq Sbreak k) ve te (m_dry jm) in
  let start := replace_input_life w log pid p f state ids handler in
  let stopped j l := replace_input_life w l pid p f state ids
    (Clight.State code Sbreak k ve (end_temps why stderr (Vptr pb Ptrofs.zero) te) (m_dry j)) in
  mapping w = None ->
  PTree.get _t'3 te = Some (Val.of_bool (bad_read state)) ->
  PTree.get _has_config te = Some (Val.of_bool configured) ->
  PTree.get _count te = Some (size_word count) -> 0 <= count <= 6 ->
  isptr stderr -> global_ref ge ren ve _stderr sb -> Mem.loadv Mptr (m_dry jm) (Vptr sb Ptrofs.zero) = Some stderr ->
  external_at ge ren ve _perror (end_report_external ReadErrorReport) ->
  external_at ge ren ve _fprintf (end_report_external MissingConfigReport) ->
  global_ref ge ren ve ___stringlit_18 lb -> global_ref ge ren ve ___stringlit_17 mb -> global_ref ge ren ve ___stringlit_16 pb ->
  match end_report_target why (Vptr lb Ptrofs.zero) (Vptr mb Ptrofs.zero) with
  | None => input_path ge pid start [] (stopped jm log)
  | Some (kind, msg) => forall attempt emitted returned,
      stderr_call_frame p slot log kind msg old R (m_phi jm) ->
      libc_end_report p stderr (stderr_error_text log) kind
        (end_report_request kind stderr msg (end_report_cont code ve kind stderr k te) (m_dry jm))
        attempt emitted returned ->
      exists ret error jm',
        let log' := after_end_report log attempt emitted in
        input_path ge pid start [InputDiagnostic (DiagnosticEnd pid attempt emitted)] (stopped jm' log') /\
        [attempt] = end_attempt why old /\
        report_effect (end_report_bytes (stderr_error_text log) kind old) ret error emitted /\
        stderr_call_frame p slot log' kind msg (match error with None => old | Some e => Int.repr e end) R (m_phi jm')
  end.
Proof.
  cbn zeta. intros Map Bad Config Count Bounds Live Stderr Load Perror Printf Label Missing Partial.
  pose proof (reader_end_reaches_boundary ge code ren ve k te (m_dry jm) state configured count
    (stderr_pointer log) sb lb mb pb Bad Config Count Bounds Live Stderr Load Perror Printf Label Missing Partial) as Prefix.
  apply (input_c_steps_replace ge (stderr_owner log) w p log f state ids _ _ Map) in Prefix.
  destruct (finish_read state configured count); cbn [end_report_target reader_end_boundary end_temps] in *;
    try (apply InputSilent; exact Prefix).
  all: intros attempt emitted returned Owned Called;
    destruct (end_report_scheduled_to_break ge code ve k te w p log f state ids slot _ _ jm old R
      attempt emitted returned Map Owned Called) as (ret & error & jm' & Suffix & Attempt & Effect & Post);
    exists ret, error, jm'; cbn zeta;
    split; [eapply (input_path_append ge (stderr_owner log) _ _ _ []); [apply InputSilent; exact Prefix | exact Suffix]
           |split; [now rewrite Attempt | auto]].
Qed.
