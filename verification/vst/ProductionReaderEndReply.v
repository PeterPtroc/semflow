From Coq Require Import Lia List Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigEndDiagnostics ConfigHeapCalls ConfigOwned ConfigReadEndStep
  ConfigReadEOF ConfigReadReportIO DiagnosticHeap ProcessCore ProcessDiagnostics ProcessInput ProcessInputClose ProductionExecution
  ProductionReaderDelay ProductionReaderEntry ProductionSingleRoot StdioToken.
From SemFlow Require ConfigHeap ConfigLibc ConfigNumber ConfigReadReport ConfigWords ProductionDiagnostics
  ProductionInput ProductionLibc ProductionReadRequests ProcessSleep ProgramLink WritevMemory
  ProductionUnmap ProductionKill ProductionSignalSetup ProductionOutputFile ProductionFileOpen.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Local Lemma end_report_not_reader_memory p kind stderr msg k m operation returned :
  input_memory_call p operation (end_report_request kind stderr msg k m) returned -> False.
Proof. destruct operation; cbn [input_memory_call]; destruct kind; inversion 1. Qed.

Local Lemma end_report_not_fclose p kind stderr msg k m f status returned :
  libc_fclose p f (end_report_request kind stderr msg k m) status returned -> False.
Proof. destruct kind; inversion 1. Qed.

(* The end request carries its actual stderr, message, continuation and
   memory. The readable string disambiguates a parser fprintf from any
   application-level diagnostic that would have the same ABI signature. *)
Local Lemma missing_config_reply_is_reader points program call ep opened log ids msg k m s reply s' :
  single_root call ep (end_report_request MissingConfigReport (stderr_pointer log) msg k m) s ->
  reader_open_frame s opened log ids ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes missing_text) ->
  external_call (ProductionDiagnostics.linux_integration points) program (root_pid call) reply s s' ->
  ProductionInput.reader_external program (root_pid call) reply s s'.
Proof.
  intros Root (Handle & Open & Log & Alloc) Message External.
  set (req := end_report_request MissingConfigReport (stderr_pointer log) msg k m) in *.
  set (p := process None ep (Running req)).
  assert (At : current_process s (root_pid call) = Some p).
  { unfold current_process, p. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Source : forall pr pending, current_process s (root_pid call) = Some pr ->
    life pr = Running pending -> pr = p /\ pending = req).
  { intros pr pending H L. rewrite At in H. injection H as <-. split; [reflexivity|change (Running req = Running pending) in L; now injection L]. }
  assert (NoMap : mapping (host_of s) = None) by exact (root_no_mapping _ _ _ _ Root).
  assert (View : visible_mapping s (Some (root_pid call)) = None).
  { unfold visible_mapping. rewrite NoMap. now destruct (uses_shared_view _ _). }
  revert External.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
       ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
       ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
       ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
       ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
       ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
       ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  all: try solve [exact Reader | contradiction].
  all: try solve [inversion Unmap; subst; congruence].
  all: try solve [inversion Input; subst;
    match goal with
    | Found : current_process ?state ?who = Some ?q, Life : life ?q = Running ?pending |- _ =>
        let S := fresh "Site" in pose proof (proj2 (Source _ _ Found Life)) as S; discriminate S
    end].
  all: (inversion Print || inversion Kill || inversion Signal || inversion Libc || inversion Output);
    subst; try congruence;
    try match goal with
    | Found : current_process ?state ?who = Some ?q, Life : life ?q = Running ?pending |- _ =>
        first [constr_eq Found At; fail 1 |
          let S := fresh "Site" in pose proof (proj2 (Source _ _ Found Life)) as S;
          rewrite S in *; clear S]
    end;
    try match goal with
    | Import : import_shared (visible_mapping ?ss (Some ?pid)) _ = Some _ |- _ =>
        rewrite View in Import; cbn [import_shared] in Import; injection Import as <-
    end.
  all: cbn [req end_report_request end_report_external end_report_args] in *;
    try solve [unfold req, end_report_request, end_report_external, end_report_args,
      ConfigReadReport.report_external in *; congruence].
  - match goal with H : ProductionDiagnostics.diagnostic_reply _ _ _ _ _ _ _ |- _ =>
      inversion H; subst; clear H
    end.
    match goal with Form : ProductionDiagnostics.diagnostic_format _ _ [] _ _ |- _ =>
      inversion Form; subst; clear Form
    end.
    exfalso. match goal with
    | Lit : ConfigLibc.dry_cstring m msg (ProductionDiagnostics.literal_bytes ?text) |- _ =>
      pose proof (ConfigLibc.dry_cstring_unique _ _ _ _ Message Lit) as Same;
      destruct text; vm_compute in Same; discriminate
    end.
  - match goal with H : ProductionKill.kill_reply _ _ _ _ _ _ _ _ |- _ => inversion H end.
  - match goal with H : ProductionSignalSetup.signal_setup_reply _ _ _ _ _ _ |- _ => inversion H end.
  - match goal with H : ProductionLibc.libc_reply _ _ _ _ _ _ |- _ =>
      inversion H; subst; clear H
    end.
    + match goal with Free : ConfigHeap.free_call _ _ _ _ |- _ => inversion Free end.
    + match goal with Report : libc_end_report _ _ _ (FileErrorReport _) _ _ _ _ |- _ => inversion Report end.
    + match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end.
  - match goal with H : ProductionOutputFile.output_reply _ _ _ _ _ _ _ _ |- _ => inversion H end.
Qed.

Local Lemma reader_end_selection ge w log pid p f stream ids want msg k m event next code :
  PTree.get pid (processes w) = Some p -> stderr_owner log = pid ->
  life p = Running (end_report_request want (stderr_pointer log) msg k m) ->
  reader_session_step ge (ReadingInput (input_host (diagnostic_host w log) pid f stream ids)) event next ->
  ProductionInput.reader_reply event = Some (pid, code) ->
  exists kind attempt emitted returned,
    code = ExternalOK /\
    libc_end_report p (stderr_pointer log) (stderr_error_text log) kind
      (end_report_request want (stderr_pointer log) msg k m) attempt emitted returned /\
    next = ReadingInput (replace_input_life w (after_end_report log attempt emitted) pid p f stream ids returned).
Proof.
  intros At Own Live Session Class. inversion Session; subst; clear Session.
  - match goal with S : input_step _ _ _ _ |- _ => inversion S; subst; clear S end.
    + match goal with H : diagnostic_step _ _ _ _ |- _ => inversion H; subst; clear H end.
      * discriminate Class.
      * unfold pending in *. cbn [ProductionInput.reader_reply] in Class.
        match goal with Other : life ?q = Running (Clight.Callstate _ _ _ _) |- _ =>
          assert (q = p) as -> by congruence;
          match type of Other with life p = Running ?s =>
            assert (s = end_report_request want (stderr_pointer log) msg k m) as Eq by congruence;
            destruct want; discriminate Eq
          end
        end.
      * unfold pending in *. cbn [ProductionInput.reader_reply] in Class. assert (code = ExternalOK) as -> by congruence.
        match goal with
        | Call : libc_end_report ?pr _ _ ?kind ?before ?attempt ?emitted ?returned |- _ =>
          assert (pr = p) as -> by congruence;
          assert (before = end_report_request want (stderr_pointer log) msg k m) as Eq by congruence;
          pose proof Call as Called; rewrite Eq in Called;
          exists kind, attempt, emitted, returned; exact (conj eq_refl (conj Called eq_refl))
        end.
    + match goal with Other : life ?q = Running (ConfigGetlineCall.getline_request _ _ _ _ _) |- _ =>
        assert (q = p) as -> by congruence;
        match type of Other with life p = Running ?s =>
          assert (s = end_report_request want (stderr_pointer log) msg k m) as Eq by congruence;
          destruct want; discriminate Eq
        end
      end.
    + match goal with Other : life ?q = Running (Clight.Callstate (indicator_external ?indicator) _ _ _) |- _ =>
        assert (q = p) as -> by congruence;
        match type of Other with life p = Running ?s =>
          assert (s = end_report_request want (stderr_pointer log) msg k m) as Eq by congruence;
          destruct want, indicator; discriminate Eq
        end
      end.
    + match goal with Call : input_memory_call ?q ?kind ?before ?returned |- _ =>
        assert (q = p) as -> by congruence;
        assert (before = end_report_request want (stderr_pointer log) msg k m) as -> by congruence;
        exfalso; eapply end_report_not_reader_memory; exact Call
      end.
  - match goal with Call : libc_fclose ?q _ ?before _ _ |- _ =>
      assert (q = p) as -> by congruence;
      assert (before = end_report_request want (stderr_pointer log) msg k m) as -> by congruence;
      exfalso; eapply end_report_not_fclose; exact Call
    end.
Qed.

(* Both admitted-by-the-model perror projections use the same memory
   contract. Keep whichever end tag was selected, even when the pending
   source call could be served by the generic file-error rule. *)
Local Lemma actual_reader_end_reply points program call ep opened log ids want msg k m s reply s' :
  want = ReadErrorReport \/ want = MissingConfigReport ->
  single_root call ep (end_report_request want (stderr_pointer log) msg k m) s ->
  reader_open_frame s opened log ids -> stream_owner opened = root_pid call -> stderr_owner log = root_pid call ->
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes (end_report_text want)) ->
  external_call (ProductionDiagnostics.linux_integration points) program (root_pid call) reply s s' ->
  exists kind attempt emitted returned,
    let req := end_report_request want (stderr_pointer log) msg k m in
    let p := process None ep (Running req) in
    reply = ExternalOK /\
    libc_end_report p (stderr_pointer log) (stderr_error_text log) kind req attempt emitted returned /\
    s' = ProductionLibc.update_libc s (root_pid call) p returned None
       (libc_state (Some opened) (Some (after_end_report log attempt emitted)) ids).
Proof.
  intros Allowed Root (Handle & Open & Log & Alloc) Owner DiagOwner Message External.
  set (req := end_report_request want (stderr_pointer log) msg k m) in *.
  set (p := process None ep (Running req)).
  assert (At : current_process s (root_pid call) = Some p).
  { unfold current_process, p. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Map : mapping (host_of s) = None) by exact (root_no_mapping _ _ _ _ Root).
  assert (Classify : (reply = ExternalOK /\ ProductionLibc.scheduled_libc (root_pid call) s s') \/
    ProductionInput.reader_external program (root_pid call) reply s s').
  { destruct Allowed as [-> | ->].
    - eapply ProductionReadRequests.linux_external_at_perror; [|exact Map|exact External].
      intros pr pending Found Life. assert (pr = p) as -> by congruence.
      assert (pending = req) as -> by (change (Running req = Running pending) in Life; now injection Life). reflexivity.
    - right. eapply (missing_config_reply_is_reader points program call ep opened log ids msg k m);
        [exact Root| exact (conj Handle (conj Open (conj Log Alloc))) | exact Message | exact External]. }
  destruct Classify as [[-> Libc] | Reader].
  - inversion Libc as [ss pid pr before imported after view updated Found Life Imported Call Exported]; subst.
    pose proof At as q. rewrite Found in q. injection q as ->.
    assert (before = req) as -> by (unfold p in Life; now inversion Life).
    assert (View : visible_mapping s (Some (root_pid call)) = None).
    { unfold visible_mapping. rewrite Map. now destruct (uses_shared_view _ _). }
    rewrite View in Imported, Exported. cbn [import_shared export_shared] in Imported, Exported.
    injection Imported as <-. injection Exported as <-.
    assert (Exact : with_mem req m = req) by (destruct want; reflexivity).
    rewrite Exact in Call. inversion Call; subst; [congruence| |destruct want; match goal with Fmt : ProductionFormat.format_reply _ _ |- _ => inversion Fmt end].
    assert (log0 = log) as -> by congruence.
    exists (FileErrorReport label), attempt, emitted, after. cbn zeta.
    split; [reflexivity|]. split; [eassumption | now rewrite Open].
  - destruct (actual_reader_external_recovers_session _ _ _ _ _ Reader)
      as (session & event & next & Active & Step & Tag & _ & Handoff).
    unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active.
    rewrite Open, Log, Alloc, Owner in Active. injection Active as <-.
    destruct (reader_end_selection _ _ _ _ p _ _ _ want msg k m event next reply
      At DiagOwner eq_refl Step Tag) as (kind & attempt & emitted & returned & -> & Called & ->).
    exists kind, attempt, emitted, returned. refine (conj eq_refl (conj Called _)).
    rewrite Handoff. unfold ProductionInput.project_reader, ProductionLibc.update_libc, merge_runtime.
    rewrite (root_not_detached _ _ _ _ Root). cbn. rewrite Open, Alloc.
    pose proof (ProductionReadRequests.unchanged_heap_acquires_nothing ids) as NoNew.
    unfold ProductionInput.newly_allocated in NoNew. rewrite NoNew, app_nil_r.
    destruct opened. destruct (host_of s); cbn in Map |- *. now subst.
Qed.

Local Lemma end_reply_binds_arguments p log want kind msg k m attempt emitted returned :
  libc_end_report p (stderr_pointer log) (stderr_error_text log) kind
    (end_report_request want (stderr_pointer log) msg k m) attempt emitted returned ->
  end_report_request kind (stderr_pointer log) msg k m = end_report_request want (stderr_pointer log) msg k m /\
  ConfigLibc.dry_cstring m msg (ConfigWords.bytes (end_report_text kind)).
Proof.
  destruct want, kind; inversion 1; subst; split; trivial.
Qed.

Local Lemma owned_end_request_enabled p log kind msg k jm slot err ids R :
  isptr (stderr_pointer log) -> diagnostic_heap_frame Ers p slot log kind msg err ids R (m_phi jm) ->
  exists attempt emitted returned,
    libc_end_report p (stderr_pointer log) (stderr_error_text log) kind
      (end_report_request kind (stderr_pointer log) msg k (m_dry jm)) attempt emitted returned.
Proof.
  intros Stream Owned.
  assert (Errno : (ConfigNumber.errno_at (errno_cell p) err *
    (cstring Ers (ConfigWords.bytes (end_report_text kind)) msg *
      (stdio_at slot (stderr_pointer log) log * (heap_ids ids * R))))%logic (m_phi jm))
    by exact Owned.
  destruct (ProductionReaderEntry.errno_owned_access _ _ _ _ Errno) as (Read & b & ofs & At & Access).
  assert (Message : ConfigLibc.dry_cstring (m_dry jm) msg (ConfigWords.bytes (end_report_text kind))).
  { eapply ConfigLibc.owned_cstring_load with (R := VST.msl.seplog.TT); [exact readable_Ers|].
    eapply WritevMemory.use_derives; [|exact Errno]. cancel. }
  set (bytes := end_report_bytes (stderr_error_text log) kind err).
  destruct (Z_le_dec (Zlength bytes) Int.max_signed) as [Fits | TooLarge].
  - exists (end_report_attempt kind err), bytes, (Clight.Returnstate (end_report_result kind (Int.repr (Zlength bytes))) k (m_dry jm)).
    eapply (RunEndReport _ _ _ kind msg k _ _ err _ None bytes); [exact Stream | exact Message | exact Read | | reflexivity].
    now apply ReportWritten.
  - destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr 1)) Access) as (m' & Stored).
    assert (StoreErr : set_errno p (m_dry jm) 1 = Some m') by (unfold set_errno; now rewrite At).
    exists (end_report_attempt kind err), (firstn 0 bytes), (Clight.Returnstate (end_report_result kind Int.mone) k m').
    eapply (RunEndReport _ _ _ kind msg k _ _ err Int.mone (Some 1) (firstn 0 bytes));
      [exact Stream | exact Message | exact Read | | exact StoreErr].
    exact (ReportWriteFailed bytes 0 Int.mone 1 ltac:(lia)
      ltac:(vm_compute; reflexivity) ltac:(vm_compute; split; congruence)).
Qed.

Local Lemma end_report_kernel_unsupported ge kind stderr msg k m :
  kernel_unsupported ge (end_report_request kind stderr msg k m).
Proof.
  destruct kind; split; [| | | | |];
    try (intros pid p w action next w' Step; inversion Step; subst; contradiction);
    (intros now req Sleep; inversion Sleep).
Qed.

(* An enabled call gives progress only. Its evidence is never used in
   place of the selected reply in the actual run. *)
Theorem fair_reader_end_report_reply points program call run ep opened log ids jm
    want msg k slot old R n :
  let req := end_report_request want (stderr_pointer log) msg k (m_dry jm) in
  let p := process None ep (Running req) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  want = ReadErrorReport \/ want = MissingConfigReport ->
  stream_owner opened = root_pid call -> stderr_owner log = root_pid call -> isptr (stderr_pointer log) ->
  heap_matches ids jm -> diagnostic_heap_frame Ers p slot log want msg old ids R (m_phi jm) ->
  reader_number_current call run ep opened log ids n req ->
  exists j attempt emitted value err after,
    let log' := after_end_report log attempt emitted in
    reader_number_current call run ep opened log' ids j (Clight.Returnstate value k (m_dry after)) /\
    reader_number_segment run n [InputDiagnostic (DiagnosticEnd (root_pid call) attempt emitted)] j /\
    heap_matches ids after /\ diagnostic_heap_frame Ers p slot log' want msg err ids R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Allowed Owner DiagOwner Stream Heap Owned (Root & Open).
  set (req := end_report_request want (stderr_pointer log) msg k (m_dry jm)) in *.
  set (p := process None ep (Running req)) in *.
  set (P := fun s => reader_open_frame s opened log ids).
  assert (Waits : forall s s', P s -> single_root_resources s s' -> P s').
  { intros s s' W (_ & _ & Libc & _ & Handle & _). unfold P, reader_open_frame in *. now rewrite Libc, Handle. }
  destruct (owned_end_request_enabled p log want msg k jm slot old ids R Stream Owned) as (attempt & emitted & possible & CanReport).
  assert (Ready : forall s, single_root call ep req s -> P s ->
    pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s Here (Handle & Opened & Log & Alloc).
    set (w := host_of s). set (pid := root_pid call). set (f := stream_pointer opened). set (stream := stream_state opened).
    set (source := ReadingInput (input_host (diagnostic_host w log) pid f stream ids)).
    set (target := ReadingInput (replace_input_life w (after_end_report log attempt emitted) pid p f stream ids possible)).
    assert (Active : ProductionInput.reader_of s = Some source).
    { unfold ProductionInput.reader_of, ProductionInput.input_host_of, source. now rewrite Opened, Log, Alloc, Owner. }
    assert (Diag : diagnostic_step (Clight.globalenv program) (diagnostic_host w log)
      (DiagnosticEnd (stderr_owner log) attempt emitted)
      (diagnostic_host (update_life w (stderr_owner log) p (Running possible)) (after_end_report log attempt emitted))).
    { eapply ScheduledEndReport; [exact (root_no_mapping _ _ _ _ Here)| |reflexivity|exact CanReport].
      unfold w. rewrite (root_processes _ _ _ _ Here), DiagOwner. apply PTree.gss. }
    exists (ExternalEvent pid ExternalOK), (ProductionInput.project_reader s target). split; [reflexivity|].
    eapply ProductionReaderEntry.linux_reader_reply_projects with (session := source)
      (event := ReaderInput (InputDiagnostic (DiagnosticEnd pid attempt emitted))); [exact Active| |reflexivity| |].
    - unfold source, target. apply SessionRead, InputDiagnosticStep. now rewrite DiagOwner in Diag.
    - unfold uses_shared_view. now rewrite (root_not_detached _ _ _ _ Here).
    - rewrite (root_no_timer _ _ _ _ Here). apply PTree.gempty. }
  assert (Callable : exists ef args ret cc operands,
    req = Clight.Callstate (Ctypes.External ef args ret cc) operands k (m_dry jm)).
  { unfold req. destruct want; repeat eexists. }
  destruct Callable as (ef & args & ret & cc & operands & ABI).
  pose proof (end_report_kernel_unsupported (Clight.globalenv program) want (stderr_pointer log) msg k (m_dry jm)) as Unsupported.
  fold req in Unsupported. rewrite ABI in Unsupported, Root, Ready.
  destruct (fair_single_root_external_reply program _ call run ep ef args ret cc operands k (m_dry jm) n P
    Linked Exec Fairly Unsupported Waits Ready Root Open)
    as (reply_at & code & Later & Here & StillOpen & Same & Selected & Actual).
  rewrite <- ABI in Here.
  pose proof (end_reply_binds_arguments _ _ _ _ _ _ _ _ _ _ CanReport) as (_ & Message).
  destruct (actual_reader_end_reply points program call ep opened log ids want msg k (m_dry jm)
    (at_state run reply_at) code (at_state run (S reply_at)) Allowed Here StillOpen Owner DiagOwner Message Actual)
    as (kind & tried & output & returned & -> & Called & Successor).
  destruct (end_reply_binds_arguments _ _ _ _ _ _ _ _ _ _ Called) as (SameRequest & ActualMessage).
  pose proof (ConfigLibc.dry_cstring_unique _ _ _ _ Message ActualMessage) as Text.
  assert (ExactOwned : diagnostic_heap_frame Ers p slot log kind msg old ids R (m_phi jm)).
  { unfold diagnostic_heap_frame, end_report_frame_at in *. now rewrite <- Text. }
  assert (SelectedCall : libc_end_report p (stderr_pointer log) (stderr_error_text log) kind
    (end_report_request kind (stderr_pointer log) msg k (m_dry jm)) tried output returned).
  { rewrite SameRequest. exact Called. }
  destruct (end_report_realizes_heap Ers p slot log kind msg old ids R jm k tried output returned Heap ExactOwned SelectedCall)
    as (r & error & after & _ & -> & _ & FinalHeap & Post).
  set (log' := after_end_report log tried output) in *.
  set (result := end_report_result kind r) in *.
  set (err := match error with None => old | Some e => Int.repr e end) in *.
  exists (S reply_at), tried, output, result, err, after.
  destruct Same as (In & Out & _ & _ & Handle & _).
  assert (Picture : reader_number_current call run ep opened log' ids (S reply_at)
    (Clight.Returnstate result k (m_dry after))).
  { unfold reader_number_current. rewrite Successor. split.
    - unfold ProductionLibc.update_libc, merge_runtime. rewrite (root_not_detached _ _ _ _ Here).
      constructor; cbn.
      + exact (root_invocation _ _ _ _ Here).
      + unfold host_mapping, update_life, replace_processes, p. cbn.
        now rewrite (root_processes _ _ _ _ Here), PTree.set2.
      + reflexivity.
      + exact (root_no_timer _ _ _ _ Here).
      + exact (root_no_output _ _ _ _ Here).
      + reflexivity.
      + exact (root_input_ledger _ _ _ _ Here).
    - unfold reader_open_frame. cbn [ProductionLibc.update_libc libc input_stream output_handle diagnostics allocations].
      exact (conj (proj1 StillOpen) (conj eq_refl (conj eq_refl eq_refl))). }
  refine (conj Picture (conj _ (conj FinalHeap _))).
  - split; [lia|]. rewrite Successor. cbn [ProductionLibc.update_libc disk_input disk_output].
    split; [exact In|]. split; [exact Out|].
    eapply ReaderEventsCons with (at_reply := reply_at); [lia|reflexivity|exact Selected|apply ReaderEventsEmpty].
  - unfold diagnostic_heap_frame, end_report_frame_at in *. now rewrite Text.
Qed.
