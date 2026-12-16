From Coq Require Import Lia List Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigCompareMemory ConfigOwned ConfigReadEndStep ConfigReadStart
  ConfigReadInvariant ConfigReadOpenStep ConfigReadTokenControl ConfigRecordDispatchStep ConfigRecordSizeStep
  MainReadParser ProcessCore ProcessInput ProductionExecution ProductionReaderCompare ProductionReaderDelay ProductionReaderEntry.
From SemFlow Require ClightLocal ClightStackInit ConfigReadCleanup ConfigReadOpen ConfigReadPrefix ConfigReadFlow ConfigTask ConfigWords
  ProgramLink ProductionDiagnostics WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

(* The concrete run selects the comparison result. Its zero test determines
   the next branch, regardless of which nonzero result the model supplies. *)
Theorem fair_reader_width_compare points program call run ep opened log ids jm
    fn label b len res yes no word k te sh bytes literal R n :
  let ge := Clight.globalenv program in
  let cmp := InputMemory (root_pid call) CompareReaderStrings in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  Genv.find_symbol ge _strcmp = Some fn -> Genv.find_funct_ptr ge fn = Some strcmp_external ->
  Genv.find_symbol ge label = Some b -> isptr word -> PTree.get _keyword te = Some word -> readable_share sh ->
  compare_resources sh Ers word (Vptr b Ptrofs.zero) bytes literal R (m_phi jm) ->
  reader_number_current call run ep opened log ids n
    (Clight.State width_function (width_compare_stmt res label len yes no) k Clight.empty_env te (m_dry jm)) ->
  exists j r,
    reader_number_current call run ep opened log ids j
      (Clight.State width_function (width_branch_for bytes literal yes no) k Clight.empty_env (width_compare_reply res r te) (m_dry jm)) /\
    reader_number_segment run n [cmp] j.
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Symbol Found Literal Ptr Word Read Owned Root.
  set (ge := Clight.globalenv program) in *. set (ret := width_compare_cont res yes no te k) in *.
  set (go := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  pose proof (width_compare_reaches_call ge fn label b len res yes no word k te (m_dry jm) Symbol Found Literal Ptr Word) as Steps.
  destruct (go _ _ n Linked Exec Fairly Steps Root) as (pending & (At & Open) & Prefix).
  destruct (fair_reader_strcmp_reply points program call run ep opened log ids jm word (Vptr b Ptrofs.zero) ret
    sh Ers bytes literal R pending Linked Exec Fairly Owner Read readable_Ers Owned At Open)
    as (replied & r & Later & Replied & Framed & In & Out & Events & Compared).
  pose proof (width_compare_takes_branch ge res r te k (m_dry jm) yes no) as Branch.
  rewrite (ConfigRecordSizeStep.width_compare_decision r bytes literal Compared) in Branch.
  replace (if (if ConfigWords.word_eq_dec bytes literal then true else false) then yes else no)
    with (width_branch_for bytes literal yes no) in Branch
    by (unfold width_branch_for; destruct (ConfigWords.word_eq_dec bytes literal); reflexivity).
  destruct (go _ _ replied Linked Exec Fairly Branch (conj Replied Framed)) as (j & End & Suffix).
  exists j, r. refine (conj End _).
  refine (ProductionReaderDelay.reader_number_append run n pending j [] _ Prefix _).
  refine (ProductionReaderDelay.reader_number_append run pending replied j
    [InputMemory (root_pid call) CompareReaderStrings] [] _ Suffix).
  exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Events))).
Qed.

Definition width_literal_symbols (ge : Clight.genv) gv :=
  return_address_matches ge gv ___stringlit_11 /\ return_address_matches ge gv ___stringlit_12 /\
  return_address_matches ge gv ___stringlit_13.

Theorem fair_reader_record_size points program call run ep opened log ids jm k word bytes configured sh gv R n :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  width_literal_symbols ge gv -> isptr word -> readable_share sh ->
  (cstring sh bytes word * (fold_right_sepcon (ConfigWords.keywords gv) * R))%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n
    (Clight.Callstate (Ctypes.Internal width_function) [word; Val.of_bool configured] k (m_dry jm)) ->
  exists j,
    reader_number_current call run ep opened log ids j
      (Clight.Returnstate (size_word (ConfigWords.arity configured bytes)) (Clight.call_cont k) (m_dry jm)) /\
    reader_number_segment run n (arity_comparisons (root_pid call) configured bytes) j.
Proof.
  cbn zeta. intros Linked Exec Fairly Owner ((bc & CfgSym & Cfg) & (bd & DelaySym & Delay) & (bt & TaskSym & Task)) Ptr Read Owned Root.
  set (ge := Clight.globalenv program) in *. set (m := m_dry jm) in *.
  set (cmp := InputMemory (root_pid call) CompareReaderStrings).
  pose proof linked_record_size_sites as Sites. rewrite Linked in Sites. destruct Sites as (_ & Compare & _).
  destruct (defmap_callable _ _ _ Compare) as (fn & Symbol & Found). fold ge in Symbol, Found.
  set (go := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  destruct (go _ _ n Linked Exec Fairly (record_size_branches ge word configured k m) Root) as (entered & At & Prefix).
  assert (OwnedConfig : compare_resources sh Ers word (Vptr bc Ptrofs.zero) bytes ConfigWords.config_word VST.msl.seplog.TT (m_phi jm)).
  { eapply (ConfigRecordSizeStep.keyword_comparison_owned jm sh word bytes gv); [|exact Owned].
    rewrite <- Cfg. unfold ConfigWords.keywords. now left. }
  assert (OwnedDelay : compare_resources sh Ers word (Vptr bd Ptrofs.zero) bytes ConfigWords.delay_word VST.msl.seplog.TT (m_phi jm)).
  { eapply (ConfigRecordSizeStep.keyword_comparison_owned jm sh word bytes gv); [|exact Owned].
    rewrite <- Delay. unfold ConfigWords.keywords. right. now left. }
  assert (OwnedTask : compare_resources sh Ers word (Vptr bt Ptrofs.zero) bytes ConfigWords.task_word VST.msl.seplog.TT (m_phi jm)).
  { eapply (ConfigRecordSizeStep.keyword_comparison_owned jm sh word bytes gv); [|exact Owned].
    rewrite <- Task. unfold ConfigWords.keywords. right. right. now left. }
  assert (Sequence : forall head tail kont te,
    ClightStackInit.ordinary_steps ge (Clight.State width_function (Ssequence head tail) kont Clight.empty_env te m)
      (Clight.State width_function head (Clight.Kseq tail kont) Clight.empty_env te m)).
  { intros. eapply next; [apply ClightLocal.step_seq | apply done]. }
  assert (Advance : forall tail kont te,
    ClightStackInit.ordinary_steps ge (Clight.State width_function Sskip (Clight.Kseq tail kont) Clight.empty_env te m)
      (Clight.State width_function tail kont Clight.empty_env te m)).
  { intros. eapply next; [apply ClightLocal.step_skip_seq | apply done]. }
  destruct configured.
  - cbn [width_running width_configured_body] in At.
    set (last := width_compare_stmt _t'4 (config_global ___stringlit_13) 5 (set_width _t'5 5) (set_width _t'5 0)) in *.
    set (tail := Ssequence last (return_width_temp _t'5)) in *.
    destruct (go _ _ entered Linked Exec Fairly (Sequence _ _ _ _) At) as (testing & Test & ToTest).
    destruct (fair_reader_width_compare points program call run ep opened log ids jm fn (config_global ___stringlit_12) bd 6 _t'3
      (return_width_const 4) Sskip word (Clight.Kseq tail k) (width_temps word true) sh bytes ConfigWords.delay_word _ testing
      Linked Exec Fairly Owner Symbol Found DelaySym Ptr (ConfigRecordSizeStep.keyword_argument_set word true) Read OwnedDelay Test)
      as (compared & r & After & ComparePath).
    pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Prefix ToTest) as BeforeCompare.
    pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ BeforeCompare ComparePath) as Compared.
    unfold ConfigWords.arity, arity_comparisons, width_branch_for in *.
    destruct (ConfigWords.word_eq_dec bytes ConfigWords.delay_word) as [Match | Different].
    + assert (Return : ClightStackInit.ordinary_steps ge
        (Clight.State width_function (return_width_const 4) (Clight.Kseq tail k) Clight.empty_env (width_compare_reply _t'3 r (width_temps word true)) m)
        (Clight.Returnstate (size_word 4) (Clight.call_cont k) m)).
      { unfold return_width_const. apply (ConfigRecordSizeStep.return_width ge _ (Clight.Kseq tail k)); [lia | reflexivity | constructor]. }
      destruct (go _ _ compared Linked Exec Fairly Return After) as (j & End & Suffix).
      exists j. exact (conj End (ProductionReaderDelay.reader_number_append _ _ _ _ [cmp] [] Compared Suffix)).
    + assert (ToLast : ClightStackInit.ordinary_steps ge
        (Clight.State width_function Sskip (Clight.Kseq tail k) Clight.empty_env (width_compare_reply _t'3 r (width_temps word true)) m)
        (Clight.State width_function last (Clight.Kseq (return_width_temp _t'5) k) Clight.empty_env (width_compare_reply _t'3 r (width_temps word true)) m)).
      { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [apply Advance | apply Sequence]. }
      destruct (go _ _ compared Linked Exec Fairly ToLast After) as (testing_last & AtLast & ToLastPath).
      assert (Keyword : PTree.get _keyword (width_compare_reply _t'3 r (width_temps word true)) = Some word).
      { unfold width_compare_reply. rewrite PTree.gso by discriminate. apply ConfigRecordSizeStep.keyword_argument_set. }
      destruct (fair_reader_width_compare points program call run ep opened log ids jm fn (config_global ___stringlit_13) bt 5 _t'4
        (set_width _t'5 5) (set_width _t'5 0) word (Clight.Kseq (return_width_temp _t'5) k) (width_compare_reply _t'3 r (width_temps word true))
        sh bytes ConfigWords.task_word _ testing_last Linked Exec Fairly Owner Symbol Found TaskSym Ptr Keyword Read OwnedTask AtLast)
        as (compared_last & r' & Chosen & LastPath).
      unfold width_branch_for in Chosen.
      assert (Return : ClightStackInit.ordinary_steps ge
        (Clight.State width_function (if ConfigWords.word_eq_dec bytes ConfigWords.task_word then set_width _t'5 5 else set_width _t'5 0)
          (Clight.Kseq (return_width_temp _t'5) k) Clight.empty_env (width_compare_reply _t'4 r' (width_compare_reply _t'3 r (width_temps word true))) m)
        (Clight.Returnstate (size_word (if ConfigWords.word_eq_dec bytes ConfigWords.task_word then 5 else 0)) (Clight.call_cont k) m)).
      { destruct (ConfigWords.word_eq_dec bytes ConfigWords.task_word); apply ConfigRecordSizeStep.set_and_return_width; lia. }
      destruct (go _ _ compared_last Linked Exec Fairly Return Chosen) as (j & End & Suffix).
      exists j. split; [exact End |].
      eapply (ProductionReaderDelay.reader_number_append _ _ _ _ [cmp] [cmp]); [exact Compared |].
      eapply (ProductionReaderDelay.reader_number_append _ _ _ _ [] [cmp]); [exact ToLastPath |].
      exact (ProductionReaderDelay.reader_number_append _ _ _ _ [cmp] [] LastPath Suffix).
  - cbn [width_running width_setup_body] in At.
    destruct (go _ _ entered Linked Exec Fairly (Sequence _ _ _ _) At) as (testing & Test & ToTest).
    destruct (fair_reader_width_compare points program call run ep opened log ids jm fn (config_global ___stringlit_11) bc 7 _t'1
      (set_width _t'2 6) (set_width _t'2 0) word (Clight.Kseq (return_width_temp _t'2) (Clight.Kseq width_configured_body k))
      (width_temps word false) sh bytes ConfigWords.config_word _ testing Linked Exec Fairly Owner Symbol Found CfgSym Ptr
      (ConfigRecordSizeStep.keyword_argument_set word false) Read OwnedConfig Test) as (compared & r & After & ComparePath).
    unfold ConfigWords.arity, arity_comparisons, width_branch_for in *.
    assert (Return : ClightStackInit.ordinary_steps ge
      (Clight.State width_function (if ConfigWords.word_eq_dec bytes ConfigWords.config_word then set_width _t'2 6 else set_width _t'2 0)
        (Clight.Kseq (return_width_temp _t'2) (Clight.Kseq width_configured_body k)) Clight.empty_env (width_compare_reply _t'1 r (width_temps word false)) m)
      (Clight.Returnstate (size_word (if ConfigWords.word_eq_dec bytes ConfigWords.config_word then 6 else 0)) (Clight.call_cont k) m)).
    { destruct (ConfigWords.word_eq_dec bytes ConfigWords.config_word);
        apply (ConfigRecordSizeStep.set_and_return_width ge _ _ _ (Clight.Kseq width_configured_body k)); lia. }
    destruct (go _ _ compared Linked Exec Fairly Return After) as (j & End & Suffix).
    exists j. split; [exact End |].
    eapply (ProductionReaderDelay.reader_number_append _ _ _ _ [] [cmp]); [exact Prefix |].
    eapply (ProductionReaderDelay.reader_number_append _ _ _ _ [] [cmp]); [exact ToTest |].
    exact (ProductionReaderDelay.reader_number_append _ _ _ _ [cmp] [] ComparePath Suffix).
Qed.

Definition reader_width_resources gv :=
  (fold_right_sepcon (ConfigWords.keywords gv) *
    (ConfigReadOpen.keyword_error_at gv false * ConfigReadOpen.keyword_error_at gv true))%logic.

Definition word_copy_entry k ve te m :=
  Clight.State linked_reader after_opening (reader_token_cont k) ve te m.

Definition width_error_te te current (error : val) :=
  keyword_error_temps (width_reply_temps te current 0) error.

(* At the first word the run must call the real width routine.  Its
   deterministic arity decides between the copy site and the common report
   continuation.  No string or allocator resources are consumed here. *)
Theorem fair_reader_opens_record points program call run ep opened log ids jm
    k ve te current phase word sh raw gv bad R n :
  let ge := Clight.globalenv program in
  let kw := ConfigTask.word word raw in
  let has := ConfigReadPrefix.configured phase in
  let width := grammar_width phase kw in
  let bytes := ConfigTask.word_bytes kw in
  let msg := Vptr bad Ptrofs.zero in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  width_literal_symbols ge gv -> PTree.get width_site ve = None ->
  PTree.get (keyword_error_label has) ve = None -> Genv.find_symbol ge (keyword_error_label has) = Some bad ->
  gv (ConfigReadOpen.bad_keyword_symbol has) = msg ->
  PTree.get _word te = Some word -> PTree.get _count te = Some (size_word 0) ->
  PTree.get _line_no te = Some (size_word current) -> PTree.get _has_config te = Some (Val.of_bool has) ->
  readable_share sh -> (cstring sh bytes word * (reader_width_resources gv * R))%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (reader_token_head k ve te (m_dry jm)) ->
  exists j,
    reader_number_segment run n (arity_comparisons (root_pid call) has bytes) j /\
    reader_number_current call run ep opened log ids j
      (if Z.eqb width 0 then Clight.State linked_reader ConfigReadFlow.reader_report
        (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve (width_error_te te current msg) (m_dry jm)
       else word_copy_entry k ve (width_reply_temps te current width) (m_dry jm)).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Symbols Local BadLocal BadSymbol BadAddr Word Count Line Has Read Owned Root.
  set (kw := ConfigTask.word word raw) in *. set (has := ConfigReadPrefix.configured phase) in *.
  set (bytes := ConfigTask.word_bytes kw) in *. set (width := grammar_width phase kw) in *.
  set (ge := Clight.globalenv program) in *.
  set (go := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  pose proof linked_record_size_sites as Sites. rewrite Linked in Sites.
  destruct Sites as (Size & _). destruct (defmap_callable _ _ _ Size) as (fn & Symbol & Function). fold ge in Symbol, Function.
  pose proof (cstring_pointer_test _ _ _ _ _ Read Owned) as Live.
  assert (Ptr : isptr word).
  { destruct Live as [(_ & Contra) | (b & ofs & -> & _)]; [discriminate | exact I]. }
  destruct (go _ _ n Linked Exec Fairly (reader_token_guard ge k ve te (m_dry jm) word true Word Live) Root)
    as (guarded & AtWord & Guard).
  destruct (go _ _ guarded Linked Exec Fairly
    (reader_open_reaches_width ge ve te k (m_dry jm) current word has fn Count Line Has Word Ptr Local Symbol Function) AtWord)
    as (pending & AtCall & Open).
  assert (Args : (cstring sh bytes word * (fold_right_sepcon (ConfigWords.keywords gv) *
    ((ConfigReadOpen.keyword_error_at gv false * ConfigReadOpen.keyword_error_at gv true) * R)))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold reader_width_resources. cancel. }
  destruct (fair_reader_record_size points program call run ep opened log ids jm (opening_cont ve te k current)
    word bytes has sh gv _ pending Linked Exec Fairly Owner Symbols Ptr Read Args AtCall)
    as (replied & AtReply & Replies).
  change (Clight.call_cont (opening_cont ve te k current)) with (opening_cont ve te k current) in AtReply.
  assert (Arity : ConfigWords.arity has bytes = width).
  { exact (ConfigReadPrefix.record_size_matches_grammar phase kw). }
  rewrite Arity in AtReply.
  destruct (go _ _ replied Linked Exec Fairly
    (reader_open_checks_width ge ve te k (m_dry jm) current width has bad
      (grammar_width_fits phase kw) Has (fun _ => conj BadLocal BadSymbol)) AtReply) as (opened_at & AtChecked & Checked).
  pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Guard Open) as Before.
  pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Before Replies) as Through.
  pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ (arity_comparisons (root_pid call) has bytes) [] Through Checked) as SoFar.
  rewrite app_nil_r in SoFar.
  unfold opened_record in AtChecked. destruct (Z.eqb width 0) eqn:Zero.
  - apply Z.eqb_eq in Zero.
    assert (Lit : (cstring Ers (ConfigWords.bytes (ConfigReadOpen.bad_keyword_message has)) (Vptr bad Ptrofs.zero) *
      VST.msl.seplog.TT)%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Owned]. unfold reader_width_resources, ConfigReadOpen.keyword_error_at.
      rewrite <- BadAddr. destruct has; cbn [ConfigReadOpen.bad_keyword_message ConfigReadOpen.bad_keyword_symbol]; cancel. }
    rewrite Zero in AtChecked.
    destruct (go _ _ opened_at Linked Exec Fairly
      (reader_token_failure_to_report ge k ve _ (m_dry jm) after_opening (Vptr bad Ptrofs.zero)
         (PTree.gss _ _ _) (cstring_pointer_test _ _ _ _ _ readable_Ers Lit)) AtChecked)
      as (j & AtReport & Report).
    exists j. split; [|exact AtReport].
    pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ SoFar Report) as Total.
    now rewrite app_nil_r in Total.
  - exists opened_at. exact (conj SoFar AtChecked).
Qed.

Theorem fair_reader_continues_pending_record points program call run ep opened log ids jm
    k ve te word bytes sh count R n :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  0 < count < 6 -> PTree.get _count te = Some (size_word count) -> PTree.get _word te = Some word ->
  readable_share sh -> (cstring sh bytes word * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (reader_token_head k ve te (m_dry jm)) ->
  exists j, reader_number_segment run n [] j /\
    reader_number_current call run ep opened log ids j (word_copy_entry k ve te (m_dry jm)).
Proof.
  cbn zeta. intros Linked Exec Fairly Bounds Count Word Read Own Root.
  assert (Steps : ClightStackInit.ordinary_steps (Clight.globalenv program)
    (reader_token_head k ve te (m_dry jm)) (word_copy_entry k ve te (m_dry jm))).
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
    - apply reader_token_guard with (address := word); [exact Word |].
      exact (cstring_pointer_test _ _ _ _ _ Read Own).
    - unfold word_copy_entry, after_opening. now apply (reader_outstanding_record_reaches_copy _ _ _ _ _ count). }
  destruct (ProductionReaderDelay.reader_number_ordinary _ _ call run ep opened log ids _ _ n Linked Exec Fairly Steps Root)
    as (j & AtCopy & Seen). exists j. exact (conj Seen AtCopy).
Qed.
