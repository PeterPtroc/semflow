From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigReadStart ConfigOwned ConfigReadEndStep ConfigCompareMemory MainReadParser ProcessInput.
From SemFlow Require ClightLocal ConfigLineInput ConfigReadAdvance ConfigWords ProcessCore ProcessDiagnostics ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition width_function := ProgramLink.rename_func config_global f_record_size.
Definition width_compare_guard res yes no :=
  Sifthenelse (Ebinop Cop.Oeq (Etempvar res tint) (Econst_int Int.zero tint) tint) yes no.
Definition width_compare_stmt res label len yes no :=
  Ssequence (Scall (Some res) (Evar _strcmp (Tfunction [uchar_ptr; uchar_ptr] tint cc_default))
    [Etempvar _keyword uchar_ptr; Evar label (tarray tuchar len)])
    (width_compare_guard res yes no).
Definition width_compare_cont res yes no te k :=
  Clight.Kcall (Some res) width_function Clight.empty_env te (Clight.Kseq (width_compare_guard res yes no) k).
Definition width_compare_reply res r te := PTree.set res (Vint r) te.

Lemma width_compare_reaches_call (ge : Clight.genv) fn label b len res yes no word k te m :
  Genv.find_symbol ge _strcmp = Some fn -> Genv.find_funct_ptr ge fn = Some strcmp_external ->
  Genv.find_symbol ge label = Some b -> isptr word -> PTree.get _keyword te = Some word ->
  ordinary_steps ge
    (Clight.State width_function (width_compare_stmt res label len yes no) k Clight.empty_env te m)
    (strcmp_request word (Vptr b Ptrofs.zero) (width_compare_cont res yes no te k) m).
Proof.
  intros Symbol Found Literal Ptr Word. unfold width_compare_stmt, strcmp_request, width_compare_cont.
  eapply next; [apply ClightLocal.step_seq |]. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := word).
    + now apply eval_Etempvar.
    + destruct word; try contradiction; reflexivity.
    + eapply eval_Econs with (v1 := Vptr b Ptrofs.zero).
      * eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
          [now apply eval_Evar_global | now apply deref_loc_reference].
      * reflexivity.
      * constructor.
  - exact Found.
Qed.

Lemma width_compare_takes_branch ge res r te k m yes no :
  ordinary_steps ge (Clight.Returnstate (Vint r) (width_compare_cont res yes no te k) m)
    (Clight.State width_function (if Int.eq r Int.zero then yes else no) k Clight.empty_env (width_compare_reply res r te) m).
Proof.
  unfold width_compare_cont, width_compare_reply, width_compare_guard.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|apply done].
  eapply ClightLocal.step_ifthenelse with (b := Int.eq r Int.zero) (v1 := Val.of_bool (Int.eq r Int.zero)).
  - eapply eval_Ebinop with (v1 := Vint r) (v2 := Vint Int.zero).
    + apply eval_Etempvar, PTree.gss.
    + constructor.
    + reflexivity.
  - destruct (Int.eq r Int.zero); reflexivity.
Qed.

Local Lemma width_compare_decision r x y :
  (r = Int.zero <-> x = y) -> Int.eq r Int.zero = if ConfigWords.word_eq_dec x y then true else false.
Proof.
  intro Result. destruct (ConfigWords.word_eq_dec x y) as [-> | Different].
  - rewrite (proj2 Result eq_refl). now apply Int.eq_true.
  - apply Int.eq_false. intro Zero. apply Different, Result, Zero.
Qed.

Definition width_branch_for (bytes literal : list byte) (yes no : statement) := if ConfigWords.word_eq_dec bytes literal then yes else no.

(* The real compare call is enabled from the owned strings. Every modeled
   response selects the same branch and preserves the exact dry memory. *)
Theorem width_compare_scheduled (ge : Clight.genv) w log pid p f state ids fn label b len res yes no word k te jm sh bytes literal R :
  let pending := strcmp_request word (Vptr b Ptrofs.zero) (width_compare_cont res yes no te k) (m_dry jm) in
  ProcessCore.mapping w = None -> Genv.find_symbol ge _strcmp = Some fn -> Genv.find_funct_ptr ge fn = Some strcmp_external ->
  Genv.find_symbol ge label = Some b -> isptr word -> PTree.get _keyword te = Some word ->
  readable_share sh -> compare_resources sh Ers word (Vptr b Ptrofs.zero) bytes literal R (m_phi jm) ->
  (exists returned, strcmp_call pending returned) /\
  forall returned, strcmp_call pending returned ->
    exists r, (r = Int.zero <-> bytes = literal) /\
      input_path ge pid
        (replace_input_life w log pid p f state ids
          (Clight.State width_function (width_compare_stmt res label len yes no) k Clight.empty_env te (m_dry jm)))
        [InputMemory pid CompareReaderStrings]
        (replace_input_life w log pid p f state ids
          (Clight.State width_function (width_branch_for bytes literal yes no) k Clight.empty_env (width_compare_reply res r te) (m_dry jm))).
Proof.
  cbn zeta. intros Map Symbol Found Label Ptr Word Read Owned.
  split.
  - eapply strcmp_enabled; [exact Read | exact readable_Ers | exact Owned].
  - intros returned Call.
    destruct (strcmp_realizes_contract jm sh Ers word (Vptr b Ptrofs.zero) bytes literal R _ _ Read readable_Ers Owned Call)
      as (r & Compared & ->). exists r. split; [exact Compared |].
    eapply InputEmit with (resumed := replace_input_life w log pid p f state ids
      (Clight.Returnstate (Vint r) (width_compare_cont res yes no te k) (m_dry jm))).
    + apply input_c_steps_replace; [exact Map |]. eapply width_compare_reaches_call; eassumption.
    + apply input_memory_call_schedule; [exact Map | exact Call | reflexivity].
    + apply InputSilent. apply input_c_steps_replace; [exact Map |].
      pose proof (width_compare_takes_branch ge res r te k (m_dry jm) yes no) as Branch.
      rewrite (width_compare_decision r bytes literal Compared) in Branch. unfold width_branch_for.
      destruct (ConfigWords.word_eq_dec bytes literal); exact Branch.
Qed.

Definition set_width tmp value := Sset tmp (Ecast (Econst_int (Int.repr value) tint) tint).
Definition return_width_temp tmp := Sreturn (Some (Etempvar tmp tint)).
Definition return_width_const value := Sreturn (Some (Econst_int (Int.repr value) tint)).
Definition width_setup_body := Ssequence
  (width_compare_stmt _t'1 (config_global ___stringlit_11) 7 (set_width _t'2 6) (set_width _t'2 0))
  (return_width_temp _t'2).
Definition width_configured_body := Ssequence
  (width_compare_stmt _t'3 (config_global ___stringlit_12) 6 (return_width_const 4) Sskip)
  (Ssequence
    (width_compare_stmt _t'4 (config_global ___stringlit_13) 5 (set_width _t'5 5) (set_width _t'5 0))
    (return_width_temp _t'5)).

Theorem record_size_body_generated : fn_body width_function = Ssequence
  (Sset _has_config (Ecast (Etempvar _has_config tbool) tbool))
  (Ssequence (Sifthenelse (Eunop Cop.Onotbool (Etempvar _has_config tbool) tint) width_setup_body Sskip)
    width_configured_body).
Proof. reflexivity. Qed.

Theorem linked_record_size_sites :
  match ProgramLink.linked with
  | Some program => PTree.get (config_global _record_size) (prog_defmap program) = Some (Gfun (Ctypes.Internal width_function)) /\
      PTree.get _strcmp (prog_defmap program) = Some (Gfun strcmp_external) /\
      PTree.get (config_global ___stringlit_11) (prog_defmap program) = Some (Gvar v___stringlit_11) /\
      PTree.get (config_global ___stringlit_12) (prog_defmap program) = Some (Gvar v___stringlit_12) /\
      PTree.get (config_global ___stringlit_13) (prog_defmap program) = Some (Gvar v___stringlit_13)
  | None => False
  end.
Proof. vm_compute. auto. Qed.

Definition width_params word configured := PTree.set _has_config (Val.of_bool configured)
  (PTree.set _keyword word (Clight.create_undef_temps (fn_temps width_function))).
Definition width_temps word configured := PTree.set _has_config (Val.of_bool configured) (width_params word configured).
Definition width_running word (configured : bool) k m :=
  Clight.State width_function (if configured then width_configured_body else width_setup_body)
    (if configured then k else Clight.Kseq width_configured_body k) Clight.empty_env (width_temps word configured) m.

Lemma record_size_branches ge word configured k m :
  ordinary_steps ge (Clight.Callstate (Ctypes.Internal width_function) [word; Val.of_bool configured] k m)
    (width_running word configured k m).
Proof.
  unfold width_running. eapply next.
  - apply ClightLocal.step_internal_function with (le := width_params word configured).
    apply Clight.function_entry2_intro.
    + constructor.
    + apply ConfigReadAdvance.ids_distinct_norepet. vm_compute. reflexivity.
    + vm_compute. intros x y [<- | [<- | []]] Member Same; subst y;
        repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
    + constructor.
    + reflexivity.
  - rewrite record_size_body_generated. eapply next; [apply ClightLocal.step_seq |]. eapply next.
    + eapply ClightLocal.step_set with (v := Val.of_bool configured). eapply eval_Ecast with (v1 := Val.of_bool configured).
      * apply eval_Etempvar. unfold width_params. apply PTree.gss.
      * destruct configured; reflexivity.
    + fold (width_temps word configured). eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
      eapply next.
      * eapply ClightLocal.step_ifthenelse with (b := negb configured) (v1 := Val.of_bool (negb configured)).
        -- eapply eval_Eunop with (v1 := Val.of_bool configured). ++ apply eval_Etempvar, PTree.gss. ++ destruct configured; reflexivity.
        -- destruct configured; reflexivity.
      * destruct configured; [eapply next; [apply ClightLocal.step_skip_seq | apply done] | apply done].
Qed.

Local Lemma return_width ge te k m e value :
  0 <= value <= 6 -> typeof e = tint ->
  Clight.eval_expr ge Clight.empty_env te m e (Vint (Int.repr value)) ->
  ordinary_steps ge (Clight.State width_function (Sreturn (Some e)) k Clight.empty_env te m)
    (Clight.Returnstate (size_word value) (Clight.call_cont k) m).
Proof.
  intros Bound Ty Eval. eapply next; [|apply done].
  eapply ClightLocal.step_return_1; [exact Eval | | reflexivity].
  rewrite Ty. change (Some (Vlong (Int64.repr (Int.signed (Int.repr value)))) = Some (size_word value)).
  now rewrite Int.signed_repr by rep_lia.
Qed.

Local Lemma set_and_return_width ge tmp value te k m :
  0 <= value <= 6 ->
  ordinary_steps ge (Clight.State width_function (set_width tmp value) (Clight.Kseq (return_width_temp tmp) k) Clight.empty_env te m)
    (Clight.Returnstate (size_word value) (Clight.call_cont k) m).
Proof.
  intro Bound. eapply next.
  - unfold set_width. apply ClightLocal.step_set with (v := Vint (Int.repr value)).
    eapply eval_Ecast; [constructor | reflexivity].
  - eapply next; [apply ClightLocal.step_skip_seq |].
    unfold return_width_temp. apply return_width; [exact Bound | reflexivity | apply eval_Etempvar, PTree.gss].
Qed.

Local Lemma keyword_argument_set word configured : PTree.get _keyword (width_temps word configured) = Some word.
Proof. unfold width_temps, width_params. now rewrite !PTree.gso, PTree.gss by discriminate. Qed.

(* Internal event counts expose exactly the short-circuiting comparisons
   made by the application, including the missing-CONFIG case. *)
Definition arity_comparisons pid (configured : bool) bytes :=
  if configured then
    if ConfigWords.word_eq_dec bytes ConfigWords.delay_word then [InputMemory pid CompareReaderStrings]
    else [InputMemory pid CompareReaderStrings; InputMemory pid CompareReaderStrings]
  else [InputMemory pid CompareReaderStrings].

Local Lemma keyword_comparison_owned jm sh word bytes gv rhs literal R :
  In (cstring Ers literal rhs) (ConfigWords.keywords gv) ->
  (cstring sh bytes word * (fold_right_sepcon (ConfigWords.keywords gv) * R))%logic (m_phi jm) ->
  compare_resources sh Ers word rhs bytes literal TT (m_phi jm).
Proof.
  intros Member Owned. destruct (sepcon_In _ _ Member) as (Frame & Split).
  eapply WritevMemory.use_derives; [|exact Owned]. unfold compare_resources.
  apply sepcon_derives; [apply VST.msl.seplog.derives_refl |].
  assert (Fold : forall cells : list mpred, fold_right_sepcon cells = fold_right seplog.sepcon seplog.emp cells).
  { induction cells as [|cell cells IH]; [reflexivity |].
    change ((cell * fold_right_sepcon cells)%logic = (cell * fold_right seplog.sepcon seplog.emp cells)%logic).
    now rewrite IH. }
  rewrite Fold, Split, sepcon_assoc. apply sepcon_derives; [apply VST.msl.seplog.derives_refl | exact (@VST.msl.log_normalize.TT_right mpred Nveric (Frame * R)%logic)].
Qed.

Section WidthExecution.
  Context (ge : Clight.genv) (w : ProcessCore.Host) (log : ProcessDiagnostics.DiagnosticStream)
    (pid : positive) (p : ProcessCore.Process) (f : val) (state : ConfigLineInput.InputStream) (ids : list IdAllocation).
  Hypothesis unmapped : ProcessCore.mapping w = None.

  Local Definition at_input s := replace_input_life w log pid p f state ids s.
  Local Definition width_path s es t := input_path ge pid (at_input s) es (at_input t).

  Local Lemma width_path_before_ordinary s t u es :
    ordinary_steps ge s t -> width_path t es u -> width_path s es u.
  Proof.
    intros Prefix Path. unfold width_path, at_input in *.
    eapply (input_path_append ge pid _ _ _ [] es); [|exact Path].
    apply InputSilent. now apply input_c_steps_replace.
  Qed.

  Local Lemma width_path_after_ordinary s t u es :
    width_path s es t -> ordinary_steps ge t u -> width_path s es u.
  Proof.
    intros Path Suffix. unfold width_path, at_input in *.
    rewrite <- (app_nil_r es) at 1. eapply input_path_append; [exact Path |].
    apply InputSilent. now apply input_c_steps_replace.
  Qed.

  Local Lemma width_path_append s t u es fs :
    width_path s es t -> width_path t fs u -> width_path s (es ++ fs) u.
  Proof. apply input_path_append. Qed.

  Local Lemma width_path_compare fn label b len res yes no word k te jm sh bytes literal R :
    Genv.find_symbol ge _strcmp = Some fn -> Genv.find_funct_ptr ge fn = Some strcmp_external ->
    Genv.find_symbol ge label = Some b -> isptr word -> PTree.get _keyword te = Some word ->
    readable_share sh -> compare_resources sh Ers word (Vptr b Ptrofs.zero) bytes literal R (m_phi jm) ->
    exists r, width_path
      (Clight.State width_function (width_compare_stmt res label len yes no) k Clight.empty_env te (m_dry jm))
      [InputMemory pid CompareReaderStrings]
      (Clight.State width_function (width_branch_for bytes literal yes no) k Clight.empty_env (width_compare_reply res r te) (m_dry jm)).
  Proof.
    intros Symbol Found Label Ptr Word Read Own.
    destruct (width_compare_scheduled ge w log pid p f state ids fn label b len res yes no word k te jm sh bytes literal R
      unmapped Symbol Found Label Ptr Word Read Own) as ((returned & Ready) & Reply).
    destruct (Reply returned Ready) as (r & _ & Path). now exists r.
  Qed.

  Theorem record_size_scheduled fn bc bd bt gv k jm sh word bytes configured R :
    Genv.find_symbol ge _strcmp = Some fn -> Genv.find_funct_ptr ge fn = Some strcmp_external ->
    Genv.find_symbol ge (config_global ___stringlit_11) = Some bc ->
    Genv.find_symbol ge (config_global ___stringlit_12) = Some bd ->
    Genv.find_symbol ge (config_global ___stringlit_13) = Some bt ->
    gv ___stringlit_11 = Vptr bc Ptrofs.zero -> gv ___stringlit_12 = Vptr bd Ptrofs.zero -> gv ___stringlit_13 = Vptr bt Ptrofs.zero ->
    isptr word -> readable_share sh ->
    (cstring sh bytes word * (fold_right_sepcon (ConfigWords.keywords gv) * R))%logic (m_phi jm) ->
    width_path (Clight.Callstate (Ctypes.Internal width_function) [word; Val.of_bool configured] k (m_dry jm))
      (arity_comparisons pid configured bytes)
      (Clight.Returnstate (size_word (ConfigWords.arity configured bytes)) (Clight.call_cont k) (m_dry jm)).
  Proof.
    intros Symbol Found ConfigSymbol DelaySymbol TaskSymbol Cfg Delay Task Ptr Read Owned.
    apply width_path_before_ordinary with (t := width_running word configured k (m_dry jm)); [apply record_size_branches |].
    assert (ConfigOwned : compare_resources sh Ers word (Vptr bc Ptrofs.zero) bytes ConfigWords.config_word TT (m_phi jm)).
    { apply (keyword_comparison_owned jm sh word bytes gv (Vptr bc Ptrofs.zero) ConfigWords.config_word R); [|exact Owned].
      rewrite <- Cfg. unfold ConfigWords.keywords. now left. }
    assert (DelayOwned : compare_resources sh Ers word (Vptr bd Ptrofs.zero) bytes ConfigWords.delay_word TT (m_phi jm)).
    { apply (keyword_comparison_owned jm sh word bytes gv (Vptr bd Ptrofs.zero) ConfigWords.delay_word R); [|exact Owned].
      rewrite <- Delay. unfold ConfigWords.keywords. right. now left. }
    assert (TaskOwned : compare_resources sh Ers word (Vptr bt Ptrofs.zero) bytes ConfigWords.task_word TT (m_phi jm)).
    { apply (keyword_comparison_owned jm sh word bytes gv (Vptr bt Ptrofs.zero) ConfigWords.task_word R); [|exact Owned].
      rewrite <- Task. unfold ConfigWords.keywords. right. right. now left. }
    destruct configured.
    - cbn [width_running width_configured_body].
      set (tail := Ssequence (width_compare_stmt _t'4 (config_global ___stringlit_13) 5
        (set_width _t'5 5) (set_width _t'5 0)) (return_width_temp _t'5)).
      eapply width_path_before_ordinary; [eapply next; [apply ClightLocal.step_seq | apply done] |].
      destruct (width_path_compare fn (config_global ___stringlit_12) bd 6 _t'3 (return_width_const 4) Sskip
        word (Clight.Kseq tail k) (width_temps word true) jm sh bytes ConfigWords.delay_word TT
        Symbol Found DelaySymbol Ptr (keyword_argument_set word true) Read DelayOwned) as (r & Compared).
      unfold ConfigWords.arity, arity_comparisons, width_branch_for in *.
      destruct (ConfigWords.word_eq_dec bytes ConfigWords.delay_word) as [Match | Different].
      + eapply width_path_after_ordinary; [exact Compared |].
        unfold return_width_const. apply (return_width ge _ (Clight.Kseq tail k)); [lia | reflexivity | constructor].
      + change [InputMemory pid CompareReaderStrings; InputMemory pid CompareReaderStrings]
          with ([InputMemory pid CompareReaderStrings] ++ [InputMemory pid CompareReaderStrings]).
        eapply width_path_append; [exact Compared |].
        eapply width_path_before_ordinary; [eapply next; [apply ClightLocal.step_skip_seq | apply done] |].
        unfold tail. eapply width_path_before_ordinary; [eapply next; [apply ClightLocal.step_seq | apply done] |].
        assert (Keyword : PTree.get _keyword (width_compare_reply _t'3 r (width_temps word true)) = Some word).
        { unfold width_compare_reply. rewrite PTree.gso by discriminate. apply keyword_argument_set. }
        destruct (width_path_compare fn (config_global ___stringlit_13) bt 5 _t'4 (set_width _t'5 5) (set_width _t'5 0)
          word (Clight.Kseq (return_width_temp _t'5) k) (width_compare_reply _t'3 r (width_temps word true))
          jm sh bytes ConfigWords.task_word TT Symbol Found TaskSymbol Ptr Keyword Read TaskOwned) as (r' & Last).
        unfold width_branch_for in Last. destruct (ConfigWords.word_eq_dec bytes ConfigWords.task_word);
          (eapply width_path_after_ordinary; [exact Last | apply set_and_return_width; lia]).
    - cbn [width_running width_setup_body].
      eapply width_path_before_ordinary; [eapply next; [apply ClightLocal.step_seq | apply done] |].
      destruct (width_path_compare fn (config_global ___stringlit_11) bc 7 _t'1 (set_width _t'2 6) (set_width _t'2 0)
        word (Clight.Kseq (return_width_temp _t'2) (Clight.Kseq width_configured_body k)) (width_temps word false)
        jm sh bytes ConfigWords.config_word TT Symbol Found ConfigSymbol Ptr (keyword_argument_set word false) Read ConfigOwned)
        as (r & Compared).
      unfold ConfigWords.arity, arity_comparisons, width_branch_for in *. destruct (ConfigWords.word_eq_dec bytes ConfigWords.config_word);
        (eapply width_path_after_ordinary; [exact Compared | apply set_and_return_width with (k := Clight.Kseq width_configured_body k); lia]).
  Qed.
End WidthExecution.
