From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadRecords ConfigReadOpen
  ConfigReadCopyStep ConfigReadTokenControl ConfigReadFieldStep ConfigRecordSizeStep ConfigReadEndStep
  ConfigReadPrefix ConfigReadInvariant ConfigReadFlow ConfigReadCleanup ConfigHeapCalls MainReadParser ProcessInput.
From SemFlow Require ClightLocal ConfigLibc ConfigTask ConfigWords ProcessCore ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition width_site := config_global _record_size.
Definition width_check := ProgramLink.rename_stmt config_global check_width.
Definition width_load := Sset _expected (Etempvar _t'8 tulong).
Definition after_opening := copy_fragment linked_copy_label reader_after_word_copy.
Definition opening_line_temps te current := PTree.set _start_line (size_word current) te.
Definition opening_cont ve te k current := Clight.Kcall (Some _t'8) linked_reader ve
  (opening_line_temps te current) (Clight.Kseq width_load (Clight.Kseq width_check (Clight.Kseq after_opening (reader_token_cont k)))).
Definition opening_call ve te k current word has m :=
  Clight.Callstate (Ctypes.Internal width_function) [word; Val.of_bool has] (opening_cont ve te k current) m.

(* With zero outstanding fields, the real inner loop sets the start line
   and invokes the linked record_size function on its current token. *)
Theorem reader_open_reaches_width (ge : Clight.genv) ve te k m current word has fn :
  PTree.get _count te = Some (size_word 0) -> PTree.get _line_no te = Some (size_word current) ->
  PTree.get _has_config te = Some (Val.of_bool has) -> PTree.get _word te = Some word -> isptr word ->
  PTree.get width_site ve = None -> Genv.find_symbol ge width_site = Some fn ->
  Genv.find_funct_ptr ge fn = Some (Ctypes.Internal width_function) ->
  ordinary_steps ge (Clight.State linked_reader reader_word_block (reader_token_cont k) ve te m)
    (opening_call ve te k current word has m).
Proof.
  intros Count Line Has Word Ptr Local Symbol Found. rewrite reader_word_copy_generated at 1.
  eapply next; [apply ClightLocal.step_seq |].
  replace (match reader_word_block with Ssequence opening _ => opening | _ => Sskip end)
    with (ProgramLink.rename_stmt config_global open_record) by reflexivity.
  unfold open_record. cbn [ProgramLink.rename_stmt ProgramLink.rename_expr].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue).
    + eapply eval_Ebinop with (v1 := size_word 0) (v2 := Vint Int.zero); [now apply eval_Etempvar | constructor | reflexivity].
    + reflexivity.
  - eapply next; [apply ClightLocal.step_seq |].
    eapply next; [apply ClightLocal.step_set, eval_Etempvar; exact Line |].
    eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
    unfold select_width. cbn [ProgramLink.rename_stmt ProgramLink.rename_expr].
    eapply next; [apply ClightLocal.step_seq |]. eapply next; [|apply done].
    unfold opening_call, opening_cont, opening_line_temps, width_site in *.
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference].
    + eapply eval_Econs with (v1 := word).
      * apply eval_Etempvar. now rewrite PTree.gso by discriminate.
      * destruct word; try contradiction; reflexivity.
      * eapply eval_Econs with (v1 := Val.of_bool has).
        -- apply eval_Etempvar. now rewrite PTree.gso by discriminate.
        -- destruct has; reflexivity.
        -- constructor.
    + exact Found.
Qed.

Definition width_reply_temps te current width := PTree.set _expected (size_word width)
  (PTree.set _t'8 (size_word width) (opening_line_temps te current)).
Definition keyword_error_label has := config_global (bad_keyword_symbol has).
Definition keyword_error_temps (te : Clight.temp_env) (address : val) := PTree.set _error address (PTree.set _t'9 address te).
Definition opened_record ve te k current width (msg : val) m :=
  let temps := width_reply_temps te current width in
  if Z.eqb width 0 then Clight.State linked_reader Sbreak (Clight.Kseq after_opening (reader_token_cont k)) ve
      (keyword_error_temps temps msg) m
  else Clight.State linked_reader after_opening (reader_token_cont k) ve temps m.

Theorem reader_open_checks_width (ge : Clight.genv) ve te k m current width has bad :
  0 <= width <= 6 -> PTree.get _has_config te = Some (Val.of_bool has) ->
  (width = 0 -> PTree.get (keyword_error_label has) ve = None /\ Genv.find_symbol ge (keyword_error_label has) = Some bad) ->
  ordinary_steps ge (Clight.Returnstate (size_word width) (opening_cont ve te k current) m)
    (opened_record ve te k current width (Vptr bad Ptrofs.zero) m).
Proof.
  intros Bounds Has Literal. unfold opening_cont, width_load.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_set, eval_Etempvar, PTree.gss |].
  eapply next; [apply ClightLocal.step_skip_seq |]. fold (width_reply_temps te current width).
  assert (Selected : Clight.eval_expr ge ve (width_reply_temps te current width) m
    (Ebinop Cop.Oeq (Etempvar _expected tulong) (Econst_int Int.zero tint) tint) (Val.of_bool (Z.eqb width 0))).
  { eapply eval_Ebinop with (v1 := size_word width) (v2 := Vint Int.zero); [apply eval_Etempvar, PTree.gss | constructor |].
    change (Some (Val.of_bool (Int64.eq (Int64.repr width) Int64.zero)) = Some (Val.of_bool (Z.eqb width 0))).
    unfold Int64.eq. rewrite Int64.unsigned_repr by rep_lia. change (Int64.unsigned Int64.zero) with 0.
    destruct (zeq width 0) as [-> | Different]; [reflexivity |]. apply Z.eqb_neq in Different. now rewrite Different. }
  unfold width_check, check_width. cbn [ProgramLink.rename_stmt ProgramLink.rename_expr].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Z.eqb width 0) (v1 := Val.of_bool (Z.eqb width 0));
      [exact Selected | destruct (Z.eqb width 0); reflexivity].
  - unfold opened_record. destruct (Z.eqb width 0) eqn:Zero.
    + apply Z.eqb_eq in Zero. destruct (Literal Zero) as (Local & Symbol).
      assert (Configured : PTree.get _has_config (width_reply_temps te current width) = Some (Val.of_bool has)).
      { unfold width_reply_temps, opening_line_temps. now rewrite !PTree.gso by discriminate. }
      eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |].
      unfold bad_keyword_choice. cbn [ProgramLink.rename_stmt ProgramLink.rename_expr].
      eapply next.
      * eapply ClightLocal.step_ifthenelse with (b := has) (v1 := Val.of_bool has);
          [now apply eval_Etempvar | destruct has; reflexivity].
      * destruct has; cbn [keyword_error_label bad_keyword_symbol] in Local, Symbol;
          (eapply next;
            [apply ClightLocal.step_set with (v := Vptr bad Ptrofs.zero);
             eapply eval_Ecast with (v1 := Vptr bad Ptrofs.zero);
             [eapply eval_Elvalue with (loc := bad) (ofs := Ptrofs.zero) (bf := Full);
               [now apply eval_Evar_global | now apply deref_loc_reference] | reflexivity]
            |eapply next; [apply ClightLocal.step_skip_seq |];
             eapply next; [apply ClightLocal.step_set, eval_Etempvar, PTree.gss |];
             eapply next; [apply ClightLocal.step_skip_seq | apply done]]).
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Local Lemma reader_control_around_path ge w log pid p f state ids before start finish after events :
  ProcessCore.mapping w = None -> ordinary_steps ge before start -> ordinary_steps ge finish after ->
  input_path ge pid (replace_input_life w log pid p f state ids start) events
    (replace_input_life w log pid p f state ids finish) ->
  input_path ge pid (replace_input_life w log pid p f state ids before) events
    (replace_input_life w log pid p f state ids after).
Proof.
  intros Map Before After Run.
  pose proof (InputSilent _ _ _ _ (input_c_steps_replace ge pid w p log f state ids finish after Map After)) as Tail.
  pose proof (input_path_append _ _ _ _ _ events [] Run Tail) as Rest.
  rewrite app_nil_r in Rest. eapply (input_path_append _ _ _ _ _ [] events); [|exact Rest].
  apply InputSilent. now apply input_c_steps_replace.
Qed.

(* The opening control path and record_size use the same token and memory.
   Report the grammar width to the caller, including zero on rejection. *)
Theorem linked_reader_opens_record program w log pid p f state ids k ve te jm current phase kw sh gv bc bd bt bad R :
  let ge := Clight.globalenv program in
  let has := configured phase in
  let word := ConfigTask.address kw in
  let bytes := ConfigTask.word_bytes kw in
  let width := grammar_width phase kw in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None ->
  PTree.get _count te = Some (size_word 0) -> PTree.get _line_no te = Some (size_word current) ->
  PTree.get _has_config te = Some (Val.of_bool has) -> PTree.get _word te = Some word ->
  PTree.get width_site ve = None ->
  Genv.find_symbol ge (config_global ___stringlit_11) = Some bc ->
  Genv.find_symbol ge (config_global ___stringlit_12) = Some bd ->
  Genv.find_symbol ge (config_global ___stringlit_13) = Some bt ->
  gv ___stringlit_11 = Vptr bc Ptrofs.zero -> gv ___stringlit_12 = Vptr bd Ptrofs.zero ->
  gv ___stringlit_13 = Vptr bt Ptrofs.zero ->
  (width = 0 -> PTree.get (keyword_error_label has) ve = None /\ Genv.find_symbol ge (keyword_error_label has) = Some bad) ->
  readable_share sh ->
  (ConfigTask.word_at sh kw * (fold_right_sepcon (ConfigWords.keywords gv) * R))%logic (m_phi jm) ->
  input_path ge pid
    (replace_input_life w log pid p f state ids (reader_token_head k ve te (m_dry jm)))
    (arity_comparisons pid has bytes)
    (replace_input_life w log pid p f state ids (opened_record ve te k current width (Vptr bad Ptrofs.zero) (m_dry jm))).
Proof.
  cbn zeta. intros Linked Map Count Line Configured Word Local CfgSym DelaySym TaskSym Cfg Delay Task Literal Read Owned.
  pose proof linked_record_size_sites as Sites. rewrite Linked in Sites. destruct Sites as (Size & Compare & _).
  destruct (defmap_callable _ _ _ Size) as (width_fn & WidthSym & WidthFn).
  destruct (defmap_callable _ _ _ Compare) as (strcmp_fn & CompareSym & CompareFn).
  unfold ConfigTask.word_at in Owned.
  pose proof (cstring_pointer_test _ _ _ _ _ Read Owned) as Live.
  assert (Ptr : isptr (ConfigTask.address kw)).
  { destruct Live as [(_ & Contra) | (b & ofs & -> & _)]; [discriminate | exact I]. }
  pose proof (reader_token_guard (Clight.globalenv program) k ve te (m_dry jm) _ true Word Live) as Guard.
  pose proof (reader_open_reaches_width _ ve te k (m_dry jm) current _ _ width_fn
     Count Line Configured Word Ptr Local WidthSym WidthFn) as Open.
  pose proof (record_size_scheduled _ w log pid p f state ids Map strcmp_fn bc bd bt gv
    (opening_cont ve te k current) jm sh _ _ (configured phase) R CompareSym CompareFn CfgSym DelaySym TaskSym Cfg Delay Task Ptr Read Owned) as Run.
  change (input_path (Clight.globalenv program) pid
    (replace_input_life w log pid p f state ids (opening_call ve te k current (ConfigTask.address kw) (configured phase) (m_dry jm)))
    (arity_comparisons pid (configured phase) (ConfigTask.word_bytes kw))
    (replace_input_life w log pid p f state ids
      (Clight.Returnstate (size_word (ConfigWords.arity (configured phase) (ConfigTask.word_bytes kw)))
        (opening_cont ve te k current) (m_dry jm)))) in Run.
  rewrite record_size_matches_grammar in Run. fold (grammar_width phase kw) in Run.
  eapply reader_control_around_path; [exact Map | | | exact Run].
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Guard | exact Open].
  - apply reader_open_checks_width with (has := configured phase); [apply grammar_width_fits | exact Configured | exact Literal].
Qed.

(* The success continuation above is precisely the starting point of the
   existing field-copy proof. This includes strdup failure on a valid word. *)
Theorem linked_reader_copies_first_field program w log pid p f state k ve te jm current phase kw bad fb slots label sh e ids R reply memory :
  let ge := Clight.globalenv program in
  let word := ConfigTask.address kw in
  let bytes := ConfigTask.word_bytes kw in
  let width := grammar_width phase kw in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None -> 0 < width -> Zlength slots = 6 ->
  PTree.get _count te = Some (size_word 0) -> PTree.get _word te = Some word ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _strdup ve = None -> PTree.get linked_copy_label ve = None ->
  Genv.find_symbol ge linked_copy_label = Some label -> readable_share sh -> heap_matches ids jm ->
  copy_frame p fb slots sh word bytes e ids (field_error_string label * R)%logic (m_phi jm) ->
  input_path ge pid
    (replace_input_life w log pid p f state ids (reader_token_head k ve te (m_dry jm)))
    (arity_comparisons pid (configured phase) bytes)
    (replace_input_life w log pid p f state ids (opened_record ve te k current width (Vptr bad Ptrofs.zero) (m_dry jm))) ->
  ConfigLibc.libc_strdup p word (m_dry jm) reply memory ->
  exists after errno, ConfigTask.duplicate_result ids bytes reply /\
    heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
    copied_frame p fb slots 0 sh word bytes errno ids reply (field_error_string label * R)%logic (m_phi after) /\
    input_path ge pid
      (replace_input_life w log pid p f state ids (reader_token_head k ve te (m_dry jm)))
      (arity_comparisons pid (configured phase) bytes ++ [InputMemory pid (DuplicateReaderAllocation ids reply)])
      (replace_input_life w log pid p f state (ConfigTask.duplicate_allocations ids reply)
        (after_reader_field k ve (width_reply_temps te current width) 0 width label reply (m_dry after))).
Proof.
  cbn zeta. intros Linked Map Width Slots Count Word Field Dup Error Symbol Read Ledger Owned Open DupReply.
  assert (Nonzero : (grammar_width phase kw =? 0) = false) by (apply Z.eqb_neq; lia).
  unfold opened_record in Open. rewrite Nonzero in Open.
  pose proof (grammar_width_fits phase kw) as Bound.
  assert (Count' : PTree.get _count (width_reply_temps te current (grammar_width phase kw)) = Some (size_word 0)).
  { unfold width_reply_temps, opening_line_temps. now rewrite !PTree.gso by discriminate. }
  assert (Word' : PTree.get _word (width_reply_temps te current (grammar_width phase kw)) = Some (ConfigTask.address kw)).
  { unfold width_reply_temps, opening_line_temps. now rewrite !PTree.gso by discriminate. }
  destruct (linked_reader_loop_copies_field program w log pid p f state k ve
    (width_reply_temps te current (grammar_width phase kw)) jm fb slots 0 (grammar_width phase kw) label sh _ _ e ids R reply memory
    Linked Map ltac:(lia) (proj2 Bound) Slots Count' (PTree.gss _ _ _) Word' Field Dup Error Symbol Read Ledger Owned DupReply)
    as (after & errno & Copied & Heap & Post & Path).
  exists after, errno. split; [exact Copied | split; [exact Heap | split; [exact Post |]]].
  eapply input_path_append; [exact Open | exact Path].
Qed.

Definition bad_keyword_address (bad : block) := Vptr bad Ptrofs.zero.

Theorem linked_reader_invalid_keyword_reports ge w log pid p f state ids k ve te jm current phase kw bad R :
  let bad_addr := bad_keyword_address bad in
  let has := configured phase in
  ProcessCore.mapping w = None -> grammar_width phase kw = 0 ->
  (cstring Ers (ConfigWords.bytes (bad_keyword_message has)) bad_addr * R)%logic (m_phi jm) ->
  input_path ge pid
    (replace_input_life w log pid p f state ids (reader_token_head k ve te (m_dry jm)))
    (arity_comparisons pid has (ConfigTask.word_bytes kw))
    (replace_input_life w log pid p f state ids (opened_record ve te k current (grammar_width phase kw) bad_addr (m_dry jm))) ->
  input_path ge pid
    (replace_input_life w log pid p f state ids (reader_token_head k ve te (m_dry jm)))
    (arity_comparisons pid has (ConfigTask.word_bytes kw))
    (replace_input_life w log pid p f state ids
      (Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve
         (keyword_error_temps (width_reply_temps te current 0) bad_addr) (m_dry jm))).
Proof.
  cbn zeta. intros Map Invalid Owned Open.
  rewrite Invalid in Open. cbn [opened_record Z.eqb] in Open.
  eapply reader_control_around_path; [exact Map | apply done | | exact Open].
  eapply reader_token_failure_to_report; [apply PTree.gss |].
  eapply cstring_pointer_test; [exact readable_Ers | exact Owned].
Qed.
