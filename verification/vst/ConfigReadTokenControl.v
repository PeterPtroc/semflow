From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem binop_lemmas4.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigReadStart ConfigOwned ConfigReadAssembly ConfigReadFlow ConfigReadIterationStep
  ConfigReadTokenizerStep ConfigReadCopyStep ConfigReadEndStep ConfigReadCleanup MainReadParser ProcessInput
  ConfigHeapCalls ConfigTokenMemory ConfigLex ConfigTokenWindow ConfigTokenizer ConfigGetline ConfigReadWordStep.
From SemFlow Require ClightLocal ConfigLibc ConfigReadClose ConfigReadOpen ConfigReadTokenStep ConfigReadTokenLoop ConfigWords Input ProgramLink ProcessCore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition reader_token_loop := fst reader_token_parts.
Definition reader_token_check := snd reader_token_parts.
Definition reader_token_increment := tokenizer_fragment false (config_global _whitespace).
Definition reader_token_following k := Clight.Kseq reader_token_check (reader_loop_cont k).
Definition reader_token_cont k := Clight.Kloop1 reader_word_loop_body reader_token_increment (reader_token_following k).
Definition reader_token_head k ve te m := Clight.State linked_reader reader_token_loop (reader_token_following k) ve te m.

Lemma reader_token_control_generated :
  reader_token_loop = Sloop reader_word_loop_body reader_token_increment /\
  reader_word_loop_body = Ssequence ConfigReadTokenStep.token_guard reader_word_block /\
  reader_token_check = ConfigReadClose.check_record.
Proof. repeat split; reflexivity. Qed.

Definition pointer_test (m : mem) address result :=
  (address = nullval /\ result = false) \/
  exists b ofs, address = Vptr b ofs /\ result = true /\ Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true.

Lemma reader_eval_pointer_test ge ve te m id address result :
  PTree.get id te = Some address -> pointer_test m address result ->
  Clight.eval_expr ge ve te m
    (Ebinop Cop.One (Etempvar id uchar_ptr) (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint) (Val.of_bool result).
Proof.
  intros Temp Compared.
  eapply eval_Ebinop with (v1 := address) (v2 := nullval).
  - now apply eval_Etempvar.
  - eapply eval_Ecast; [constructor | reflexivity].
  - destruct Compared as [[-> ->] | (b & ofs & -> & -> & Valid)]; [reflexivity |].
    change (option_map Val.of_bool (if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs)
      then Some true else None) = Some Vtrue). now rewrite Valid.
Qed.

(* On exhaustion only the inner loop is exited. Its cleanup guard still
   decides whether to seek the next line or report a rejection. *)
Theorem reader_token_guard ge k ve te m address more :
  PTree.get _word te = Some address -> pointer_test m address more ->
  ordinary_steps ge (reader_token_head k ve te m)
    (if more then Clight.State linked_reader reader_word_block (reader_token_cont k) ve te m
     else Clight.State linked_reader reader_token_check (reader_loop_cont k) ve te m).
Proof.
  intros Word Observe.
  unfold reader_token_head. rewrite (proj1 reader_token_control_generated) at 1.
  eapply next; [apply ClightLocal.step_loop |]. fold (reader_token_cont k).
  rewrite (proj1 (proj2 reader_token_control_generated)) at 1.
  eapply next; [apply ClightLocal.step_seq |].
  eapply next.
  - unfold ConfigReadTokenStep.token_guard.
    eapply ClightLocal.step_ifthenelse with (b := more) (v1 := Val.of_bool more).
    + eapply reader_eval_pointer_test; eassumption.
    + destruct more; reflexivity.
  - destruct more.
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
    + eapply next; [apply ClightLocal.step_break_seq |].
      eapply next; [apply ClightLocal.step_break_loop1 |].
      eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Theorem reader_token_line_done ge k ve te m :
  PTree.get _error te = Some nullval ->
  ordinary_steps ge (Clight.State linked_reader reader_token_check (reader_loop_cont k) ve te m)
    (reader_loop_state k ve te m).
Proof.
  intro Clean. rewrite (proj2 (proj2 reader_token_control_generated)).
  eapply next.
  - unfold ConfigReadClose.check_record.
    eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse).
    + exact (reader_eval_pointer_test ge ve te m _error nullval false Clean (or_introl (conj eq_refl eq_refl))).
    + reflexivity.
  - apply reader_loop_iterates.
Qed.

Theorem reader_token_failure_to_report ge k ve te m tail address :
  PTree.get _error te = Some address -> pointer_test m address true ->
  ordinary_steps ge (Clight.State linked_reader Sbreak (Clight.Kseq tail (reader_token_cont k)) ve te m)
    (Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve te m).
Proof.
  intros Error Observe. unfold reader_token_cont, reader_token_following.
  eapply next; [apply ClightLocal.step_break_seq |].
  eapply next; [apply ClightLocal.step_break_loop1 |].
  rewrite (proj2 (proj2 reader_token_control_generated)).
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - unfold ConfigReadClose.check_record.
    eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue).
    + exact (reader_eval_pointer_test ge ve te m _error address true Error Observe).
    + reflexivity.
  - eapply next; [apply ClightLocal.step_break_loop1 |].
    eapply next; [apply ClightLocal.step_skip_seq |].
    rewrite (proj2 reader_iteration_generated). eapply next; [apply ClightLocal.step_seq | apply done].
Qed.

Definition advanced_count_temps te n := PTree.set _count (size_word (n + 1)) (PTree.set _t'13 (size_word (n + 1)) te).

Theorem reader_advances_saved_count ge code ve k te m n following :
  PTree.get _count te = Some (size_word n) ->
  ordinary_steps ge (Clight.State code (Ssequence increment_count following) k ve te m)
    (Clight.State code following k ve (advanced_count_temps te n) m).
Proof.
  intro Count. unfold increment_count, advanced_count_temps.
  eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply next.
  - apply ClightLocal.step_set with (v := size_word (n + 1)).
    eapply eval_Ecast with (v1 := size_word (n + 1)); [|reflexivity].
    eapply eval_Ebinop with (v1 := size_word n) (v2 := Vint Int.one).
    + now apply eval_Etempvar.
    + constructor.
    + change (Some (Vlong (Int64.add (Int64.repr n) (Int64.repr 1))) = Some (Vlong (Int64.repr (n + 1)))).
      now rewrite add64_repr.
  - eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [apply ClightLocal.step_set, eval_Etempvar, PTree.gss |].
    eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

(* The Clight increment statement is the second component of the real
   token loop, so strtok_r(NULL, ...) is reached only after processing. *)
Theorem reader_token_reaches_increment ge k ve te m :
  ordinary_steps ge (Clight.State linked_reader Sskip (reader_token_cont k) ve te m)
    (Clight.State linked_reader reader_token_increment
      (Clight.Kloop2 reader_word_loop_body reader_token_increment (reader_token_following k)) ve te m).
Proof. eapply next; [apply ClightLocal.step_skip_or_continue_loop1; now left | apply done]. Qed.

Definition reader_increment_cont k :=
  Clight.Kloop2 reader_word_loop_body reader_token_increment (reader_token_following k).

Theorem reader_token_next_scheduled program w log pid p f state ids k ve te jm ptr wb xb rest R :
  let ge := Clight.globalenv program in
  let ds := Vptr wb Ptrofs.zero in let ctx := Vptr xb Ptrofs.zero in
  let pending := strtok_request nullval ds ctx
    (token_call_cont false linked_reader ve te ptr (reader_increment_cont k)) (m_dry jm) in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None -> isptr ptr ->
  PTree.get _context ve = Some (xb, uchar_ptr) -> PTree.get _strtok_r ve = None ->
  PTree.get (config_global _whitespace) ve = None -> Genv.find_symbol ge (config_global _whitespace) = Some wb ->
  heap_matches ids jm -> tokenizer_frame rest ptr ctx ptr ds R (m_phi jm) ->
  (exists returned, strtok_call pending returned) /\
  forall returned, strtok_call pending returned ->
    exists reply after, token_call rest reply /\ heap_matches ids after /\
      tokenizer_after rest ptr ctx ds reply R (m_phi after) /\
      input_path ge pid
        (replace_input_life w log pid p f state ids (Clight.State linked_reader Sskip (reader_token_cont k) ve te (m_dry jm)))
        [InputMemory pid TokenizeWord]
        (replace_input_life w log pid p f state ids (reader_token_head k ve (token_return_temps false ptr reply te) (m_dry after))).
Proof.
  cbn zeta. intros Linked Map Ptr Local NotShadowed Global Space Heap Owned.
  pose proof linked_reader_tokenizer as Definitions. rewrite Linked in Definitions. destruct Definitions as (_ & Tokenizer & _).
  destruct (defmap_callable _ _ _ Tokenizer) as (fn & Symbol & Found).
  destruct (reader_tokenizer_scheduled _ false linked_reader ve te (reader_increment_cont k) jm ptr ptr xb
    (config_global _whitespace) wb xb fn rest R ids w log pid p f state
    Map Ptr ltac:(discriminate) Local Global Space NotShadowed Symbol Found (fun _ => eq_refl) Heap Owned)
    as (Ready & Replies).
  split; [exact Ready |]. intros returned Call.
  destruct (Replies returned Call) as (reply & after & Lex & Kept & After & Path).
  exists reply, after. split; [exact Lex | split; [exact Kept | split; [exact After |]]].
  change [InputMemory pid TokenizeWord] with ([] ++ ([InputMemory pid TokenizeWord] ++ [])) at 1.
  eapply input_path_append; [|eapply input_path_append; [exact Path |]].
  - apply InputSilent. apply input_c_steps_replace; [exact Map | apply reader_token_reaches_increment].
  - apply InputSilent. apply input_c_steps_replace; [exact Map |].
    unfold reader_token_head, reader_increment_cont. rewrite (proj1 reader_token_control_generated) at 1.
    eapply next; [apply ClightLocal.step_skip_loop2 | apply done].
Qed.

(* Join the spent prefix, trailing whitespace and remaining capacity into
   one allocation. The next getline needs ownership of the original block,
   even though strtok_r may have changed the bytes of the previous line. *)
Theorem reader_exhausted_line ge w log pid p f state ids k ve te jm line a i walked rest ctx ds R :
  ProcessCore.mapping w = None -> PTree.get _word te = Some nullval -> PTree.get _error te = Some nullval ->
  Zlength line + 1 <= id_size a < Ptrofs.modulus -> ConfigReadTokenLoop.line_cursor line i walked rest -> token_call rest NoToken ->
  tokenizer_after rest (line_address a i) ctx ds NoToken (line_span a 0 i * line_slack line a * R)%logic (m_phi jm) ->
  walked = Input.lex [] line /\
  (allocation_at a * (context_at ctx (continuation rest (line_address a i) NoToken) * delimiters_at ds * R))%logic (m_phi jm) /\
  input_path ge pid (replace_input_life w log pid p f state ids (reader_token_head k ve te (m_dry jm))) []
    (replace_input_life w log pid p f state ids (reader_loop_state k ve te (m_dry jm))).
Proof.
  intros Map Word Error Fits (Index & Extent & Nul & Lex) NoWord Owned.
  split.
  { apply token_call_lex in NoWord. rewrite NoWord, app_nil_r in Lex. symmetry; exact Lex. }
  split.
  - eapply WritevMemory.use_derives; [|exact Owned]. unfold tokenizer_after. cbn [token_storage].
    sep_apply (text_forget rest (line_address a i)).
    rewrite <- (line_cursor_closed line a i (Zlength rest) Index (Zlength_nonneg rest) Extent Fits).
    cancel.
  - apply InputSilent. eapply input_c_steps_append; apply input_c_steps_replace; [exact Map | |exact Map |].
    + exact (reader_token_guard ge k ve te (m_dry jm) nullval false Word (or_introl (conj eq_refl eq_refl))).
    + now apply reader_token_line_done.
Qed.

Definition reader_commit_arm := match reader_after_word_copy with
  | Ssequence _ (Sifthenelse _ commit _) => commit
  | _ => Sskip
  end.

Lemma reader_commit_test_generated :
  reader_after_word_copy = Ssequence increment_count (Sifthenelse count_expr reader_commit_arm Sskip).
Proof. reflexivity. Qed.

Definition reader_after_count_test n width := if Z.eqb (n + 1) width then reader_commit_arm else Sskip.

Theorem reader_selects_commit ge code ve k te m n width :
  0 <= n < width -> width <= 6 ->
  PTree.get _count te = Some (size_word n) -> PTree.get _expected te = Some (size_word width) ->
  ordinary_steps ge (Clight.State code reader_after_word_copy k ve te m)
    (Clight.State code (reader_after_count_test n width) k ve (advanced_count_temps te n) m).
Proof.
  intros Index Width Count Expected. rewrite reader_commit_test_generated.
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
  - apply reader_advances_saved_count, Count.
  - eapply next; [|apply done]. unfold reader_after_count_test, count_expr.
    eapply ClightLocal.step_ifthenelse with (b := Z.eqb (n + 1) width) (v1 := Val.of_bool (Z.eqb (n + 1) width)).
    + eapply eval_Ebinop with (v1 := size_word (n + 1)) (v2 := size_word width).
      * apply eval_Etempvar. unfold advanced_count_temps. rewrite PTree.gso by discriminate. apply PTree.gss.
      * apply eval_Etempvar. unfold advanced_count_temps. now rewrite !PTree.gso by discriminate.
      * change (Some (Val.of_bool (Int64.eq (Int64.repr (n + 1)) (Int64.repr width))) =
          Some (Val.of_bool (Z.eqb (n + 1) width))).
        now rewrite native_count_test by lia.
    + destruct (Z.eqb (n + 1) width); reflexivity.
Qed.

(* When fields of a record are already present, the generated opening
   guard must skip the keyword call and preserve the previous width. *)
Theorem reader_outstanding_record_reaches_copy ge k ve te m n :
  0 < n < 6 -> PTree.get _count te = Some (size_word n) ->
  ordinary_steps ge (Clight.State linked_reader reader_word_block (reader_token_cont k) ve te m)
    (Clight.State linked_reader (copy_fragment linked_copy_label reader_after_word_copy) (reader_token_cont k) ve te m).
Proof.
  intros Bounds Count. rewrite reader_word_copy_generated at 1.
  eapply next; [apply ClightLocal.step_seq |]. eapply next.
  - match goal with |- ClightLocal.ordinary_step _ (Clight.State _ ?opening _ _ _ _) _ =>
      replace opening with (ProgramLink.rename_stmt config_global ConfigReadOpen.open_record) by reflexivity
    end.
    unfold ConfigReadOpen.open_record. cbn [ProgramLink.rename_stmt ProgramLink.rename_expr].
    eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse).
    + eapply eval_Ebinop with (v1 := size_word n) (v2 := Vint Int.zero).
      * now apply eval_Etempvar.
      * constructor.
      * change (Some (Val.of_bool (Int64.eq (Int64.repr n) Int64.zero)) = Some Vfalse).
        unfold Int64.eq. rewrite Int64.unsigned_repr by rep_lia. change (Int64.unsigned Int64.zero) with 0.
        destruct (zeq n 0); [lia | reflexivity].
    + reflexivity.
  - eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Theorem cstring_pointer_test jm sh text address R :
  readable_share sh -> (cstring sh text address * R)%logic (m_phi jm) -> pointer_test (m_dry jm) address true.
Proof.
  intros Read Owned. pose proof (ConfigLibc.owned_cstring_load jm sh address text R Read Owned) as Valid.
  destruct address; cbn [ConfigLibc.dry_cstring] in Valid; try contradiction.
  right. do 2 eexists. split; [reflexivity | split; [reflexivity |]].
  apply weak_valid_pointer_dry. eapply WritevMemory.use_derives; [|exact Owned].
  apply valid_pointer_weak', sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity, Read.
Qed.
