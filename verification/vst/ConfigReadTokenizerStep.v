From Coq Require Import Relations.Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_base.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigGetline ConfigGetlineCall ConfigLex
  ConfigTokenizer ConfigTokenMemory ConfigScan ConfigReadEndStep ConfigReadScanStep ConfigReadCheckedStep ConfigReadOuter
  ConfigReadIO ConfigGetlineBuffer ConfigHeapCalls ProcessCore
  ProcessDiagnostics ProcessInput ProgramLink.
From SemFlow Require ClightLocal ConfigLibc ConfigNumber ConfigWords WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition tokenizer_external : Clight.fundef := Ctypes.External (EF_external "strtok_r"%string
  (mksignature [AST.Xptr; AST.Xptr; AST.Xptr] AST.Xptr cc_default))
  [uchar_ptr; uchar_ptr; tptr uchar_ptr] uchar_ptr cc_default.
Definition tokenizer_rename symbols id := if Pos.eqb id _whitespace then symbols else id.
Definition tokenizer_fragment (first : bool) ws := rename_stmt (tokenizer_rename ws) (if first then first_word else next_word).

Definition tokenizer_tail ws token_loop check := Ssequence (Ssequence (tokenizer_fragment true ws) token_loop) check.

Theorem linked_reader_tokenizer :
  match linked with
  | Some program =>
      (match PTree.get _config_read (prog_defmap program) with
       | Some (Gfun (Ctypes.Internal code)) =>
           tokenizer_sites (fn_body code) =
             [tokenizer_fragment true (config_global _whitespace); tokenizer_fragment false (config_global _whitespace)] /\
           exists token_loop check,
             first_reader_loop (fn_body code) = Sloop
               (Ssequence Sskip (Ssequence getline_fragment
                 (Ssequence (checked_length_guard (end_handler config_global))
                   (scan_fragment (config_global ___stringlit_19)
                     (tokenizer_tail (config_global _whitespace) token_loop check))))) Sskip
       | _ => False
       end) /\
      PTree.get _strtok_r (prog_defmap program) = Some (Gfun tokenizer_external) /\
      PTree.get (config_global _whitespace) (prog_defmap program) = Some (Gvar v_whitespace)
  | None => False
  end.
Proof. vm_compute. repeat split. do 2 eexists. reflexivity. Qed.

Definition token_return_tmp (first : bool) := if first then _t'6 else _t'7.
Definition token_argument (first : bool) := if first then Etempvar _t'20 uchar_ptr else Ecast (Econst_int Int.zero tint) (tptr tvoid).
Definition assign_word first := Sset _word (Etempvar (token_return_tmp first) uchar_ptr).
Definition token_call_temps (first : bool) p te : Clight.temp_env := if first then PTree.set _t'20 p te else te.
Definition token_call_cont first code ve te p k :=
  Clight.Kcall (Some (token_return_tmp first)) code ve (token_call_temps first p te)
    (Clight.Kseq (assign_word first) k).
Definition token_return_temps first p reply te :=
  let value := returned_word p reply in
  PTree.set _word value (PTree.set (token_return_tmp first) value (token_call_temps first p te)).

Theorem reader_tokenizer_reaches_call (ge : Clight.genv) first code ve te k m p lb ws wb cb fn :
  isptr p ->
  (first = true -> PTree.get _line ve = Some (lb, uchar_ptr) /\
    Mem.loadv Mptr m (Vptr lb Ptrofs.zero) = Some p) ->
  PTree.get _context ve = Some (cb, uchar_ptr) ->
  PTree.get ws ve = None -> Genv.find_symbol ge ws = Some wb ->
  PTree.get _strtok_r ve = None -> Genv.find_symbol ge _strtok_r = Some fn ->
  Genv.find_funct_ptr ge fn = Some tokenizer_external ->
  ordinary_steps ge (Clight.State code (tokenizer_fragment first ws) k ve te m)
    (strtok_request (if first then p else nullval) (Vptr wb Ptrofs.zero) (Vptr cb Ptrofs.zero)
      (token_call_cont first code ve te p k) m).
Proof.
  intros Ptr Line Context Delim Whitespace Shadow Symbol Function.
  assert (Call : ClightLocal.ordinary_step ge
    (Clight.State code (rename_stmt (tokenizer_rename ws) (tok_call (token_return_tmp first) (token_argument first)))
      (Clight.Kseq (assign_word first) k) ve (token_call_temps first p te) m)
    (strtok_request (if first then p else nullval) (Vptr wb Ptrofs.zero) (Vptr cb Ptrofs.zero)
      (token_call_cont first code ve te p k) m)).
  { unfold token_call_cont, strtok_request, syscall.
    cbn [tok_call rename_stmt rename_expr tokenizer_rename Pos.eqb].
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
    - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference].
    - eapply eval_Econs with (v1 := if first then p else nullval).
      + destruct first; cbn [token_call_temps token_argument rename_expr].
        * apply eval_Etempvar, PTree.gss.
        * eapply eval_Ecast with (v1 := Vint Int.zero); [constructor | reflexivity].
      + destruct first, p; try contradiction; reflexivity.
      + eapply eval_Econs with (v1 := Vptr wb Ptrofs.zero).
        * eapply eval_Elvalue with (loc := wb) (ofs := Ptrofs.zero) (bf := Full);
            [now apply eval_Evar_global | now apply deref_loc_reference].
        * reflexivity.
        * eapply eval_Econs with (v1 := Vptr cb Ptrofs.zero).
          -- apply eval_Eaddrof. now apply eval_Evar_local.
          -- reflexivity.
          -- constructor.
    - now cbn [Genv.find_funct]. }
  destruct first; unfold tokenizer_fragment.
  - destruct (Line eq_refl) as [Bound Load].
    eapply next; [apply ClightLocal.step_seq |].
    eapply next; [apply ClightLocal.step_seq |].
    eapply next; [eapply load_line_pointer; eassumption |].
    eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [exact Call |apply done].
  - eapply next; [apply ClightLocal.step_seq |].
    eapply next; [exact Call |apply done].
Qed.

Lemma token_return_assigns_word ge first code ve te k m p reply :
  ordinary_steps ge (Clight.Returnstate (returned_word p reply) (token_call_cont first code ve te p k) m)
    (Clight.State code Sskip k ve (token_return_temps first p reply te) m).
Proof.
  unfold token_call_cont, token_return_temps, assign_word.
  eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|apply done]. apply ClightLocal.step_set, eval_Etempvar, PTree.gss.
Qed.

Local Lemma storev_keeps_heap_blocks ch m dst value m' ids :
  Mem.storev ch m dst value = Some m' ->
  ConfigLibc.live_id_blocks ids m -> ConfigLibc.live_id_blocks ids m'.
Proof.
  destruct dst; try discriminate. intros Stored Live.
  eapply Forall_impl; [|exact Live]. intros a Valid. eapply Mem.store_valid_block_1; eassumption.
Qed.

Local Lemma strtok_keeps_heap_blocks (first : bool) p ws ctx kont m result k m' ids :
  strtok_call (strtok_request (if first then p else nullval) ws ctx kont m) (Clight.Returnstate result k m') ->
  ConfigLibc.live_id_blocks ids m -> ConfigLibc.live_id_blocks ids m'.
Proof.
  intros Call Live. inversion Call; subst.
  eapply storev_keeps_heap_blocks; [eassumption |].
  match goal with H : delimiter_write m _ ?reply = _ |- _ => destruct reply; cbn [delimiter_write] in H end.
  all: first [match goal with H : Some _ = Some _ |- _ => inversion H; subst; exact Live end
             | eapply storev_keeps_heap_blocks; eassumption].
Qed.

Theorem tokenizer_reply_preserves_heap jm first rest p ctx old delims R k ids returned :
  (first = false -> old = p) -> heap_matches ids jm -> tokenizer_frame rest p ctx old delims R (m_phi jm) ->
  strtok_call (strtok_request (if first then p else nullval) delims ctx k (m_dry jm)) returned ->
  exists reply after, token_call rest reply /\
    returned = Clight.Returnstate (returned_word p reply) k (m_dry after) /\
    heap_matches ids after /\ tokenizer_after rest p ctx delims reply R (m_phi after).
Proof.
  intros Saved Heap Owned Call.
  destruct (strtok_call_realizes_contract jm first rest p ctx old delims R k returned Saved Owned Call)
    as (reply & after & Token & Return & Ghost & Post).
  exists reply, after. split; [exact Token|]. split; [exact Return|]. split; [|exact Post].
  destruct Heap as (Head & Live & Distinct). unfold heap_matches. rewrite Ghost.
  split; [exact Head|]. split; [|exact Distinct]. rewrite Return in Call.
  eapply strtok_keeps_heap_blocks; eassumption.
Qed.

(* The same transition preserves the caller's heap ledger and transfers
   ownership of the token, delimiters and residual line to Floyd. *)
Theorem reader_tokenizer_scheduled (ge : Clight.genv) (first : bool) code ve te k jm p old lb ws wb cb fn rest R ids
    w log pid pr f state :
  let delims := Vptr wb Ptrofs.zero in let ctx := Vptr cb Ptrofs.zero in
  let pending := strtok_request (if first then p else nullval) delims ctx
    (token_call_cont first code ve te p k) (m_dry jm) in
  mapping w = None -> isptr p ->
  (first = true -> PTree.get _line ve = Some (lb, uchar_ptr) /\
    Mem.loadv Mptr (m_dry jm) (Vptr lb Ptrofs.zero) = Some p) ->
  PTree.get _context ve = Some (cb, uchar_ptr) ->
  PTree.get ws ve = None -> Genv.find_symbol ge ws = Some wb ->
  PTree.get _strtok_r ve = None -> Genv.find_symbol ge _strtok_r = Some fn ->
  Genv.find_funct_ptr ge fn = Some tokenizer_external ->
  (first = false -> old = p) -> heap_matches ids jm -> tokenizer_frame rest p ctx old delims R (m_phi jm) ->
  (exists returned, strtok_call pending returned) /\
  forall returned, strtok_call pending returned ->
    exists reply jm', token_call rest reply /\
      heap_matches ids jm' /\ tokenizer_after rest p ctx delims reply R (m_phi jm') /\
      input_path ge pid
        (replace_input_life w log pid pr f state ids (Clight.State code (tokenizer_fragment first ws) k ve te (m_dry jm)))
        [InputMemory pid TokenizeWord]
        (replace_input_life w log pid pr f state ids (Clight.State code Sskip k ve (token_return_temps first p reply te) (m_dry jm'))).
Proof.
  cbn zeta. intros Map Ptr Line Context Delim Whitespace Shadow Symbol Function Saved Heap Owned.
  split; [now apply (strtok_enabled jm first rest p _ old _ R) |].
  intros returned Call.
  destruct (tokenizer_reply_preserves_heap jm first rest p _ old _ R _ ids returned Saved Heap Owned Call)
    as (reply & jm' & Token & Return & Kept & Post).
  exists reply, jm'. split; [exact Token |]. split; [exact Kept |].
  split; [exact Post |].
  eapply InputEmit with (resumed := replace_input_life w log pid pr f state ids returned).
  - apply input_c_steps_replace; [exact Map |].
    eapply reader_tokenizer_reaches_call; eassumption.
  - apply input_memory_call_schedule; [exact Map | exact Call | reflexivity].
  - apply InputSilent. apply input_c_steps_replace; [exact Map |].
    rewrite Return. apply token_return_assigns_word.
Qed.

Definition first_word_caller pr cell cap f slot a state current other line R :=
  (line_slack line a * heap_ids (line_heap (LiveBuffer a) other) * line_cells cell cap (LiveBuffer a) *
    ConfigNumber.errno_at (errno_cell pr) current * input_stream_at slot f state * R)%logic.

Lemma first_word_owns_input jm pr cell cap f slot a state current other line old ctx delims R :
  ~ In nul line ->
  getline_return_frame pr cell cap f slot (LiveBuffer a) state current other (Some line)
    (context_at ctx old * delimiters_at delims * R)%logic (m_phi jm) ->
  tokenizer_frame line (id_pointer a) ctx old delims
    (first_word_caller pr cell cap f slot a state current other line R) (m_phi jm).
Proof.
  intros NoNul Owned. eapply WritevMemory.use_derives; [|exact Owned].
  unfold getline_return_frame, tokenizer_frame, first_word_caller. cbn [getline_buffer_at].
  rewrite getline_payload_for_tokenizer by exact NoNul. cancel.
Qed.

(* The successful scan reaches the exact sequence containing the first
   tokenizer call. Use the same getline allocation and context cell. *)
Theorem reader_first_word_after_scan (ge : Clight.genv) code ve te k jm w log pid pr f state number label
    lb a cap slot current other line old ws wb cb fn token_loop check R start events :
  let ptr := id_pointer a in let cell := Vptr lb Ptrofs.zero in
  let ds := Vptr wb Ptrofs.zero in let ctx := Vptr cb Ptrofs.zero in
  let bs := ConfigNumber.token_bytes line in let temps := scan_result_temps number ptr bs te in
  let kont := Clight.Kseq token_loop (Clight.Kseq check k) in
  let finish := first_word_caller pr cell cap f slot a state current other line R in
  mapping w = None -> first_zero bs = None ->
  input_path ge pid start events (replace_input_life w log pid pr f state (line_heap (LiveBuffer a) other)
    (after_scan code k ve te (m_dry jm) label (tokenizer_tail ws token_loop check) number ptr bs)) ->
  PTree.get _line ve = Some (lb, uchar_ptr) -> PTree.get _context ve = Some (cb, uchar_ptr) ->
  PTree.get ws ve = None -> Genv.find_symbol ge ws = Some wb ->
  PTree.get _strtok_r ve = None -> Genv.find_symbol ge _strtok_r = Some fn ->
  Genv.find_funct_ptr ge fn = Some tokenizer_external ->
  heap_matches (line_heap (LiveBuffer a) other) jm ->
  getline_return_frame pr cell cap f slot (LiveBuffer a) state current other (Some line)
    (context_at ctx old * delimiters_at ds * R)%logic (m_phi jm) ->
  exists reply jm', token_call line reply /\
    heap_matches (line_heap (LiveBuffer a) other) jm' /\
    tokenizer_after line ptr ctx ds reply finish (m_phi jm') /\
    input_path ge pid start (events ++ [InputMemory pid TokenizeWord])
      (replace_input_life w log pid pr f state (line_heap (LiveBuffer a) other)
        (Clight.State code token_loop (Clight.Kseq check k) ve
          (token_return_temps true ptr reply temps) (m_dry jm'))).
Proof.
  cbn zeta. intros Map Scan Prefix Bound Context Delim Whitespace Shadow Symbol Function Heap Owned.
  set (bs := ConfigNumber.token_bytes line) in *. set (ptr := id_pointer a) in *.
  set (cell := Vptr lb Ptrofs.zero) in *. set (ds := Vptr wb Ptrofs.zero) in *. set (ctx := Vptr cb Ptrofs.zero) in *.
  set (k' := Clight.Kseq token_loop (Clight.Kseq check k)).
  set (temps := scan_result_temps number ptr bs te) in *.
  assert (NoNul : ~ In nul line) by (unfold bs in Scan; now rewrite first_zero_absent, zero_in_line_bytes in Scan).
  assert (Ptr : isptr ptr) by (unfold ptr; destruct a; exact I).
  pose proof (getline_live_pointer _ _ _ _ _ _ _ _ _ _ _ _ Owned) as Load.
  pose proof (first_word_owns_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ NoNul Owned) as Frame.
  destruct (reader_tokenizer_scheduled ge true code ve temps k' jm ptr old lb ws wb cb fn line _ _
    w log pid pr f state Map Ptr (fun _ => conj Bound Load) Context Delim Whitespace Shadow Symbol Function
    ltac:(discriminate) Heap Frame) as ((returned & Call) & Resume).
  destruct (Resume returned Call) as (reply & jm' & Token & Kept & After & Path).
  exists reply, jm'. split; [exact Token |]. split; [exact Kept |]. split; [exact After |].
  unfold after_scan in Prefix. fold temps in Prefix. rewrite Scan in Prefix.
  eapply input_path_append; [exact Prefix |].
  eapply (input_path_append ge pid _ _ _ []); [|].
  - apply InputSilent. apply input_c_steps_replace; [exact Map |]. unfold tokenizer_tail.
    eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |apply done].
  - rewrite <- (app_nil_r [InputMemory pid TokenizeWord]) at 1.
    eapply input_path_append; [exact Path |].
    apply InputSilent. apply input_c_steps_replace; [exact Map |].
    eapply next; [apply ClightLocal.step_skip_seq |apply done].
Qed.
