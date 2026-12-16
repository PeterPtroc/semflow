From Coq Require Import Relation_Operators Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Globalenvs Maps.
From SemFlow Require Import MainClight MainInput ProgramLink ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require Import ConfigOwned ConfigGetline ConfigHeap ConfigHeapCalls ConfigLineInput ConfigReadStart
  ConfigReadFields ConfigReadExit ConfigReadAssembly ConfigReadPrefix ConfigReadState ConfigReadCaller
  ConfigReadCleanup ConfigReadReleaseStep ConfigReadStack.
From SemFlow Require ClightLocal ConfigClight ConfigWords ConfigTask Input WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.
Local Transparent mpred Nveric Sveric.

Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition read_global := renamed_global MainClight.prog (ceiling units) 4%positive.
Definition linked_reader_caller := rename_func read_global f_read_input.
Definition linked_reader := rename_func
  (renamed_global ConfigClight.prog (ceiling units) 2%positive) ConfigClight.f_config_read.
Definition caller_env : Clight.env := PTree.empty _.

Definition parser_arguments := [tptr t_file; tptr t_config].
Definition parser_call := Scall (Some _t'2) (Evar _config_read (Tfunction parser_arguments tint cc_default))
  [Etempvar _input (tptr t_file); Etempvar _config (tptr t_config)].
Definition save_reader_result := Sset _result (Etempvar _t'2 tint).

Definition close_stream_call := Scall (Some _t'5) (Evar _fclose (Tfunction [tptr t_file] tint cc_default))
  [Etempvar _input (tptr t_file)].
Definition close_stream_external : Clight.fundef := Ctypes.External
  (EF_external "fclose"%string (mksignature [AST.Xptr] AST.Xint cc_default)) [tptr t_file] tint cc_default.

(* Extract the fstat guard and its successor from the linked read_input. *)
Definition after_stat code :=
  match fn_body code with
  | Ssequence _ (Ssequence _ (Ssequence _ (Ssequence (Ssequence _ test) rest))) => (test, rest)
  | _ => (Sskip, Sskip)
  end.
Definition close_parts :=
  match snd (after_stat linked_reader_caller) with
  | Ssequence (Ssequence _ test) ret => (test, ret)
  | _ => (Sskip, Sskip)
  end.
Definition after_parser k := Clight.Kseq (snd (after_stat linked_reader_caller)) k.
Definition parser_cont te k := Clight.Kcall (Some _t'2) linked_reader_caller caller_env te
  (Clight.Kseq save_reader_result (after_parser k)).
Definition parser_callstate f cfg te k m := Clight.Callstate (Ctypes.Internal linked_reader) [f; cfg] (parser_cont te k) m.
Definition after_close k := Clight.Kseq (fst close_parts) (Clight.Kseq (snd close_parts) k).
Definition parser_result te result := PTree.set _result (Vint result) (PTree.set _t'2 (Vint result) te).
Definition close_callstate f te k result m := Clight.Callstate close_stream_external [f]
  (Clight.Kcall (Some _t'5) linked_reader_caller caller_env (parser_result te result) (after_close k)) m.

Lemma linked_read_parser_sites :
  match linked with
  | Some program =>
      PTree.get (read_global _read_input) (prog_defmap program) = Some (Gfun (Ctypes.Internal linked_reader_caller)) /\
      PTree.get _config_read (prog_defmap program) = Some (Gfun (Ctypes.Internal linked_reader)) /\
      PTree.get _fclose (prog_defmap program) = Some (Gfun close_stream_external)
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Definition callable (ge : Clight.genv) symbol fd :=
  exists b, Genv.find_symbol ge symbol = Some b /\ Genv.find_funct_ptr ge b = Some fd.

Local Lemma eval_function (ge : Clight.genv) te m id t b :
  Genv.find_symbol ge id = Some b -> access_mode t = By_reference ->
  Clight.eval_expr ge caller_env te m (Evar id t) (Vptr b Ptrofs.zero).
Proof.
  intros Symbol Access. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_global; [apply PTree.gempty | exact Symbol].
  - now apply deref_loc_reference.
Qed.

Lemma read_input_enters_parser (ge : Clight.genv) te k m f cfg :
  callable ge _config_read (Ctypes.Internal linked_reader) ->
  isptr f -> isptr cfg -> PTree.get _input te = Some f -> PTree.get _config te = Some cfg ->
  PTree.get _t'4 te = Some (Vint Int.zero) ->
  ordinary_steps ge
    (Clight.State linked_reader_caller (fst (after_stat linked_reader_caller)) (after_parser k) caller_env te m)
    (parser_callstate f cfg te k m).
Proof.
  intros (b & Symbol & Function) Stream Object Input Config Stat.
  change (ordinary_steps ge (Clight.State linked_reader_caller
    (Sifthenelse (Ebinop Oeq (Etempvar _t'4 tint) (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) tint)
      (Scall None (Evar _perror (Tfunction [tptr tuchar] tvoid cc_default))
        [Evar (read_global ___stringlit_2) (tarray tuchar 11)])
      (Ssequence parser_call save_reader_result)) (after_parser k) caller_env te m) (parser_callstate f cfg te k m)).
  eapply next.
  { eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse); [|reflexivity].
    eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone).
    - now apply eval_Etempvar.
    - eapply eval_Eunop; [constructor | reflexivity].
    - reflexivity. }
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [|apply done].
  unfold parser_callstate, parser_call, parser_cont. eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero).
  - reflexivity.
  - now apply eval_function.
  - eapply eval_Econs with (v1 := f); [now apply eval_Etempvar | destruct f; try contradiction; reflexivity |].
    eapply eval_Econs with (v1 := cfg); [now apply eval_Etempvar | destruct cfg; try contradiction; reflexivity | constructor].
  - exact Function.
  - reflexivity.
Qed.

Lemma read_input_resumes_to_close (ge : Clight.genv) te k m f result :
  callable ge _fclose close_stream_external -> isptr f -> PTree.get _input te = Some f ->
  ordinary_steps ge (Clight.Returnstate (Vint result) (parser_cont te k) m)
    (close_callstate f te k result m).
Proof.
  intros (b & Symbol & Function) Stream Input.
  eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_set; apply eval_Etempvar, PTree.gss |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_seq |].
  change (ordinary_steps ge (Clight.State linked_reader_caller close_stream_call (after_close k)
    caller_env (parser_result te result) m) (close_callstate f te k result m)).
  eapply next; [|apply done]. unfold close_stream_call, close_callstate.
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero).
  - reflexivity.
  - now apply eval_function.
  - eapply eval_Econs with (v1 := f).
    + apply eval_Etempvar. unfold parser_result. now rewrite !PTree.gso by discriminate.
    + destruct f; try contradiction; reflexivity.
    + constructor.
  - exact Function.
  - reflexivity.
Qed.

Lemma defmap_callable (p : Clight.program) i fd :
  PTree.get i (prog_defmap p) = Some (Gfun fd) -> callable (Clight.globalenv p) i fd.
Proof.
  intro Found. apply Genv.find_def_symbol in Found. destruct Found as (b & Symbol & Def).
  exists b. split; [exact Symbol | now apply Genv.find_funct_ptr_iff].
Qed.

Theorem linked_read_input_enters_parser program w log pid p te k m f cfg state ids :
  linked = Some program -> mapping w = None ->
  isptr f -> isptr cfg -> PTree.get _input te = Some f -> PTree.get _config te = Some cfg ->
  PTree.get _t'4 te = Some (Vint Int.zero) ->
  input_path (Clight.globalenv program) pid
    (replace_input_life w log pid p f state ids
      (Clight.State linked_reader_caller (fst (after_stat linked_reader_caller)) (after_parser k) caller_env te m)) []
    (replace_input_life w log pid p f state ids (parser_callstate f cfg te k m)).
Proof.
  intros Linked Map Stream Object Input Config Stat.
  pose proof linked_read_parser_sites as Sites. rewrite Linked in Sites.
  apply InputSilent, input_c_steps_replace; [exact Map |].
  eapply read_input_enters_parser; try eassumption. apply defmap_callable, Sites.
Qed.

(* Preserve the parsed configuration and all caller resources through the
   release of the reader's temporary allocations and its Clight stack.
   The caller resumes with the parser's result and attempts fclose on the
   original stream for every parser outcome. *)
Theorem linked_read_input_parser_cleanup program w log pid p f cfg initial state phase saved reason gv
    caller_te caller_k reader_te reader_k jm fb lb cb xb slots buffer capv ctxv R :
  let ge := Clight.globalenv program in
  let ve := reader_stack_env lb fb cb xb in
  let result := stopped_result reason in
  let retained := (fold_right_sepcon (stopped_config cfg gv phase reason) * R)%logic in
  let fields := map storage saved in
  let ids := phase_ids phase in
  linked = Some program -> mapping w = None ->
  isptr f -> PTree.get _input caller_te = Some f -> PTree.get _config caller_te = Some cfg ->
  Clight.call_cont reader_k = parser_cont caller_te caller_k ->
  reader_exit_evidence gv initial state phase saved reason ->
  PTree.get ConfigClight._count reader_te = Some (size_word (Zlength fields)) ->
  PTree.get ConfigClight._result reader_te = Some (Vint result) ->
  Zlength (field_slots fields slots) = 6 -> Forall (fun a => 0 < id_size a) fields -> buffer_extent buffer ->
  heap_matches (((buffer_members buffer ++ []) ++ fields) ++ ids) jm ->
  reader_cleanup_frame fb (Vptr lb Ptrofs.zero) fields slots buffer [] ids
    (data_at Tsh tulong capv (Vptr cb Ptrofs.zero) * data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * retained)%logic (m_phi jm) ->
  exists events after,
    input_path ge pid
      (replace_input_life w log pid p f state (((buffer_members buffer ++ []) ++ fields) ++ ids)
        (Clight.State linked_reader reader_cleanup reader_k ve reader_te (m_dry jm))) events
      (replace_input_life w log pid p f state ids (close_callstate f caller_te caller_k result (m_dry after))) /\
    heap_matches ids after /\ (heap_ids ids * retained)%logic (m_phi after) /\
    (exists frame,
      (destroy_resources cfg (map ConfigTask.slot (phase_tasks phase)) *
       (ConfigTask.table_unused (phase_tasks phase) cfg * (frame * R)))%logic (m_phi after)) /\
    (result = Int.zero -> exists conf records, Input.valid_input (unread initial) conf records).
Proof.
  cbn zeta. intros Linked Map Stream Input Config Continuation Exit Count Result Slots Sizes Buffer Heap Frame.
  pose proof linked_read_parser_sites as Sites. rewrite Linked in Sites. destruct Sites as (_ & Parser & Close).
  pose proof linked_reader_cleanup as Cleanup. rewrite Linked in Cleanup.
  destruct Cleanup as (_ & Free).
  pose proof (defmap_callable _ _ _ Free) as (free_block & Symbol & Function).
  destruct (reader_cleanup_returns (Clight.globalenv program) linked_reader reader_te reader_k w log pid p f state
    jm fb lb cb xb free_block (map storage saved) slots buffer [] (phase_ids phase) capv ctxv
    (fold_right_sepcon (stopped_config cfg gv phase reason) * R)%logic (stopped_result reason)
    Map eq_refl Symbol Function Count Result Slots Sizes Buffer Heap Frame)
    as (events & after & Released & Consistent & Resources).
  rewrite Continuation in Released. cbn [app] in Released, Consistent, Resources.
  exists events, after. split.
  - rewrite <- (app_nil_r events). eapply input_path_append; [exact Released |].
    apply InputSilent, input_c_steps_replace; [exact Map |].
    apply read_input_resumes_to_close; [now apply defmap_callable | exact Stream | exact Input].
  - split; [exact Consistent | split; [exact Resources |]]. split.
    + destruct (stopped_parser_task_cells cfg gv phase reason) as (frame & Cells).
      exists frame. eapply WritevMemory.use_derives; [|exact Resources]. rewrite Cells.
      eapply VST.msl.seplog.derives_trans; [|eapply reader_exit_allows_config_destroy; exact Exit]. cancel.
    + intro Success. destruct (complete_reader_exit_is_valid _ _ _ _ _ _ Exit Success)
        as (conf & records & actors & entries & Phase & Saved & Valid & Exact).
      now exists conf, records.
Qed.
