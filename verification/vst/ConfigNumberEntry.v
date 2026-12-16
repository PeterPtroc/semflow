From Coq Require Import Relation_Operators Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Globalenvs Maps Memdata.
From SemFlow Require Import ConfigClight ConfigReadStart ConfigNumber ConfigNumberMemory ConfigHeapCalls
  ConfigReadEndStep ConfigReadReportIO ProcessCore ProcessDiagnostics ProcessInput ProductionConfigImage ScalarStore.
From SemFlow Require ClightLocal ConfigLibc ConfigReadAdvance MainReadParser ProgramLink WritevMemory.

Import JuicyMemOps.

Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition linked_number := ProgramLink.rename_func config_global f_number.
Definition number_env end_block := PTree.set _end (end_block, uchar_ptr) Clight.empty_env.
Definition number_temps text lo hi out := PTree.set _out out (PTree.set _max (Vint hi)
  (PTree.set _min (Vint lo) (PTree.set _text text (Clight.create_undef_temps (fn_temps linked_number))))).
Definition errno_signature := mksignature [] AST.Xptr cc_default.
Definition number_errno_external : Clight.fundef :=
  Ctypes.External (EF_external "__errno_location"%string errno_signature) [] (tptr tint) cc_default.
Definition number_errno_stmt dst := Scall (Some dst) (Evar ___errno_location (Tfunction [] (tptr tint) cc_default)) [].
Definition clear_errno_stmt := Sassign (Ederef (Etempvar _t'1 (tptr tint)) tint) (Econst_int Int.zero tint).
Definition read_decimal_stmt := Scall (Some _t'2) (Evar _strtol (Tfunction [uchar_ptr; tptr uchar_ptr; tint] tlong cc_default))
  [Etempvar _text uchar_ptr; Eaddrof (Evar _end uchar_ptr) (tptr uchar_ptr); Econst_int (Int.repr 10) tint].
Definition save_decimal_stmt := Sset _value (Etempvar _t'2 tlong).
Definition check_decimal_stmt := match fn_body linked_number with
  | Ssequence _ (Ssequence _ checks) => checks | _ => Sskip
  end.
Definition after_clear_errno := Ssequence (Ssequence read_decimal_stmt save_decimal_stmt) check_decimal_stmt.
Definition after_strtol k := Clight.Kseq save_decimal_stmt (Clight.Kseq check_decimal_stmt k).
Definition number_strtol_cont b text lo hi out ep k :=
  Clight.Kcall (Some _t'2) linked_number (number_env b) (PTree.set _t'1 ep (number_temps text lo hi out)) (after_strtol k).

Theorem number_prefix_generated : fn_body linked_number =
  Ssequence (Ssequence (number_errno_stmt _t'1) clear_errno_stmt) after_clear_errno.
Proof. reflexivity. Qed.

Definition linked_number_sites (program : Clight.program) :=
  PTree.get (config_global _number) (prog_defmap program) = Some (Gfun (Ctypes.Internal linked_number)) /\
  PTree.get ___errno_location (prog_defmap program) = Some (Gfun number_errno_external) /\
  PTree.get _strtol (prog_defmap program) = Some (Gfun strtol_external).

Theorem linked_number_definitions : match ProgramLink.linked with Some p => linked_number_sites p | None => False end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Local Lemma number_stack_entry (ge : Clight.genv) jm ids text lo hi out (R : mpred) :
  heap_matches ids jm -> R (m_phi jm) ->
  exists b after,
    Clight.function_entry2 ge linked_number [text; Vint lo; Vint hi; out] (m_dry jm) (number_env b)
      (number_temps text lo hi out) (m_dry after) /\ Mem.alloc (m_dry jm) 0 8 = (m_dry after,b) /\ heap_matches ids after /\
    (data_at_ Tsh uchar_ptr (Vptr b Ptrofs.zero) * R)%logic (m_phi after).
Proof.
  intros (Ledger & Live & Distinct) Owned.
  destruct (juicy_mem_alloc jm 0 8) as (after & b) eqn:Allocated.
  assert (Juicy : alloc_juicy_variables ge Clight.empty_env jm (fn_vars linked_number) = (number_env b, after)).
  { change (match juicy_mem_alloc jm 0 8 with (jm', a) => (number_env a, jm') end = (number_env b, after)).
    now rewrite Allocated. }
  pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
  assert (Ghost : ghost_of (m_phi after) = ghost_of (m_phi jm)).
  { pose proof (alloc_juicy_variables_ghost (fn_vars linked_number) ge Clight.empty_env jm) as G. now rewrite Juicy in G. }
  exists b, after. split.
  - apply Clight.function_entry2_intro.
    + repeat constructor. simpl. tauto.
    + apply ConfigReadAdvance.ids_distinct_norepet. vm_compute. reflexivity.
    + vm_compute. intros x y Params Temps Equal. subst y.
      repeat (destruct Params as [<- | Params];
        [repeat (destruct Temps as [Seen | Temps]; [discriminate Seen |]); contradiction |]).
      contradiction.
    + exact Dry.
    + reflexivity.
  - assert (Alloc : Mem.alloc (m_dry jm) 0 8 = (m_dry after, b)).
    { pose proof (f_equal (fun pair => (m_dry (fst pair), snd pair)) Allocated) as DryAlloc.
      change ((fst (Mem.alloc (m_dry jm) 0 8), snd (Mem.alloc (m_dry jm) 0 8)) = (m_dry after, b)) in DryAlloc.
      now rewrite <- surjective_pairing in DryAlloc. }
    split; [exact Alloc|].
    split.
    + unfold heap_matches. rewrite Ghost. refine (conj Ledger (conj _ Distinct)).
      eapply Forall_impl; [|exact Live]. intros a Valid. eapply Mem.valid_block_alloc; eassumption.
    + assert (After : (R * data_at_ Tsh uchar_ptr (Vptr b Ptrofs.zero))%logic (m_phi after)).
      { rewrite <- memory_block_data_at_.
        - eapply juicy_mem_alloc_block; [exact Allocated | exact Owned | vm_compute; split; congruence].
        - unfold field_compatible, size_compatible, align_compatible. repeat split; try reflexivity; try exact I;
            try (apply la_env_cs_sound; reflexivity); vm_compute; congruence. }
      eapply WritevMemory.use_derives; [|exact After]. cancel.
Qed.

Local Lemma number_callable (ge : Clight.genv) ve te m sym ty b :
  PTree.get sym ve = None -> Genv.find_symbol ge sym = Some b -> access_mode ty = By_reference ->
  Clight.eval_expr ge ve te m (Evar sym ty) (Vptr b Ptrofs.zero).
Proof.
  intros Local Symbol Ref. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
    [now apply eval_Evar_global | now apply deref_loc_reference].
Qed.

(* Number's local paths use only ordinary Clight steps and the kernel
   resolution of its private errno pointer. Keep that boundary explicit. *)
Inductive errno_c_step (ge : Clight.genv) (ep : val) : Clight.state -> Clight.state -> Prop :=
| ErrnoOrdinary s t : ClightLocal.ordinary_step ge s t -> errno_c_step ge ep s t
| ErrnoResolve sg args ret cc k m :
    errno_c_step ge ep (syscall "__errno_location"%string sg args ret cc [] k m) (Clight.Returnstate ep k m).

Definition errno_c_steps ge ep := clos_refl_trans_1n _ (errno_c_step ge ep).

Lemma ordinary_steps_are_errno_steps ge ep s t :
  ordinary_steps ge s t -> errno_c_steps ge ep s t.
Proof.
  induction 1 as [s |s mid t Step Rest IH]; [apply done |].
  eapply next with (y := mid); [apply ErrnoOrdinary; exact Step | exact IH].
Qed.

Lemma errno_steps_are_report_steps ge pid p w s t :
  errno_c_steps ge (errno_cell p) s t -> report_c_steps ge pid p w s t.
Proof.
  induction 1 as [s | s mid t Step Rest IH]; [apply done |].
  eapply next; [|exact IH]. inversion Step; subst.
  - apply ReduceC; [eapply ClightLocal.ordinary_step_has_local_source |]; eassumption.
  - apply ReduceErrno.
Qed.

Local Ltac step_number rule := eapply next; [apply ErrnoOrdinary; rule |].

Local Lemma number_calls_strtol (ge : Clight.genv) ep lo hi out src b k jm m0 m1 loc cast :
  isptr src -> isptr ep ->
  Genv.find_symbol ge ___errno_location = Some loc -> Genv.find_funct_ptr ge loc = Some number_errno_external ->
  Genv.find_symbol ge _strtol = Some cast -> Genv.find_funct_ptr ge cast = Some strtol_external ->
  Clight.function_entry2 ge linked_number [src; Vint lo; Vint hi; out] jm (number_env b) (number_temps src lo hi out) m0 ->
  Mem.storev Mint32 m0 ep (Vint Int.zero) = Some m1 ->
  errno_c_steps ge ep (Clight.Callstate (Ctypes.Internal linked_number) [src; Vint lo; Vint hi; out] k jm)
    (strtol_request src (Vptr b Ptrofs.zero) (number_strtol_cont b src lo hi out ep k) m1).
Proof.
  intros Text Errno ErrSym ErrFn StrSym StrFn Entry Clear.
  step_number ltac:(eapply ClightLocal.step_internal_function; exact Entry).
  rewrite number_prefix_generated. step_number ltac:(apply ClightLocal.step_seq).
  step_number ltac:(apply ClightLocal.step_seq). unfold number_errno_stmt.
  step_number ltac:(eapply ClightLocal.step_call with (vf := Vptr loc Ptrofs.zero) (vargs := []);
    [reflexivity | apply number_callable; try reflexivity; exact ErrSym | apply eval_Enil | exact ErrFn | reflexivity]).
  eapply next; [apply ErrnoResolve|].
  step_number ltac:(apply ClightLocal.step_returnstate). step_number ltac:(apply ClightLocal.step_skip_seq).
  unfold clear_errno_stmt. destruct ep as [| | | | |eb ofs] eqn:Cell; try contradiction.
  step_number ltac:(eapply ClightLocal.step_assign with (loc := eb) (ofs := ofs) (bf := Full)
    (v2 := Vint Int.zero) (v := Vint Int.zero);
    [apply eval_Ederef, eval_Etempvar, PTree.gss | apply eval_Econst_int | reflexivity
     | eapply assign_loc_value; [reflexivity | exact Clear]]).
  step_number ltac:(apply ClightLocal.step_skip_seq). unfold after_clear_errno.
  step_number ltac:(apply ClightLocal.step_seq). step_number ltac:(apply ClightLocal.step_seq).
  unfold read_decimal_stmt, number_strtol_cont, after_strtol. eapply next; [|apply done]. apply ErrnoOrdinary.
  eapply ClightLocal.step_call with (vf := Vptr cast Ptrofs.zero); try reflexivity.
  - apply number_callable; try reflexivity; exact StrSym.
  - eapply eval_Econs with (v1 := src).
    + apply eval_Etempvar. unfold number_temps. now rewrite !PTree.gso, PTree.gss by discriminate.
    + destruct src; try contradiction; reflexivity.
    + eapply eval_Econs with (v1 := Vptr b Ptrofs.zero).
      * apply eval_Eaddrof. apply eval_Evar_local, PTree.gss.
      * reflexivity.
      * eapply eval_Econs; [apply eval_Econst_int | reflexivity | apply eval_Enil].
  - exact StrFn.
Qed.

(* The parsed number's first external call receives a private errno pointer;
   its second external call receives the lexer word and the actual stack cell. *)
Theorem linked_number_strtol_prefix program ep ids jm k src lo hi out sh token old R :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> isptr src -> heap_matches ids jm ->
  (cstring sh (token_bytes token) src * (errno_at ep old * R))%logic (m_phi jm) ->
  exists b after,
    errno_c_steps ge ep (Clight.Callstate (Ctypes.Internal linked_number) [src; Vint lo; Vint hi; out] k (m_dry jm))
      (strtol_request src (Vptr b Ptrofs.zero) (number_strtol_cont b src lo hi out ep k) (m_dry after)) /\
    ~ Mem.valid_block (m_dry jm) b /\ image_frame (m_dry jm) (m_dry after) /\
    heap_matches ids after /\ strtol_before sh src (Vptr b Ptrofs.zero) ep token R (m_phi after).
Proof.
  cbn zeta. intros Linked Text Heap Owned.
  pose proof linked_number_definitions as Sites. rewrite Linked in Sites. destruct Sites as (_ & Errno & Strtol).
  destruct (MainReadParser.defmap_callable _ _ _ Errno) as (eb & ErrSym & ErrFn).
  destruct (MainReadParser.defmap_callable _ _ _ Strtol) as (sb & StrSym & StrFn).
  destruct (number_stack_entry (Clight.globalenv program) _ _ src lo hi out _ Heap Owned) as (b & interim & Entry & Alloc & InterimHeap & Stack).
  set (Caller := (cstring sh (token_bytes token) src * (data_at_ Tsh uchar_ptr (Vptr b Ptrofs.zero) * R))%logic).
  assert (ErrnoCell : (errno_at ep old * Caller)%logic (m_phi interim)).
  { eapply WritevMemory.use_derives; [|exact Stack]. unfold Caller. cancel. }
  destruct (WritevMemory.errno_mapsto_storev interim ep old Int.zero Ews Caller writable_Ews ErrnoCell)
    as (after & Clear & Ghost & Cleared).
  assert (Ep : isptr ep).
  { destruct ErrnoCell as (part & frame & Joined & Cell & Kept).
    unfold errno_at in Cell. rewrite mapsto_isptr in Cell. exact (proj1 Cell). }
  exists b, after. split.
  - eapply number_calls_strtol; eassumption.
  - split; [exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc)|].
    split; [|split].
    + eapply image_join; [eapply image_allocate; exact Alloc|].
      destruct ep; try contradiction. eapply image_scalar_store; [exact Clear|constructor].
    + assert (Blocks : Mem.nextblock (m_dry after) = Mem.nextblock (m_dry interim)).
      { destruct ep as [| | | | |eblock eofs]; try solve [exact (False_rect _ Ep)].
        exact (Mem.nextblock_store _ _ _ _ _ _ Clear). }
      unfold heap_matches, ConfigLibc.live_id_blocks, Mem.valid_block in *. now rewrite Ghost, Blocks.
    + eapply WritevMemory.use_derives; [|exact Cleared]. unfold Caller, strtol_before, errno_at. cancel.
Qed.

Theorem linked_number_enters_strtol program w log pid p f stream ids jm k src lo hi out sh token old R :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  ProgramLink.linked = Some program -> mapping w = None -> isptr src -> heap_matches ids jm ->
  (cstring sh (token_bytes token) src * (errno_at ep old * R))%logic (m_phi jm) ->
  exists b after,
    input_path ge pid
      (replace_input_life w log pid p f stream ids (Clight.Callstate (Ctypes.Internal linked_number) [src; Vint lo; Vint hi; out] k (m_dry jm))) []
      (replace_input_life w log pid p f stream ids
        (strtol_request src (Vptr b Ptrofs.zero) (number_strtol_cont b src lo hi out ep k) (m_dry after))) /\
    heap_matches ids after /\ strtol_before sh src (Vptr b Ptrofs.zero) ep token R (m_phi after).
Proof.
  cbn zeta. intros Linked Map Text Heap Owned.
  destruct (linked_number_strtol_prefix program (errno_cell p) ids jm k src lo hi out sh token old R
    Linked Text Heap Owned)
    as (b & after & Steps & Fresh & Image & Heaps & Frame).
  exists b, after. split; [|now split].
  apply InputSilent. unfold replace_input_life.
  rewrite <- (replace_current_life w pid p (Running
      (Clight.Callstate (Ctypes.Internal linked_number) [src; Vint lo; Vint hi; out] k (m_dry jm)))
      (Running (strtol_request src (Vptr b Ptrofs.zero)
        (number_strtol_cont b src lo hi out (errno_cell p) k) (m_dry after)))).
  apply lift_diagnostic_c_steps.
  eapply report_c_steps_schedule with (reference_pr := p) (reference := w);
    [apply errno_steps_are_report_steps; exact Steps | reflexivity | exact Map | apply PTree.gss | reflexivity].
Qed.
