From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Coqlib Maps Memdata.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigOwned ConfigHeapCalls ConfigReadStart ConfigReadStack
  ConfigGetline ConfigGetlineCall MainReadParser ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require ClightLocal ConfigLibc ConfigWords MainClight ProgramLink ScalarStore WritevMemory.
Import JuicyMemOps.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Definition parser_parameter_temps f cfg :=
  PTree.set _config cfg (PTree.set _input f (Clight.create_undef_temps (fn_temps linked_reader))).

Definition reader_allocated_cells lb fb cb xb :=
  (data_at_ Tsh uchar_ptr (Vptr lb Ptrofs.zero) *
   data_at_ Tsh field_array (Vptr fb Ptrofs.zero) *
   data_at_ Tsh tulong (Vptr cb Ptrofs.zero) *
   data_at_ Tsh uchar_ptr (Vptr xb Ptrofs.zero))%logic.

Local Lemma stack_cell_from_alloc jm jm' t b (R : mpred) :
  0 <= sizeof t < Ptrofs.modulus -> field_compatible t [] (Vptr b Ptrofs.zero) ->
  juicy_mem_alloc jm 0 (sizeof t) = (jm', b) -> R (m_phi jm) ->
  (R * data_at_ Tsh t (Vptr b Ptrofs.zero))%logic (m_phi jm').
Proof.
  intros Size Compatible Alloc Frame. rewrite <- memory_block_data_at_ by exact Compatible.
  eapply juicy_mem_alloc_block; eassumption.
Qed.

Local Ltac stack_compatible :=
  unfold field_compatible, size_compatible, align_compatible;
  repeat split; try reflexivity; try exact I;
  try (apply la_env_cs_sound; reflexivity);
  vm_compute; congruence.

Local Lemma stack_alloc_preserves_valid ge e m vars e' m' b :
  Clight.alloc_variables ge e m vars e' m' -> Mem.valid_block m b -> Mem.valid_block m' b.
Proof.
  intro Alloc. induction Alloc; [tauto |]. intro Valid. apply IHAlloc.
  eapply Mem.valid_block_alloc; eassumption.
Qed.

(* VST allocates the same blocks as Clight and exposes their full shares.
   These four slots are the ones consumed by reader_cleanup_returns. *)
Theorem reader_stack_enters (ge : Clight.genv) jm f cfg ids (R : mpred) :
  heap_matches ids jm -> R (m_phi jm) ->
  exists lb fb cb xb after,
    Clight.function_entry2 ge linked_reader [f; cfg] (m_dry jm) (reader_stack_env lb fb cb xb)
      (parser_parameter_temps f cfg) (m_dry after) /\
    (forall x, In x [lb; fb; cb; xb] -> ~ Mem.valid_block (m_dry jm) x /\ Mem.valid_block (m_dry after) x) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ (reader_allocated_cells lb fb cb xb * R)%logic (m_phi after).
Proof.
  intros (Head & Live & Distinct) Frame.
  destruct (juicy_mem_alloc jm 0 8) as (line & lb) eqn:Line.
  destruct (juicy_mem_alloc line 0 48) as (fields & fb) eqn:Fields.
  destruct (juicy_mem_alloc fields 0 8) as (capacity & cb) eqn:Cap.
  destruct (juicy_mem_alloc capacity 0 8) as (after & xb) eqn:Ctx.
  assert (Juicy : alloc_juicy_variables ge Clight.empty_env jm (fn_vars linked_reader) =
    (reader_stack_env lb fb cb xb, after)).
  { change (alloc_juicy_variables ge Clight.empty_env jm
      [(_line, uchar_ptr); (_fields, field_array); (_capacity, tulong); (_context, uchar_ptr)] = (reader_stack_env lb fb cb xb, after)).
    cbn [alloc_juicy_variables].
    change (@Ctypes.sizeof ge uchar_ptr) with 8. change (@Ctypes.sizeof ge field_array) with 48.
    change (@Ctypes.sizeof ge tulong) with 8. now rewrite Line, Fields, Cap, Ctx. }
  pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
  assert (Ghost : ghost_of (m_phi after) = ghost_of (m_phi jm)).
  { pose proof (alloc_juicy_variables_ghost (fn_vars linked_reader) ge Clight.empty_env jm) as G.
    now rewrite Juicy in G. }
  exists lb, fb, cb, xb, after. split.
  - constructor.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. intros x y [<- | [<- | []]] Member Same; subst y;
        repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
    + exact Dry.
    + reflexivity.
  - assert (L0 : Mem.alloc (m_dry jm) 0 8 = (m_dry line, lb)) by (symmetry; eapply juicy_mem_alloc_succeeds; exact Line).
    assert (L1 : Mem.alloc (m_dry line) 0 48 = (m_dry fields, fb)) by (symmetry; eapply juicy_mem_alloc_succeeds; exact Fields).
    assert (L2 : Mem.alloc (m_dry fields) 0 8 = (m_dry capacity, cb)) by (symmetry; eapply juicy_mem_alloc_succeeds; exact Cap).
    assert (L3 : Mem.alloc (m_dry capacity) 0 8 = (m_dry after, xb)) by (symmetry; eapply juicy_mem_alloc_succeeds; exact Ctx).
    split.
    { intros x [<-|[<-|[<-|[<-|[]]]]]; split.
      all: try (intro Old; match type of Old with Mem.valid_block _ ?b => eapply (Mem.fresh_block_alloc _ _ _ _ b); [eassumption|] end;
        repeat first [exact Old | eapply Mem.valid_block_alloc; [eassumption|]]).
      all: repeat first [eapply Mem.valid_new_block; eassumption | eapply Mem.valid_block_alloc; [eassumption|]]. }
    split; [eapply image_stack; exact Dry|]. split.
    + unfold heap_matches. rewrite Ghost. split; [exact Head | split; [|exact Distinct]].
      eapply Forall_impl; [|exact Live]. intros a Valid. eapply stack_alloc_preserves_valid; eassumption.
    + assert (L : (R * data_at_ Tsh uchar_ptr (Vptr lb Ptrofs.zero))%logic (m_phi line)).
      { eapply stack_cell_from_alloc; [vm_compute; split; congruence | |exact Line | exact Frame].
        stack_compatible. }
      assert (F : ((R * data_at_ Tsh uchar_ptr (Vptr lb Ptrofs.zero)) *
        data_at_ Tsh field_array (Vptr fb Ptrofs.zero))%logic (m_phi fields)).
      { eapply stack_cell_from_alloc; [vm_compute; split; congruence | |exact Fields | exact L].
        stack_compatible. }
      assert (C : (((R * data_at_ Tsh uchar_ptr (Vptr lb Ptrofs.zero)) *
        data_at_ Tsh field_array (Vptr fb Ptrofs.zero)) *
        data_at_ Tsh tulong (Vptr cb Ptrofs.zero))%logic (m_phi capacity)).
      { eapply stack_cell_from_alloc; [vm_compute; split; congruence | |exact Cap | exact F].
        stack_compatible. }
      pose proof (stack_cell_from_alloc capacity after uchar_ptr xb _
        ltac:(vm_compute; split; congruence) ltac:(stack_compatible) Ctx C) as X.
      eapply WritevMemory.use_derives; [|exact X]. unfold reader_allocated_cells. cancel.
Qed.

Fixpoint reader_loop_and_tail s := match s with
  | Ssequence (Sloop body inc) tail => (Sloop body inc, tail)
  | Ssequence _ rest => reader_loop_and_tail rest
  | _ => (Sskip, Sskip)
  end.

Definition reader_loop_site := reader_loop_and_tail (fn_body linked_reader).
Definition reader_initialized_temps te :=
  PTree.set _result (Vint Int.mone)
    (PTree.set _error nullval (PTree.set _has_config Vfalse
      (PTree.set _expected (Vlong Int64.zero) (PTree.set _count (Vlong Int64.zero)
        (PTree.set _start_line (Vlong Int64.zero) (PTree.set _line_no (Vlong Int64.zero) te)))))).

Definition reader_started lb fb cb xb :=
  (line_cells (Vptr lb Ptrofs.zero) (Vptr cb Ptrofs.zero) (NoBuffer Int64.zero) *
   data_at_ Tsh field_array (Vptr fb Ptrofs.zero) * data_at_ Tsh uchar_ptr (Vptr xb Ptrofs.zero))%logic.

Local Ltac ordinary rule := eapply Relation_Operators.rt1n_trans; [rule |].

Local Lemma reader_initializers_execute (ge : Clight.genv) lb fb cb xb te k m m1 m2 :
  let ve := reader_stack_env lb fb cb xb in
  Mem.storev Mptr m (Vptr lb Ptrofs.zero) nullval = Some m1 ->
  Mem.storev Mint64 m1 (Vptr cb Ptrofs.zero) (Vlong Int64.zero) = Some m2 ->
  ordinary_steps ge (Clight.State linked_reader (fn_body linked_reader) k ve te m)
    (Clight.State linked_reader (fst reader_loop_site) (Clight.Kseq (snd reader_loop_site) k) ve
      (reader_initialized_temps te) m2).
Proof.
  cbn zeta. intros Line Capacity.
  ordinary ltac:(apply ClightLocal.step_seq).
  ordinary ltac:(eapply ClightLocal.step_assign with (loc := lb) (ofs := Ptrofs.zero)
    (bf := Full) (v2 := nullval) (v := nullval);
    [apply eval_Evar_local; reflexivity
    |eapply eval_Ecast; [apply eval_Econst_int | reflexivity]
    |reflexivity | eapply assign_loc_value; [reflexivity | exact Line]]).
  ordinary ltac:(apply ClightLocal.step_skip_seq).
  ordinary ltac:(apply ClightLocal.step_seq).
  ordinary ltac:(eapply ClightLocal.step_assign with (loc := cb) (ofs := Ptrofs.zero)
    (bf := Full) (v2 := Vint Int.zero) (v := Vlong Int64.zero);
    [apply eval_Evar_local; reflexivity | apply eval_Econst_int
    |reflexivity | eapply assign_loc_value; [reflexivity | exact Capacity]]).
  ordinary ltac:(apply ClightLocal.step_skip_seq).
  do 7 (ordinary ltac:(apply ClightLocal.step_seq);
    ordinary ltac:(apply ClightLocal.step_set;
      first [eapply eval_Ecast | eapply eval_Eunop]; [apply eval_Econst_int | reflexivity]);
    ordinary ltac:(apply ClightLocal.step_skip_seq)).
  ordinary ltac:(apply ClightLocal.step_seq). apply Relation_Operators.rt1n_refl.
Qed.

Lemma reader_initializes_to_loop (ge : Clight.genv) lb fb cb xb te k jm ids R :
  let ve := reader_stack_env lb fb cb xb in
  heap_matches ids jm -> (reader_allocated_cells lb fb cb xb * R)%logic (m_phi jm) ->
  exists after,
    ordinary_steps ge (Clight.State linked_reader (fn_body linked_reader) k ve te (m_dry jm))
      (Clight.State linked_reader (fst reader_loop_site) (Clight.Kseq (snd reader_loop_site) k) ve
        (reader_initialized_temps te) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ (reader_started lb fb cb xb * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Heap Frame.
  set (line := Vptr lb Ptrofs.zero). set (cap := Vptr cb Ptrofs.zero).
  set (rest := (data_at_ Tsh field_array (Vptr fb Ptrofs.zero) * data_at_ Tsh uchar_ptr (Vptr xb Ptrofs.zero) * R)%logic).
  assert (L : (data_at_ Tsh uchar_ptr line * (data_at_ Tsh tulong cap * rest))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Frame]. unfold reader_allocated_cells, line, cap, rest. cancel. }
  destruct (ScalarStore.scalar_store jm uchar_ptr Mptr Vundef nullval line _ Vundef nullval
    eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) eq_refl eq_refl L) as (first & Line & G1 & F1).
  assert (C : (data_at_ Tsh tulong cap * (data_at Tsh uchar_ptr nullval line * rest))%logic (m_phi first)).
  { eapply WritevMemory.use_derives; [|exact F1]. cancel. }
  destruct (ScalarStore.scalar_store first tulong Mint64 Vundef (Vlong Int64.zero) cap _ Vundef (Vlong Int64.zero)
    eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I eq_refl C) as (after & Cap & G2 & F2).
  exists after. split; [eapply reader_initializers_execute; eassumption |]. split.
  { eapply image_join.
    - eapply image_scalar_store with (a:=lb) (ch:=Mptr); [exact Line|constructor].
    - eapply image_scalar_store with (a:=cb) (ch:=Mint64); [exact Cap|constructor]. }
  split.
  - destruct Heap as (Oracle & Live & Distinct). unfold heap_matches. rewrite G2, G1.
    split; [exact Oracle | split; [|exact Distinct]]. unfold ConfigLibc.live_id_blocks, Mem.valid_block in *.
    change (Mem.store Mptr (m_dry jm) lb (Ptrofs.unsigned Ptrofs.zero) nullval = Some (m_dry first)) in Line.
    change (Mem.store Mint64 (m_dry first) cb (Ptrofs.unsigned Ptrofs.zero) (Vlong Int64.zero) = Some (m_dry after)) in Cap.
    rewrite (Mem.nextblock_store _ _ _ _ _ _ Cap), (Mem.nextblock_store _ _ _ _ _ _ Line). exact Live.
  - eapply WritevMemory.use_derives; [|exact F2].
    unfold reader_started, line_cells, buffer_pointer, buffer_capacity, rest, line, cap. cancel.
Qed.

(* The allocated stack is private and does not change the process's libc
   allocation ledger. All caller-owned objects stay in the same frame. *)
Theorem linked_read_input_starts_reader program w log pid p caller_te caller_k jm f cfg state ids (R : mpred) :
  let ge := Clight.globalenv program in
  let k := parser_cont caller_te caller_k in
  ProgramLink.linked = Some program -> mapping w = None ->
  isptr f -> isptr cfg -> PTree.get MainClight._input caller_te = Some f -> PTree.get MainClight._config caller_te = Some cfg ->
  PTree.get MainClight._t'4 caller_te = Some (Vint Int.zero) -> heap_matches ids jm -> R (m_phi jm) ->
  exists lb fb cb xb after,
    let te := reader_initialized_temps (parser_parameter_temps f cfg) in
    input_path ge pid
      (replace_input_life w log pid p f state ids (Clight.State linked_reader_caller
        (fst (after_stat linked_reader_caller)) (after_parser caller_k) caller_env caller_te (m_dry jm))) []
      (replace_input_life w log pid p f state ids
        (Clight.State linked_reader (fst reader_loop_site) (Clight.Kseq (snd reader_loop_site) k)
          (reader_stack_env lb fb cb xb) te (m_dry after))) /\
    heap_matches ids after /\ (reader_started lb fb cb xb * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Link Map Stream Config Input Arg Stat Heap Frame.
  pose proof (linked_read_input_enters_parser program w log pid p caller_te caller_k (m_dry jm) f cfg state ids Link Map Stream Config Input Arg Stat) as Call.
  destruct (reader_stack_enters (Clight.globalenv program) jm f cfg ids R Heap Frame)
    as (lb & fb & cb & xb & allocated & Enter & _ & _ & AllocHeap & AllocFrame).
  destruct (reader_initializes_to_loop (Clight.globalenv program) lb fb cb xb (parser_parameter_temps f cfg)
    (parser_cont caller_te caller_k) allocated ids R AllocHeap AllocFrame) as (after & Init & _ & FinalHeap & FinalFrame).
  exists lb, fb, cb, xb, after. split; [|auto].
  change (@nil InputEvent) with (@nil InputEvent ++ @nil InputEvent).
  eapply input_path_append; [exact Call |]. apply InputSilent, input_c_steps_replace; [exact Map |].
  unfold parser_callstate. ordinary ltac:(apply ClightLocal.step_internal_function; exact Enter). exact Init.
Qed.
