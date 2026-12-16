From Coq Require Import Lia List Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Errors Globalenvs Maps.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigCompareMemory ConfigHeapCalls ConfigOwned ConfigReadEndStep ConfigReadStart ConfigRecordDispatchStep ConfigRecordNumberStep MainReadParser
  ProcessCore ProductionExecution ProductionReaderCompare ProductionReaderDelay ProductionReaderEntry.
From SemFlow Require ClightLocal ClightStackInit ConfigLibc ConfigReadEntryStep ConfigTask ConfigWords
  ProcessInput ProgramLink ProductionDiagnostics Protocol ScalarArray ScalarStore WritevMemory.

Import ListNotations JuicyMemOps.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition linked_task := ProgramLink.rename_func config_global f_parse_task.
Definition task_diagnostic why len :=
  Sreturn (Some (Evar (config_global (ConfigTask.rejection_literal why)) (tarray tuchar len))).
Definition task_count_expr := Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _task_count tulong.
Definition task_count_guard := Sifthenelse
  (Ebinop Cop.Oeq (Etempvar _t'22 tulong) (Econst_int (Int.repr 100) tint) tint)
  (task_diagnostic ConfigTask.TooMany 15) Sskip.
Definition task_limit := Ssequence (Sset _t'22 task_count_expr) task_count_guard.
Definition task_number_tail := match fn_body linked_task with Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Definition task_select_type n := Sset _type (Econst_int (Int.repr n) tint).
Definition task_compare_type temp res label := Ssequence (Sset temp (record_field_expr 2))
  (Scall (Some res) (Evar _strcmp (Tfunction [uchar_ptr; uchar_ptr] tint cc_default))
    [Etempvar temp uchar_ptr; Evar (config_global label) (tarray tuchar 2)]).
Definition task_type_test res yes no := Sifthenelse
  (Ebinop Cop.Oeq (Etempvar res tint) (Econst_int Int.zero tint) tint) yes no.
Definition task_type_b_test := task_type_test _t'1 (task_select_type 1) (task_diagnostic ConfigTask.BadType 18).
Definition task_type_b := Ssequence (task_compare_type _t'20 _t'1 ___stringlit_5) task_type_b_test.
Definition task_type_a_test := task_type_test _t'2 (task_select_type 0) task_type_b.
Definition task_type_a := Ssequence (task_compare_type _t'21 _t'2 ___stringlit_4) task_type_a_test.

Theorem task_control_generated : fn_body linked_task = Ssequence task_limit (Ssequence task_type_a task_number_tail).
Proof. reflexivity. Qed.

Definition task_env producer value := PTree.set _value (value, tint) (PTree.set _producer (producer, tint) Clight.empty_env).
Definition task_params cfg fb := PTree.set _fields (Vptr fb Ptrofs.zero)
  (PTree.set _config cfg (Clight.create_undef_temps (fn_temps linked_task))).
Definition task_cell b v := data_at Tsh tint v (Vptr b Ptrofs.zero).
Definition task_cells producer value p v := (task_cell producer p * task_cell value v)%logic.

Local Ltac task_int_fits :=
  unfold field_compatible, size_compatible, align_compatible;
  repeat split; try reflexivity; try exact I;
  try (apply la_env_cs_sound; reflexivity); vm_compute; congruence.

Theorem task_enters_limit (ge : Clight.genv) jm ids cfg fb k (R : mpred) :
  heap_matches ids jm -> R (m_phi jm) ->
  exists producer value after,
    ClightStackInit.ordinary_steps ge
      (Clight.Callstate (Ctypes.Internal linked_task) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm))
      (Clight.State linked_task task_limit (Clight.Kseq (Ssequence task_type_a task_number_tail) k)
        (task_env producer value) (task_params cfg fb) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ (task_cells producer value Vundef Vundef * R)%logic (m_phi after).
Proof.
  intros (Head & Live & Distinct) Frame.
  destruct (juicy_mem_alloc jm 0 4) as (first & producer) eqn:Producer.
  destruct (juicy_mem_alloc first 0 4) as (after & value) eqn:Value.
  assert (Juicy : alloc_juicy_variables ge Clight.empty_env jm (fn_vars linked_task) = (task_env producer value, after)).
  { change (alloc_juicy_variables ge Clight.empty_env jm [(_producer, tint); (_value, tint)] = (task_env producer value, after)).
    cbn [alloc_juicy_variables]. change (@Ctypes.sizeof ge tint) with 4. now rewrite Producer, Value. }
  pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
  pose proof (alloc_juicy_variables_ghost (fn_vars linked_task) ge Clight.empty_env jm) as Ghost.
  rewrite Juicy in Ghost. simpl in Ghost. exists producer, value, after. split.
  - eapply next; [apply ClightLocal.step_internal_function |].
    + constructor.
      * repeat constructor; cbn; intuition discriminate.
      * repeat constructor; cbn; intuition discriminate.
      * vm_compute. intros x y [<- | [<- | []]] Member Same; subst y;
          repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
      * exact Dry.
      * reflexivity.
    + rewrite task_control_generated. eapply next; [apply ClightLocal.step_seq | apply done].
  - split; [eapply image_stack; exact Dry|]. split.
    + unfold heap_matches. rewrite Ghost. split; [exact Head | split; [|exact Distinct]].
      eapply Forall_impl; [|exact Live]. intros a Valid. eapply ConfigReadEntryStep.stack_alloc_preserves_valid; eassumption.
    + pose proof (ConfigReadEntryStep.stack_cell_from_alloc jm first tint producer R
        ltac:(vm_compute; split; congruence) ltac:(task_int_fits) Producer Frame) as OwnProducer.
      pose proof (ConfigReadEntryStep.stack_cell_from_alloc first after tint value _
        ltac:(vm_compute; split; congruence) ltac:(task_int_fits) Value OwnProducer) as OwnValue.
      eapply WritevMemory.use_derives; [|exact OwnValue]. unfold task_cells, task_cell. cancel.
Qed.

Definition task_config_layout (ge : Clight.genv) :=
  match PTree.get _Config (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _task_count (co_members co) = OK (32, Full) /\
      Ctypes.field_offset ge _group_count (co_members co) = OK (4, Full)
  | None => False
  end.

Theorem linked_task_config_layout :
  match ProgramLink.linked with Some program => task_config_layout (Clight.globalenv program) | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Local Lemma task_struct_eval ge ve te m b ofs :
  PTree.get _config te = Some (Vptr b ofs) ->
  Clight.eval_expr ge ve te m (Ederef (Etempvar _config (tptr t_config)) t_config) (Vptr b ofs).
Proof.
  intro Has. eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full).
  - apply eval_Ederef. now apply eval_Etempvar.
  - apply deref_loc_copy. reflexivity.
Qed.

Definition task_type_k k := Clight.Kseq task_number_tail k.
Definition task_after_limit k ve te m (full : bool) :=
  if full then Clight.State linked_task (task_diagnostic ConfigTask.TooMany 15)
    (Clight.Kseq (Ssequence task_type_a task_number_tail) k) ve te m
  else Clight.State linked_task task_type_a (task_type_k k) ve te m.

Theorem task_load_owned_count jm b ofs n R :
  (task_count Tsh n (Vptr b ofs) * R)%logic (m_phi jm) ->
  Mem.loadv Mint64 (m_dry jm) (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word n).
Proof.
  intro Own.
  unfold task_count in Own.
  pose proof (WritevMemory.from_frame jm _ _ R (field_at_local_facts Tsh t_config [StructField _task_count] _ _) Own)
    as (part & rest & _ & [Compatible _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Own by exact Compatible.
  change (nested_field_type t_config [StructField _task_count]) with tulong in Own.
  change (nested_field_offset t_config [StructField _task_count]) with 32 in Own.
  exact (ScalarStore.load_owned_scalar jm tulong Mint64 _ _ R (size_word n)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Own).
Qed.

Theorem task_eval_count program ve te m b ofs n :
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) ->
  Mem.loadv Mint64 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word n) ->
  Clight.eval_expr (Clight.globalenv program) ve te m task_count_expr (size_word n).
Proof.
  intros Linked Config Load. set (ge := Clight.globalenv program) in *.
  pose proof linked_task_config_layout as Layout. rewrite Linked in Layout. fold ge in Layout.
  unfold task_config_layout in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  unfold task_count_expr. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 32)) (bf := Full).
  - eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 32); [now apply task_struct_eval | reflexivity | exact Composite | exact (proj1 Layout)].
  - eapply deref_loc_value with (chunk := Mint64); [reflexivity | exact Load].
Qed.

Theorem task_tests_count program ve te k jm b ofs n R :
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) -> 0 <= n <= 100 ->
  (task_count Tsh n (Vptr b ofs) * R)%logic (m_phi jm) ->
  ClightStackInit.ordinary_steps (Clight.globalenv program)
    (Clight.State linked_task task_limit (Clight.Kseq (Ssequence task_type_a task_number_tail) k) ve te (m_dry jm))
    (task_after_limit k ve (PTree.set _t'22 (size_word n) te) (m_dry jm) (Z.eqb n 100)).
Proof.
  intros Linked Config Range Own.
  unfold task_limit, task_count_guard. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := size_word n) |].
  { exact (task_eval_count program ve te (m_dry jm) b ofs n Linked Config (task_load_owned_count jm b ofs n R Own)). }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Z.eqb n 100) (v1 := Val.of_bool (Z.eqb n 100)).
    + eapply eval_Ebinop with (v1 := size_word n) (v2 := Vint (Int.repr 100)).
      * apply eval_Etempvar, PTree.gss.
      * constructor.
      * change (Some (Val.of_bool (Int64.eq (Int64.repr n) (Int64.repr 100))) = Some (Val.of_bool (Z.eqb n 100))).
        unfold Int64.eq. rewrite !Int64.unsigned_repr by rep_lia.
        destruct (zeq n 100) as [-> | Different]; [reflexivity |].
        apply Z.eqb_neq in Different. now rewrite Different.
    + destruct (Z.eqb n 100); reflexivity.
  - unfold task_after_limit, task_type_k. destruct (Z.eqb n 100); [apply done |].
    eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq | apply done].
Qed.

Definition task_type_label (lane : Protocol.Kind) :=
  match lane with Protocol.A => ___stringlit_4 | Protocol.B => ___stringlit_5 end.
Definition task_type_source lane := match lane with Protocol.A => task_type_a | Protocol.B => task_type_b end.
Definition task_type_temp lane := match lane with Protocol.A => _t'21 | Protocol.B => _t'20 end.
Definition task_type_result lane := match lane with Protocol.A => _t'2 | Protocol.B => _t'1 end.
Definition task_type_guard lane := match lane with Protocol.A => task_type_a_test | Protocol.B => task_type_b_test end.
Definition task_type_no lane := match lane with Protocol.A => task_type_b | Protocol.B => task_diagnostic ConfigTask.BadType 18 end.
Definition task_compare_k lane ve te k := Clight.Kcall (Some (task_type_result lane)) linked_task ve te
  (Clight.Kseq (task_type_guard lane) (task_type_k k)).
Definition task_compare_temps lane src r te := PTree.set (task_type_result lane) (Vint r) (PTree.set (task_type_temp lane) src te).
Definition task_passed_type lane te := PTree.set _type (ConfigTask.vord (ConfigTask.lane_index lane)) te.
Definition task_type_branch lane k ve te m (matches : bool) :=
  if matches then Clight.State linked_task task_number_tail k ve (task_passed_type lane te) m
  else Clight.State linked_task (task_type_no lane) (task_type_k k) ve te m.

Local Lemma task_type_source_generated lane :
  task_type_source lane = Ssequence (task_compare_type (task_type_temp lane) (task_type_result lane) (task_type_label lane))
    (task_type_guard lane).
Proof. destruct lane; reflexivity. Qed.

Local Lemma task_type_guard_generated lane :
  task_type_guard lane = task_type_test (task_type_result lane) (task_select_type (ConfigTask.lane_index lane)) (task_type_no lane).
Proof. destruct lane; reflexivity. Qed.

Local Lemma task_type_requests_compare program lane ve te k m src literal fb :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> isptr src -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  Mem.load Mptr m fb 16 = Some src -> PTree.get _strcmp ve = None ->
  PTree.get (config_global (task_type_label lane)) ve = None ->
  Genv.find_symbol ge (config_global (task_type_label lane)) = Some literal ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_task (task_type_source lane) (task_type_k k) ve te m)
    (strcmp_request src (Vptr literal Ptrofs.zero) (task_compare_k lane ve (PTree.set (task_type_temp lane) src te) k) m).
Proof.
  cbn zeta. intros Linked Ptr Fields Load Shadow LiteralLocal Literal. set (ge := Clight.globalenv program) in *.
  assert (Site : PTree.get _strcmp (prog_defmap program) = Some (Gfun strcmp_external)).
  { assert (Check : match ProgramLink.linked with Some p => PTree.get _strcmp (prog_defmap p) = Some (Gfun strcmp_external)
       | None => False end) by (vm_compute; reflexivity). now rewrite Linked in Check. }
  destruct (defmap_callable _ _ _ Site) as (fn & Symbol & Found). fold ge in Symbol, Found.
  rewrite task_type_source_generated. unfold task_compare_type. do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := src) |].
  { eapply (ConfigRecordNumberStep.eval_record_field ge ve te m fb 2 src); [lia | exact Fields | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. unfold task_compare_k, strcmp_request.
  eapply next; [|apply done]. eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := src).
    + apply eval_Etempvar, PTree.gss.
    + destruct src; try contradiction; reflexivity.
    + eapply eval_Econs with (v1 := Vptr literal Ptrofs.zero).
      * eapply eval_Elvalue with (loc := literal) (ofs := Ptrofs.zero) (bf := Full);
          [now apply eval_Evar_global | now apply deref_loc_reference].
      * reflexivity.
      * constructor.
  - exact Found.
Qed.

Local Lemma task_type_uses_comparison ge lane ve te k m src r :
  ClightStackInit.ordinary_steps ge
    (Clight.Returnstate (Vint r) (task_compare_k lane ve (PTree.set (task_type_temp lane) src te) k) m)
    (task_type_branch lane k ve (task_compare_temps lane src r te) m (Int.eq r Int.zero)).
Proof.
  unfold task_compare_k. eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |]. rewrite task_type_guard_generated. unfold task_type_test.
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Int.eq r Int.zero) (v1 := Val.of_bool (Int.eq r Int.zero)).
    + eapply eval_Ebinop with (v1 := Vint r) (v2 := Vint Int.zero); [apply eval_Etempvar, PTree.gss | constructor | reflexivity].
    + destruct (Int.eq r Int.zero); reflexivity.
  - unfold task_type_branch. destruct (Int.eq r Int.zero); [|apply done].
    unfold task_select_type, task_type_k, task_passed_type.
    eapply next; [apply ClightLocal.step_set; constructor |]. eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition task_type_owned fb keyword id typ p v gv R :=
  (ConfigTask.task_fields_at Tsh (Vptr fb Ptrofs.zero) keyword id typ p v *
   ConfigTask.word_at Tsh typ * ConfigTask.type_literals gv * R)%logic.

Local Lemma task_type_operands jm lane fb keyword id typ p v gv R :
  task_type_owned fb keyword id typ p v gv R (m_phi jm) ->
  isptr (ConfigTask.address typ) /\ Mem.load Mptr (m_dry jm) fb 16 = Some (ConfigTask.address typ) /\
  compare_resources Tsh Ers (ConfigTask.address typ) (gv (task_type_label lane))
    (ConfigTask.word_bytes typ) (ConfigTask.lane_token lane) VST.msl.seplog.TT (m_phi jm).
Proof.
  intro Owned. unfold task_type_owned, ConfigTask.word_at in Owned.
  assert (Dry : ConfigLibc.dry_cstring (m_dry jm) (ConfigTask.address typ) (ConfigTask.word_bytes typ)).
  { eapply (ConfigLibc.owned_cstring_load jm Tsh _ _ VST.msl.seplog.TT); [exact readable_share_top |].
    eapply WritevMemory.use_derives; [|exact Owned]. cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Ptr : isptr (ConfigTask.address typ)) by (destruct (ConfigTask.address typ); exact I || exact Dry).
  split; [exact Ptr |]. split.
  - change 16 with (Ptrofs.unsigned Ptrofs.zero + sizeof uchar_ptr * 2).
    eapply (ScalarArray.load_owned_array_cell jm uchar_ptr Mptr 5
      [ConfigTask.address keyword; ConfigTask.address id; ConfigTask.address typ; ConfigTask.address p; ConfigTask.address v]
      fb Ptrofs.zero 2 (ConfigTask.address typ) VST.msl.seplog.TT); try reflexivity.
    + split; [reflexivity | exact I].
    + lia.
    + change (JMeq (ConfigTask.address typ) (ConfigTask.address typ)). apply JMeq_refl.
    + destruct (ConfigTask.address typ); try contradiction; discriminate.
    + eapply WritevMemory.use_derives; [|exact Owned]. unfold ConfigTask.task_fields_at in *. cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - destruct lane; unfold compare_resources, ConfigTask.type_literals, task_type_label in *; eapply WritevMemory.use_derives; [|exact Owned | | exact Owned]; cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Local Lemma fair_reader_task_type_comparison points program call run ep opened log ids jm k ve te fb keyword id typ p v gv R n lane :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> PTree.get _strcmp ve = None ->
  PTree.get (config_global (task_type_label lane)) ve = None ->
  return_address_matches (Clight.globalenv program) gv (task_type_label lane) ->
  task_type_owned fb keyword id typ p v gv R (m_phi jm) ->
  reader_number_current call run ep opened log ids n
    (Clight.State linked_task (task_type_source lane) (task_type_k k) ve te (m_dry jm)) ->
  exists j r,
    reader_number_current call run ep opened log ids j
      (task_type_branch lane k ve (task_compare_temps lane (ConfigTask.address typ) r te) (m_dry jm) (Int.eq r Int.zero)) /\
    reader_number_segment run n [ProcessInput.InputMemory (root_pid call) ProcessInput.CompareReaderStrings] j /\
    (r = Int.zero <-> ConfigTask.word_bytes typ = ConfigTask.lane_token lane).
Proof.
  intros Linked Exec Fairly Owner Fields Shadow LiteralLocal (literal & Symbol & At) Owned Root.
  destruct (task_type_operands jm lane _ _ _ _ _ _ _ _ Owned) as (Ptr & Load & Compare).
  pose proof (task_type_requests_compare program lane ve te k _ _ literal fb Linked Ptr Fields Load Shadow LiteralLocal Symbol) as Steps.
  set (move := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids) in *.
  destruct (move _ _ n Linked Exec Fairly Steps Root) as (pending & (Pending & Frame) & Prefix).
  rewrite At in Compare.
  destruct (fair_reader_strcmp_reply points program call run ep opened log ids jm _ _ _ Tsh Ers _ _ VST.msl.seplog.TT pending
    Linked Exec Fairly Owner readable_share_top readable_Ers Compare Pending Frame)
    as (replied & r & Later & Replied & Framed & In & Out & Events & Compared).
  pose proof (task_type_uses_comparison (Clight.globalenv program) lane ve te k (m_dry jm) (ConfigTask.address typ) r) as Branch.
  destruct (move _ _ replied Linked Exec Fairly Branch (conj Replied Framed)) as (j & End & Suffix).
  exists j, r. refine (conj End (conj _ Compared)).
  refine (ProductionReaderDelay.reader_number_append run n pending j [] _ Prefix _).
  refine (ProductionReaderDelay.reader_number_append run pending replied j
    [ProcessInput.InputMemory (root_pid call) ProcessInput.CompareReaderStrings] [] _ Suffix).
  exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Events))).
Qed.

Inductive task_header_result := TaskFull | TaskBadType | TaskTyped (lane : Protocol.Kind).

Definition task_header_exit k ve te m result :=
  match result with
  | TaskFull => task_after_limit k ve te m true
  | TaskBadType => task_type_branch Protocol.B k ve te m false
  | TaskTyped _ => Clight.State linked_task task_number_tail k ve te m
  end.

Definition task_header_evidence te count typ result :=
  match result with
  | TaskFull => count = 100
  | TaskBadType => ConfigTask.word_bytes typ <> ConfigTask.lane_token Protocol.A /\
      ConfigTask.word_bytes typ <> ConfigTask.lane_token Protocol.B
  | TaskTyped lane => count < 100 /\ ConfigTask.word_bytes typ = ConfigTask.lane_token lane /\
      PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane))
  end.

Definition task_comparisons pid result :=
  let cmp := ProcessInput.InputMemory pid ProcessInput.CompareReaderStrings in
  match result with TaskFull => [] | TaskTyped Protocol.A => [cmp] | _ => [cmp; cmp] end.

Local Lemma task_type_temps_frame lane src r te cfg fb :
  PTree.get _config te = Some cfg -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  PTree.get _config (task_compare_temps lane src r te) = Some cfg /\
  PTree.get _fields (task_compare_temps lane src r te) = Some (Vptr fb Ptrofs.zero).
Proof. destruct lane; unfold task_compare_temps, task_type_result, task_type_temp; now rewrite !PTree.gso by discriminate. Qed.

Theorem fair_reader_task_header points program call run ep opened log ids jm k b ofs fb keyword id typ p v gv count R n :
  let cfg := Vptr b ofs in
  let resources := task_type_owned fb keyword id typ p v gv (task_count Tsh count cfg * R)%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_4 ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_5 -> 0 <= count <= 100 ->
  heap_matches ids jm -> resources (m_phi jm) ->
  reader_number_current call run ep opened log ids n
    (Clight.Callstate (Ctypes.Internal linked_task) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm)) ->
  exists j producer value after te result,
    reader_number_current call run ep opened log ids j
      (task_header_exit k (task_env producer value) te (m_dry after) result) /\
    reader_number_segment run n (task_comparisons (root_pid call) result) j /\
    task_header_evidence te count typ result /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\
    (task_cells producer value Vundef Vundef * resources)%logic (m_phi after) /\
    PTree.get _config te = Some cfg /\ PTree.get _fields te = Some (Vptr fb Ptrofs.zero).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner LitA LitB Count Heap Own AtEntry.
  set (cfg := Vptr b ofs) in *. set (res := task_type_owned fb keyword id typ p v gv (task_count Tsh count cfg * R)%logic) in *.
  destruct (task_enters_limit (Clight.globalenv program) jm ids cfg fb k res Heap Own)
    as (producer & value & after & Enter & Image & Alloc & Framed).
  set (ve := task_env producer value) in *.
  set (move := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  destruct (move _ _ n Linked Exec Fairly Enter AtEntry) as (entered & AtLimit & Prefix).
  assert (HasConfig : PTree.get _config (task_params cfg fb) = Some cfg) by
    (unfold task_params; rewrite PTree.gso by discriminate; apply PTree.gss).
  assert (OwnCount : (task_count Tsh count cfg * VST.msl.seplog.TT)%logic (m_phi after)).
  { eapply WritevMemory.use_derives; [|exact Framed]. unfold res, task_type_owned.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  pose proof (task_tests_count program ve _ k after b ofs count _ Linked HasConfig Count OwnCount) as Tests.
  destruct (move _ _ entered Linked Exec Fairly Tests AtLimit) as (checked & Checked & Guard).
  pose proof (ProductionReaderDelay.reader_number_append run n entered checked [] [] Prefix Guard) as Start.
  set (te := PTree.set _t'22 (size_word count) (task_params cfg fb)) in *.
  assert (Cfg : PTree.get _config te = Some cfg) by (unfold te; now rewrite PTree.gso by discriminate).
  assert (Fields : PTree.get _fields te = Some (Vptr fb Ptrofs.zero)) by
    (unfold te, task_params; rewrite PTree.gso by discriminate; apply PTree.gss).
  destruct (Z.eqb count 100) eqn:Full.
  { exists checked, producer, value, after, te, TaskFull.
    exact (conj Checked (conj Start (conj (proj1 (Z.eqb_eq _ _) Full) (conj Image (conj Alloc (conj Framed (conj Cfg Fields))))))). }
  assert (Spare : count < 100) by (apply Z.eqb_neq in Full; lia).
  assert (TypeFrame : task_type_owned fb keyword id typ p v gv VST.msl.seplog.TT (m_phi after)).
  { eapply WritevMemory.use_derives; [|exact Framed]. unfold res, task_type_owned.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (CmpLocal : PTree.get _strcmp ve = None) by reflexivity.
  assert (LitALocal : PTree.get (config_global (task_type_label Protocol.A)) ve = None) by reflexivity.
  assert (LitBLocal : PTree.get (config_global (task_type_label Protocol.B)) ve = None) by reflexivity.
  set (cmp := ProcessInput.InputMemory (root_pid call) ProcessInput.CompareReaderStrings).
  destruct (fair_reader_task_type_comparison points program call run ep opened log ids after k ve te fb keyword id typ p v gv _ checked Protocol.A
    Linked Exec Fairly Owner Fields CmpLocal LitALocal LitA TypeFrame Checked) as (at_a & ra & ComparedA & EventsA & ReplyA).
  set (ta := task_compare_temps Protocol.A (ConfigTask.address typ) ra te) in *.
  destruct (task_type_temps_frame Protocol.A (ConfigTask.address typ) ra te cfg fb Cfg Fields) as (CfgA & FieldsA). fold ta in CfgA, FieldsA.
  pose proof (ProductionReaderDelay.reader_number_append run n checked at_a [] [cmp] Start EventsA) as ThroughA.
  destruct (Int.eq ra Int.zero) eqn:IsA.
  { apply Int.same_if_eq in IsA. exists at_a, producer, value, after, (task_passed_type Protocol.A ta), (TaskTyped Protocol.A).
    refine (conj ComparedA (conj ThroughA (conj _ (conj Image (conj Alloc (conj Framed _)))))).
    - exact (conj Spare (conj (proj1 ReplyA IsA) (PTree.gss _ _ _))).
    - split; unfold task_passed_type; rewrite PTree.gso by discriminate; [exact CfgA | exact FieldsA]. }
  assert (NotA : ConfigTask.word_bytes typ <> ConfigTask.lane_token Protocol.A).
  { intro Equal. rewrite (proj2 ReplyA Equal), Int.eq_true in IsA. discriminate. }
  destruct (fair_reader_task_type_comparison points program call run ep opened log ids after k ve ta fb keyword id typ p v gv _ at_a Protocol.B
    Linked Exec Fairly Owner FieldsA CmpLocal LitBLocal LitB TypeFrame ComparedA) as (at_b & rb & ComparedB & EventsB & ReplyB).
  set (tb := task_compare_temps Protocol.B (ConfigTask.address typ) rb ta) in *.
  destruct (task_type_temps_frame Protocol.B (ConfigTask.address typ) rb ta cfg fb CfgA FieldsA) as (CfgB & FieldsB). fold tb in CfgB, FieldsB.
  pose proof (ProductionReaderDelay.reader_number_append run n at_a at_b [cmp] [cmp] ThroughA EventsB) as ThroughB.
  destruct (Int.eq rb Int.zero) eqn:IsB.
  - apply Int.same_if_eq in IsB. exists at_b, producer, value, after, (task_passed_type Protocol.B tb), (TaskTyped Protocol.B).
    refine (conj ComparedB (conj ThroughB (conj _ (conj Image (conj Alloc (conj Framed _)))))).
    + exact (conj Spare (conj (proj1 ReplyB IsB) (PTree.gss _ _ _))).
    + split; unfold task_passed_type; rewrite PTree.gso by discriminate; [exact CfgB | exact FieldsB].
  - assert (NotB : ConfigTask.word_bytes typ <> ConfigTask.lane_token Protocol.B).
    { intro Equal. rewrite (proj2 ReplyB Equal), Int.eq_true in IsB. discriminate. }
    exists at_b, producer, value, after, tb, TaskBadType.
    refine (conj ComparedB (conj ThroughB (conj _ (conj Image (conj Alloc (conj Framed (conj CfgB FieldsB))))))).
    exact (conj NotA NotB).
Qed.
