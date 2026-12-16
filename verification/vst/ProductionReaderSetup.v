From Coq Require Import Lia List Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Errors Maps Memdata.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigActors ConfigInit ConfigDispatch ConfigOwned ConfigReadEndStep MainReadParser ConfigDelayNumbers ConfigHeapCalls ConfigNumber ConfigNumberCall
  ConfigReadStart ConfigRecordNumberStep ProcessCore ProductionExecution ProductionReaderEntry ProductionReaderDelay
  ProductionReaderNumber ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigDelaySearch ConfigReadEntryStep ConfigReadStack ConfigTask ConfigWords DecimalPrefix Input ScalarArrayStore ScalarStore
  ProcessInput ProgramLink ProductionDiagnostics WritevMemory.

Import ListNotations JuicyMemOps.
#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Instance setup_word_default : Inhabitant ConfigTask.Word := ConfigTask.word Vundef [].
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition linked_setup := ProgramLink.rename_func config_global f_parse_config.
Definition setup_env cap cnt := PTree.set _count (cnt, tint) (PTree.set _capacity (cap, tint) Clight.empty_env).
Definition setup_params cfg fb := PTree.set _fields (Vptr fb Ptrofs.zero)
  (PTree.set _config cfg (Clight.create_undef_temps (fn_temps linked_setup))).
Definition setup_capacity_number := record_number_from_field 1 _t'11 _t'1 _capacity 2 32.
Definition setup_capacity_guard := Sifthenelse (number_failed _t'1) (delay_return_statement false) Sskip.
Definition setup_after_capacity := match fn_body linked_setup with Ssequence _ tail => tail | _ => Sskip end.
Definition setup_capacity_k k := Clight.Kseq setup_capacity_guard (Clight.Kseq setup_after_capacity k).
Definition setup_capacity_exit k ve te m (answer : option Z) := match answer with
  | Some _ => Clight.State linked_setup setup_after_capacity k ve te m
  | None => Clight.State linked_setup (delay_return_statement false) (Clight.Kseq setup_after_capacity k) ve te m
  end.

Theorem setup_capacity_control_generated :
  fn_body linked_setup = Ssequence (Ssequence setup_capacity_number setup_capacity_guard) setup_after_capacity.
Proof. reflexivity. Qed.

Definition setup_cell b v := data_at Tsh tint v (Vptr b Ptrofs.zero).
Definition setup_cells cap cnt u v := (setup_cell cap u * setup_cell cnt v)%logic.
Definition setup_number_frame ws fb ep err R :=
  (setup_fields_at Tsh (Vptr fb Ptrofs.zero) ws * field_texts Tsh ws * (errno_at ep err * R))%logic.

Local Ltac setup_int_fits :=
  unfold field_compatible, size_compatible, align_compatible;
  repeat split; try reflexivity; try exact I;
  try (apply la_env_cs_sound; reflexivity); vm_compute; congruence.

Theorem setup_enters_capacity (ge : Clight.genv) jm ids cfg fb k (R : mpred) :
  heap_matches ids jm -> R (m_phi jm) ->
  exists cap cnt after,
    ClightStackInit.ordinary_steps ge (Clight.Callstate (Ctypes.Internal linked_setup) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm))
      (Clight.State linked_setup setup_capacity_number (setup_capacity_k k) (setup_env cap cnt) (setup_params cfg fb) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ (setup_cells cap cnt Vundef Vundef * R)%logic (m_phi after).
Proof.
  intros (Head & Live & Distinct) Frame.
  destruct (juicy_mem_alloc jm 0 4) as (first & cap) eqn:Cap.
  destruct (juicy_mem_alloc first 0 4) as (after & cnt) eqn:Cnt.
  assert (Juicy : alloc_juicy_variables ge Clight.empty_env jm (fn_vars linked_setup) = (setup_env cap cnt, after)).
  { change (alloc_juicy_variables ge Clight.empty_env jm [(_capacity, tint); (_count, tint)] = (setup_env cap cnt, after)).
    cbn [alloc_juicy_variables]. change (@Ctypes.sizeof ge tint) with 4. now rewrite Cap, Cnt. }
  pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
  pose proof (alloc_juicy_variables_ghost (fn_vars linked_setup) ge Clight.empty_env jm) as Ghost.
  rewrite Juicy in Ghost. simpl in Ghost. exists cap, cnt, after. split.
  - eapply next; [apply ClightLocal.step_internal_function |].
    + constructor.
      * repeat constructor; cbn; intuition discriminate.
      * repeat constructor; cbn; intuition discriminate.
      * vm_compute. intros x y [<- | [<- | []]] Member Same; subst y;
          repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
      * exact Dry.
      * reflexivity.
    + rewrite setup_capacity_control_generated. do 2 (eapply next; [apply ClightLocal.step_seq |]). apply done.
  - split; [eapply image_stack; exact Dry|]. split.
    + unfold heap_matches. rewrite Ghost. split; [exact Head | split; [|exact Distinct]].
      eapply Forall_impl; [|exact Live]. intros a Valid. eapply ConfigReadEntryStep.stack_alloc_preserves_valid; eassumption.
    + pose proof (ConfigReadEntryStep.stack_cell_from_alloc jm first tint cap R
        ltac:(vm_compute; split; congruence) ltac:(setup_int_fits) Cap Frame) as OwnCap.
      pose proof (ConfigReadEntryStep.stack_cell_from_alloc first after tint cnt _
        ltac:(vm_compute; split; congruence) ltac:(setup_int_fits) Cnt OwnCap) as OwnCnt.
      eapply WritevMemory.use_derives; [|exact OwnCnt]. unfold setup_cells, setup_cell. cancel.
Qed.

Local Lemma setup_capacity_tests_reply ge ve te k m answer :
  PTree.get _t'1 te = Some (number_status answer) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup Sskip (setup_capacity_k k) ve te m)
    (setup_capacity_exit k ve te m answer).
Proof.
  intro Has. unfold setup_capacity_k, setup_capacity_guard.
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := number_rejected answer) (v1 := Val.of_bool (number_rejected answer)).
    + apply ConfigDelayNumbers.eval_number_failed. exact Has.
    + destruct answer; reflexivity.
  - destruct answer; [eapply next; [apply ClightLocal.step_skip_seq | apply done] | apply done].
Qed.

(* Reassemble a full six-word frame after the concrete number reply. Both
   CONFIG loops use this for their numeric fields without modifying words. *)
Local Lemma fair_setup_number points program call run ep opened log ids jm ve te k fb ws i operand temp result slot out
    lo hi old previous R n :
  let w := Znth i ws in
  let source := Clight.State linked_setup (record_number_from_operand operand temp result slot lo hi) k ve te (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> Zlength ws = 6 -> 0 <= i < 6 ->
  (Mem.load Mptr (m_dry jm) fb (8 * i) = Some (ConfigTask.address w) ->
    Clight.eval_expr (Clight.globalenv program) ve te (m_dry jm) operand (ConfigTask.address w)) ->
  PTree.get record_number_symbol ve = None ->
  PTree.get slot ve = Some (out, tint) -> DecimalPrefix.token_has_no_space (ConfigTask.chars w) -> int_range lo -> int_range hi ->
  (setup_cell out previous * setup_number_frame ws fb ep old R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n source ->
  exists j answer err after,
    (n < j)%nat /\ reader_number_current call run ep opened log ids j
      (Clight.State linked_setup Sskip k ve (PTree.set result (number_status answer) (PTree.set temp (ConfigTask.address w) te)) (m_dry after)) /\
    reader_number_segment run n [ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal] j /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome (ConfigTask.chars w) lo hi answer /\
    (setup_cell out (number_written previous answer) * setup_number_frame ws fb ep err R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Width Index Operand Shadow Slot Space Lo Hi Own
    (Root & Handle & Open & Log & Alloc).
  set (w := Znth i ws) in *.
  set (rest := (field_texts Tsh (sublist.sublist 0 i ws) * field_texts Tsh (sublist.sublist (i + 1) (Zlength ws) ws))%logic).
  set (frame := (rest * R)%logic).
  set (fields := map ConfigTask.address ws).
  assert (Length : Zlength fields = 6) by now unfold fields; rewrite Zlength_map.
  assert (Word : Znth i fields = ConfigTask.address w) by (unfold fields, w; rewrite Znth_map by lia; reflexivity).
  pose proof (expose_field Tsh ws i ltac:(lia)) as Text. fold w rest in Text.
  assert (Numeric : number_caller_resources Tsh (ConfigTask.address w) (ConfigTask.chars w) ep old
      (Vptr out Ptrofs.zero) previous (data_at Tsh (tarray uchar_ptr 6) fields (Vptr fb Ptrofs.zero) * frame)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    unfold setup_cell, setup_number_frame, setup_fields_at, number_caller_resources, frame.
    rewrite Text. fold fields. unfold ConfigTask.word_at, ConfigTask.word_bytes, w. cancel; apply VST.msl.seplog.derives_refl. }
  destruct (fair_reader_record_number_at_operand points program call run ep opened log jm ids linked_setup ve te k fb fields 6 i operand
    temp result slot out lo hi Tsh (ConfigTask.chars w) (ConfigTask.address w) old previous frame n
    Linked Exec Fairly Root Handle Open Owner Log Alloc Heap Index ltac:(lia) Length Word Operand Shadow Slot readable_share_top Space Lo Hi Numeric)
    as (replied & j & answer & err & after & Bounds & Seen & Final & Open' & Log' & Alloc' & In & Out & Handle' & Image & Heap' & Answer & Post).
  exists j, answer, err, after. split; [lia |]. refine (conj (conj Final (conj Handle' (conj Open' (conj Log' Alloc')))) (conj _ _)).
  - refine (conj ltac:(exact (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ (proj1 Bounds) (proj2 Bounds)))) (conj In (conj Out _))).
    eapply ReaderEventsCons with (at_reply := replied); [exact Bounds | reflexivity | exact Seen | constructor].
  - split; [exact Image|]. refine (conj Heap' (conj Answer _)). eapply WritevMemory.use_derives; [|exact Post].
    unfold setup_cell, setup_number_frame, setup_fields_at, number_caller_resources, frame.
    rewrite Text. fold fields. unfold ConfigTask.word_at, ConfigTask.word_bytes, w. cancel; apply VST.msl.seplog.derives_refl.
Qed.

Theorem fair_reader_setup_capacity points program call run ep opened log ids jm k cfg fb ws old R n :
  let entry := Clight.Callstate (Ctypes.Internal linked_setup) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> Zlength ws = 6 -> Forall ConfigDispatch.no_space ws ->
  setup_number_frame ws fb ep old R (m_phi jm) -> reader_number_current call run ep opened log ids n entry ->
  exists j answer err cap cnt te after,
    (n < j)%nat /\ reader_number_current call run ep opened log ids j (setup_capacity_exit k (setup_env cap cnt) te (m_dry after) answer) /\
    reader_number_segment run n [ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal] j /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome (ConfigTask.chars (Znth 1 ws)) 2 32 answer /\
    (setup_cells cap cnt (number_written Vundef answer) Vundef * setup_number_frame ws fb ep err R)%logic (m_phi after) /\
    PTree.get _config te = Some cfg /\ PTree.get _fields te = Some (Vptr fb Ptrofs.zero).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Width Spaces Frame Root.
  destruct (setup_enters_capacity (Clight.globalenv program) jm ids cfg fb k _ Heap Frame)
    as (cap & cnt & entered_mem & Enter & AllocImage & EnterHeap & EnterFrame).
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n Linked Exec Fairly Enter Root)
    as (entered & At & Prefix).
  assert (Own : (setup_cell cap Vundef * setup_number_frame ws fb ep old (setup_cell cnt Vundef * R))%logic (m_phi entered_mem)).
  { eapply WritevMemory.use_derives; [|exact EnterFrame]. unfold setup_cells, setup_number_frame. cancel. }
  assert (Spaces1 : DecimalPrefix.token_has_no_space (ConfigTask.chars (Znth 1 ws))).
  { exact (proj1 (Forall_Znth _ _) Spaces 1 ltac:(lia)). }
  destruct (fair_setup_number points program call run ep opened log ids entered_mem (setup_env cap cnt) (setup_params cfg fb)
    (setup_capacity_k k) fb ws 1 (record_field_expr 1) _t'11 _t'1 _capacity cap 2 32 old Vundef (setup_cell cnt Vundef * R)%logic entered
    Linked Exec Fairly Owner EnterHeap Width ltac:(lia)
    (ConfigRecordNumberStep.eval_record_field _ _ _ _ fb 1 _ ltac:(lia) (PTree.gss _ _ _)) eq_refl eq_refl Spaces1
    ltac:(unfold int_range; split; rep_lia) ltac:(unfold int_range; split; rep_lia) Own At)
    as (parsed_at & answer & err & parsed & Later & Parsed & ParsedSegment & NumImage & ParsedHeap & Answer & Post).
  set (temps := PTree.set _t'1 (number_status answer)
    (PTree.set _t'11 (ConfigTask.address (Znth 1 ws)) (setup_params cfg fb))) in *.
  pose proof (setup_capacity_tests_reply (Clight.globalenv program) (setup_env cap cnt) temps k (m_dry parsed) answer
    (PTree.gss _ _ _)) as Test.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ parsed_at Linked Exec Fairly Test Parsed)
    as (j & Final & Tail).
  pose proof (ProductionReaderDelay.reader_number_append run n entered parsed_at [] _ Prefix ParsedSegment) as PrefixParsed.
  pose proof (ProductionReaderDelay.reader_number_append run n parsed_at j _ [] PrefixParsed Tail) as Entire.
  exists j, answer, err, cap, cnt, temps, parsed.
  split; [pose proof (proj1 Prefix); pose proof (proj1 Tail); lia |].
  refine (conj Final (conj Entire (conj _ (conj ParsedHeap (conj Answer _))))); [first [exact NumImage | exact (image_join _ _ _ AllocImage NumImage)]|].
  split.
  - eapply WritevMemory.use_derives; [|exact Post]. unfold setup_cells, setup_number_frame. cancel.
  - unfold temps. split.
    + rewrite (@PTree.gso val _config _t'1), (@PTree.gso val _config _t'11) by discriminate.
      unfold setup_params. rewrite (@PTree.gso val _config _fields) by discriminate. apply PTree.gss.
    + rewrite (@PTree.gso val _fields _t'1), (@PTree.gso val _fields _t'11) by discriminate.
      apply PTree.gss.
Qed.

Definition setup_slots cap cnt := [id_allocation cnt 4; id_allocation cap 4].

Local Lemma setup_returns ge cap cnt te k jm ids u v (R : mpred) ok :
  heap_matches ids jm -> (setup_cells cap cnt u v * R)%logic (m_phi jm) ->
  exists after,
    ClightStackInit.ordinary_steps ge (Clight.State linked_setup (delay_return_statement ok) k (setup_env cap cnt) te (m_dry jm))
      (Clight.Returnstate (Val.of_bool ok) (Clight.call_cont k) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ R (m_phi after).
Proof.
  intros Heap Cells.
  assert (Stack : (owned (setup_slots cap cnt) * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Cells].
    eapply VST.msl.seplog.derives_trans with (Q :=
      ((memory_block Tsh 4 (Vptr cap Ptrofs.zero) * memory_block Tsh 4 (Vptr cnt Ptrofs.zero)) * R)%logic).
    - unfold setup_cells, setup_cell. apply VST.msl.seplog.sepcon_derives; [|apply VST.msl.seplog.derives_refl].
      apply VST.msl.seplog.sepcon_derives; apply data_at_memory_block.
    - change (owned (setup_slots cap cnt)) with
        (memory_block Tsh 4 (Vptr cnt Ptrofs.zero) * (memory_block Tsh 4 (Vptr cap Ptrofs.zero) * emp))%logic.
      cancel. }
  destruct (ConfigReadStack.free_owned_stack (setup_slots cap cnt) jm R
    ltac:(vm_compute; repeat constructor; lia) Stack) as (after & Free & Ghost & Blocks & Frame).
  exists after. split; [|split; [eapply image_release; exact Free|]; split; [eapply ConfigReadStack.heap_matches_after_stack_free; eassumption | exact Frame]].
  eapply next; [|apply done]. unfold delay_return_statement.
  eapply ClightLocal.step_return_1; [apply eval_Econst_int | destruct ok; reflexivity | exact Free].
Qed.

Theorem fair_reader_setup_rejects_capacity points program call run ep opened log ids jm k cfg fb ws old R n :
  let entry := Clight.Callstate (Ctypes.Internal linked_setup) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> Zlength ws = 6 -> Forall no_space ws ->
  setup_number_frame ws fb ep old R (m_phi jm) -> reader_number_current call run ep opened log ids n entry ->
  (forall c, ~ ConfigTask.bounded (Znth 1 ws) 2 32 c) ->
  exists j err after,
    (n < j)%nat /\ reader_number_current call run ep opened log ids j
      (Clight.Returnstate Vfalse (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n [ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal] j /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ init_reply_ok ws None /\ setup_number_frame ws fb ep err R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Width Spaces Frame Root Invalid.
  destruct (fair_reader_setup_capacity points program call run ep opened log ids jm k cfg fb ws old R n
    Linked Exec Fairly Owner Heap Width Spaces Frame Root)
    as (tested & answer & err & cap & cnt & te & parsed & Later & At & First & NumImage & ParsedHeap & Answer & Own & _).
  destruct answer as [c |]; [exact (False_rect _ (Invalid c Answer)) |].
  destruct (setup_returns (Clight.globalenv program) cap cnt te (Clight.Kseq setup_after_capacity k) parsed ids _ _ _
    false ParsedHeap Own) as (after & Steps & Drop & FinalHeap & Post).
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ tested
    Linked Exec Fairly Steps At) as (j & End & Tail).
  exists j, err, after. split; [pose proof (proj1 Tail); lia |].
  refine (conj End (conj _ (conj (image_join _ _ _ NumImage Drop) (conj FinalHeap (conj _ Post))))).
  - exact (ProductionReaderDelay.reader_number_append run n tested j _ [] First Tail).
  - intros (conf & Cap & _). exact (Invalid (Input.capacity conf) Cap).
Qed.

Definition setup_capacity_dest := Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _capacity tuint.
Definition setup_capacity_store := Ssequence (Sset _t'10 (Evar _capacity tint))
  (Sassign setup_capacity_dest (Ecast (Etempvar _t'10 tint) tuint)).
Definition setup_groups := match setup_after_capacity with Ssequence _ (Ssequence (Ssequence _ loop) _) => loop | _ => Sskip end.
Definition setup_groups_k k := Clight.Kseq (delay_return_statement true) k.
Definition setup_group_temps c te := PTree.set _group (size_word 0) (PTree.set _t'10 (ConfigTask.vord c) te).

Local Lemma setup_after_capacity_generated :
  setup_after_capacity = Ssequence setup_capacity_store
    (Ssequence (Ssequence (Sset _group (Ecast (Econst_int Int.zero tint) tulong)) setup_groups) (delay_return_statement true)).
Proof. reflexivity. Qed.

Definition setup_config_layout (ge : Clight.genv) :=
  match PTree.get _Config (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _capacity (co_members co) = OK (0, Full) /\
               Ctypes.field_offset ge _group_count (co_members co) = OK (4, Full)
  | None => False
  end.

Theorem linked_setup_config_layout :
  match ProgramLink.linked with Some program => setup_config_layout (Clight.globalenv program) | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Local Lemma setup_capacity_steps program cap cnt b ofs c te k m after :
  let ge := Clight.globalenv program in
  let ve := setup_env cap cnt in
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) ->
  Mem.load Mint32 m cap 0 = Some (ConfigTask.vord c) ->
  Mem.store Mint32 m b (Ptrofs.unsigned ofs) (ConfigTask.vord c) = Some after ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_after_capacity k ve te m)
    (Clight.State linked_setup setup_groups (setup_groups_k k) ve (setup_group_temps c te) after).
Proof.
  cbn zeta. intros Linked Config Load Store.
  pose proof linked_setup_config_layout as Layout. rewrite Linked in Layout.
  unfold setup_config_layout in Layout.
  destruct (PTree.get _Config (genv_cenv (Clight.globalenv program))) as [co |] eqn:Composite; [|contradiction].
  destruct Layout as (Offset & _).
  rewrite setup_after_capacity_generated. unfold setup_capacity_store, setup_groups_k, setup_group_temps.
  do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord c) |].
  { eapply eval_Elvalue with (loc := cap) (ofs := Ptrofs.zero) (bf := Full).
    - apply eval_Evar_local. reflexivity.
    - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 0)) (bf := Full)
        (v := ConfigTask.vord c).
    + unfold setup_capacity_dest. eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 0);
        [|reflexivity | exact Composite | exact Offset].
      apply ConfigDelaySearch.eval_struct_temp. now rewrite (@PTree.gso val _config _t'10) by discriminate.
    + apply eval_Ecast with (v1 := ConfigTask.vord c); [apply eval_Etempvar, PTree.gss | reflexivity].
    + reflexivity.
    + eapply assign_loc_value with (chunk := Mint32); [reflexivity |].
      change (Ptrofs.repr 0) with Ptrofs.zero.
      rewrite (Ptrofs.add_zero ofs). exact Store.
  - eapply next; [apply ClightLocal.step_skip_seq |].
    do 2 (eapply next; [apply ClightLocal.step_seq |]).
    eapply next; [apply ClightLocal.step_set, eval_Ecast with (v1 := Vint Int.zero); [apply eval_Econst_int | reflexivity] |].
    eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Theorem fair_reader_setup_enters_groups points program call run ep opened log ids jm k cap cnt b ofs te c R n :
  let cfg := Vptr b ofs in
  let ve := setup_env cap cnt in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  heap_matches ids jm -> PTree.get _config te = Some cfg ->
  (setup_cells cap cnt (ConfigTask.vord c) Vundef * building cfg (ConfigTask.vord 0) [] [] * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_setup setup_after_capacity k ve te (m_dry jm)) ->
  exists j after,
    reader_number_current call run ep opened log ids j
      (Clight.State linked_setup setup_groups (setup_groups_k k) ve (setup_group_temps c te) (m_dry after)) /\
    reader_number_segment run n [] j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\
    (setup_cells cap cnt (ConfigTask.vord c) Vundef * building cfg (ConfigTask.vord c) [] [] * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Heap Config Owned Root.
  set (cfg := Vptr b ofs) in *.
  set (F := (setup_cells cap cnt (ConfigTask.vord c) Vundef * counts_field [] cfg * actor_table [] cfg * vacant_actors 0 cfg * R)%logic).
  assert (Cap : (capacity_field cfg (ConfigTask.vord 0) * F)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold F, building. rewrite Zlength_nil. cancel. }
  unfold capacity_field in Cap.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_config [StructField _capacity] _ _) Cap)
    as (part & rest & _ & [Fit _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Cap by exact Fit.
  change (nested_field_type t_config [StructField _capacity]) with tuint in Cap.
  change (nested_field_offset t_config [StructField _capacity]) with 0 in Cap.
  unfold cfg at 1 in Cap. rewrite offset_val_zero_Vptr in Cap. fold cfg in Cap.
  destruct (ScalarStore.scalar_store jm tuint Mint32 (ConfigTask.vord 0) (ConfigTask.vord c) cfg F
    (ConfigTask.vord 0) (ConfigTask.vord c) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I
    (decode_encode_val_general (ConfigTask.vord c) Mint32 Mint32) Cap) as (after & Store & Ghost & Stored).
  assert (Load : Mem.load Mint32 (m_dry jm) cap 0 = Some (ConfigTask.vord c)).
  { change (Mem.loadv Mint32 (m_dry jm) (Vptr cap Ptrofs.zero) = Some (ConfigTask.vord c)).
    refine (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr cap Ptrofs.zero) (ConfigTask.vord c)
      VST.msl.seplog.TT (ConfigTask.vord c) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) _).
    eapply WritevMemory.use_derives; [|exact Owned]. unfold setup_cells, setup_cell. cancel. }
  change (Mem.store Mint32 (m_dry jm) b (Ptrofs.unsigned ofs) (ConfigTask.vord c) = Some (m_dry after)) in Store.
  pose proof (setup_capacity_steps program cap cnt b ofs c te k (m_dry jm) (m_dry after) Linked Config Load Store) as Steps.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n
    Linked Exec Fairly Steps Root) as (j & Final & Segment).
  exists j, after. refine (conj Final (conj Segment (conj _ (conj _ _)))).
  - eapply image_scalar_store; [exact Store|constructor].
  - eapply ConfigReadStack.heap_matches_after_stack_free; [exact Heap | exact Ghost |].
    erewrite Mem.nextblock_store by exact Store. reflexivity.
  - assert (Changed : (capacity_field cfg (ConfigTask.vord c) * F)%logic (m_phi after)).
    { unfold capacity_field. rewrite field_at_data_at, field_compatible_field_address by exact Fit.
      change (nested_field_type t_config [StructField _capacity]) with tuint.
      change (nested_field_offset t_config [StructField _capacity]) with 0.
      unfold cfg at 1. rewrite offset_val_zero_Vptr. exact Stored. }
    eapply WritevMemory.use_derives; [|exact Changed]. unfold F, building. rewrite Zlength_nil. cancel.
Qed.

Definition setup_group_guard := Sifthenelse
  (Ebinop Cop.Olt (Etempvar _group tulong) (Econst_int (Int.repr 4) tint) tint) Sskip Sbreak.
Definition setup_group_operand := Ederef (Ebinop Cop.Oadd (Etempvar _fields (tptr uchar_ptr))
  (Ebinop Cop.Oadd (Etempvar _group tulong) (Econst_int (Int.repr 2) tint) tulong) (tptr uchar_ptr)) uchar_ptr.
Definition setup_group_number := record_number_from_operand setup_group_operand _t'9 _t'2 _count 1 8.
Definition setup_count_guard := Sifthenelse (number_failed _t'2) (delay_return_statement false) Sskip.
Definition setup_group_update := match setup_groups with Sloop (Ssequence _ (Ssequence _ tail)) _ => tail | _ => Sskip end.
Definition setup_group_body := Ssequence setup_group_guard
  (Ssequence (Ssequence setup_group_number setup_count_guard) setup_group_update).
Definition setup_group_next := Sset _group
  (Ebinop Cop.Oadd (Etempvar _group tulong) (Econst_int Int.one tint) tulong).
Definition setup_group_k k := Clight.Kloop1 setup_group_body setup_group_next (setup_groups_k k).
Definition setup_group_number_k k := Clight.Kseq setup_count_guard (Clight.Kseq setup_group_update (setup_group_k k)).

Theorem setup_group_control_generated : setup_groups = Sloop setup_group_body setup_group_next.
Proof. reflexivity. Qed.

Theorem setup_group_tests_index ge ve te k m g :
  0 <= g <= 4 -> PTree.get _group te = Some (size_word g) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_groups (setup_groups_k k) ve te m)
    (if g <? 4 then Clight.State linked_setup setup_group_number (setup_group_number_k k) ve te m
     else Clight.State linked_setup (delay_return_statement true) k ve te m).
Proof.
  intros Index Group. rewrite setup_group_control_generated. unfold setup_group_number_k, setup_group_k.
  eapply next; [apply ClightLocal.step_loop |]. unfold setup_group_body at 1.
  eapply next; [apply ClightLocal.step_seq |]. unfold setup_group_guard at 1.
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := g <? 4) (v1 := Val.of_bool (g <? 4)).
    + eapply eval_Ebinop with (v1 := size_word g) (v2 := Vint (Int.repr 4)).
      * now apply eval_Etempvar.
      * apply eval_Econst_int.
      * change (Some (Val.of_bool (Int64.ltu (Int64.repr g) (Int64.repr 4))) = Some (Val.of_bool (g <? 4))).
        unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
        destruct (zlt g 4) as [Less | NotLess].
        -- apply Z.ltb_lt in Less; now rewrite Less.
        -- assert (Test : (g <? 4) = false) by (apply Z.ltb_ge; lia). now rewrite Test.
    + destruct (g <? 4); reflexivity.
  - destruct (g <? 4).
    + eapply next; [apply ClightLocal.step_skip_seq |]. do 2 (eapply next; [apply ClightLocal.step_seq |]). apply done.
    + eapply next; [apply ClightLocal.step_break_seq |]. eapply next; [apply ClightLocal.step_break_loop1 |].
      eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Local Lemma setup_group_operand_eval ge ve te m fb g src :
  0 <= g < 4 -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> PTree.get _group te = Some (size_word g) ->
  Mem.load Mptr m fb (8 * (g + 2)) = Some src -> Clight.eval_expr ge ve te m setup_group_operand src.
Proof.
  intros Index Fields Group Load. unfold setup_group_operand.
  eapply eval_Elvalue with (loc := fb) (ofs := Ptrofs.repr (8 * (g + 2))) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr fb Ptrofs.zero) (v2 := size_word (g + 2)).
    + now apply eval_Etempvar.
    + eapply eval_Ebinop with (v1 := size_word g) (v2 := Vint (Int.repr 2)).
      * now apply eval_Etempvar.
      * apply eval_Econst_int.
      * change (Some (Vlong (Int64.add (Int64.repr g) (Int64.repr 2))) = Some (Vlong (Int64.repr (g + 2)))).
        now rewrite add64_repr.
    + change (Some (Vptr fb (Ptrofs.add Ptrofs.zero
        (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_int64 (Int64.repr (g + 2)))))) = Some (Vptr fb (Ptrofs.repr (8 * (g + 2))))).
      unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
  - eapply deref_loc_value; [reflexivity |].
    change (Mem.load Mptr m fb (Ptrofs.unsigned (Ptrofs.repr (8 * (g + 2)))) = Some src).
    now rewrite Ptrofs.unsigned_repr by rep_lia.
Qed.

Definition setup_count_exit k ve te m (answer : option Z) := match answer with
  | Some _ => Clight.State linked_setup setup_group_update (setup_group_k k) ve te m
  | None => Clight.State linked_setup (delay_return_statement false) (Clight.Kseq setup_group_update (setup_group_k k)) ve te m
  end.

Local Lemma setup_count_tests_reply ge ve te k m answer :
  PTree.get _t'2 te = Some (number_status answer) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup Sskip (setup_group_number_k k) ve te m)
    (setup_count_exit k ve te m answer).
Proof.
  intro Has. unfold setup_group_number_k, setup_count_guard.
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := number_rejected answer) (v1 := Val.of_bool (number_rejected answer)).
    + apply ConfigDelayNumbers.eval_number_failed. exact Has.
    + destruct answer; reflexivity.
  - destruct answer; [eapply next; [apply ClightLocal.step_skip_seq | apply done] | apply done].
Qed.

Theorem fair_reader_setup_group_number points program call run ep opened log ids jm k cfg fb cap cnt te ws g
    capacity previous old R n :
  let ve := setup_env cap cnt in
  let source := Clight.State linked_setup setup_groups (setup_groups_k k) ve te (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> Zlength ws = 6 -> Forall no_space ws -> 0 <= g < 4 ->
  PTree.get _group te = Some (size_word g) -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  PTree.get _config te = Some cfg ->
  (setup_cells cap cnt capacity previous * setup_number_frame ws fb ep old R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n source ->
  exists j answer err te' after,
    (n < j)%nat /\ reader_number_current call run ep opened log ids j (setup_count_exit k ve te' (m_dry after) answer) /\
    reader_number_segment run n [ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal] j /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome (ConfigTask.chars (Znth (g + 2) ws)) 1 8 answer /\
    (setup_cells cap cnt capacity (number_written previous answer) * setup_number_frame ws fb ep err R)%logic (m_phi after) /\
    PTree.get _group te' = Some (size_word g) /\ PTree.get _fields te' = Some (Vptr fb Ptrofs.zero) /\ PTree.get _config te' = Some cfg.
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Width Spaces Index Group Fields Config Frame Root.
  set (ve := setup_env cap cnt) in *.
  pose proof (setup_group_tests_index (Clight.globalenv program) ve te k (m_dry jm) g ltac:(lia) Group) as Enter.
  rewrite (proj2 (Z.ltb_lt g 4) (proj2 Index)) in Enter.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n Linked Exec Fairly Enter Root)
    as (entered & At & Prefix).
  assert (Own : (setup_cell cnt previous * setup_number_frame ws fb ep old (setup_cell cap capacity * R))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Frame]. unfold setup_cells, setup_number_frame. cancel. }
  assert (Space : DecimalPrefix.token_has_no_space (ConfigTask.chars (Znth (g + 2) ws))).
  { exact (proj1 (Forall_Znth _ _) Spaces (g + 2) ltac:(lia)). }
  destruct (fair_setup_number points program call run ep opened log ids jm ve te (setup_group_number_k k) fb ws (g + 2)
    setup_group_operand _t'9 _t'2 _count cnt 1 8 old previous (setup_cell cap capacity * R)%logic entered
    Linked Exec Fairly Owner Heap Width ltac:(lia) (setup_group_operand_eval _ _ _ _ fb g _ Index Fields Group)
    eq_refl (PTree.gss _ _ _) Space ltac:(unfold int_range; split; rep_lia) ltac:(unfold int_range; split; rep_lia) Own At)
    as (parsed_at & answer & err & parsed & Later & Parsed & ParsedSegment & NumImage & ParsedHeap & Answer & Post).
  set (temps := PTree.set _t'2 (number_status answer) (PTree.set _t'9 (ConfigTask.address (Znth (g + 2) ws)) te)) in *.
  pose proof (setup_count_tests_reply (Clight.globalenv program) ve temps k (m_dry parsed) answer (PTree.gss _ _ _)) as Test.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ parsed_at Linked Exec Fairly Test Parsed)
    as (j & Final & Tail).
  pose proof (ProductionReaderDelay.reader_number_append run n entered parsed_at [] _ Prefix ParsedSegment) as PrefixParsed.
  pose proof (ProductionReaderDelay.reader_number_append run n parsed_at j _ [] PrefixParsed Tail) as Entire.
  exists j, answer, err, temps, parsed.
  split; [pose proof (proj1 Prefix); pose proof (proj1 Tail); lia |].
  refine (conj Final (conj Entire (conj _ (conj ParsedHeap (conj Answer _))))); [first [exact NumImage | exact (image_join _ _ _ AllocImage NumImage)]|].
  split.
  - eapply WritevMemory.use_derives; [|exact Post]. unfold setup_cells, setup_number_frame. cancel.
  - unfold temps. split; [|split];
      rewrite (@PTree.gso val _ _t'2), (@PTree.gso val _ _t'9) by discriminate; assumption.
Qed.

Definition setup_count_dest := Ederef (Ebinop Cop.Oadd
  (Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _group_count (tarray tuint 4))
  (Etempvar _group tulong) (tptr tuint)) tuint.
Definition setup_count_store := Ssequence (Sset _t'8 (Evar _count tint))
  (Sassign setup_count_dest (Ecast (Etempvar _t'8 tint) tuint)).
Definition setup_actor_initializer := match setup_group_update with Ssequence _ tail => tail | _ => Sskip end.

Local Lemma setup_group_update_generated : setup_group_update = Ssequence setup_count_store setup_actor_initializer.
Proof. reflexivity. Qed.

Local Lemma setup_count_steps program cap cnt b ofs g c te k m after :
  let ge := Clight.globalenv program in
  let ve := setup_env cap cnt in
  ProgramLink.linked = Some program -> 0 <= g < 4 -> PTree.get _config te = Some (Vptr b ofs) ->
  PTree.get _group te = Some (size_word g) -> Mem.load Mint32 m cnt 0 = Some (ConfigTask.vord c) ->
  Mem.store Mint32 m b (Ptrofs.unsigned (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 4)) (Ptrofs.repr (4 * g))))
    (ConfigTask.vord c) = Some after ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_group_update (setup_group_k k) ve te m)
    (Clight.State linked_setup setup_actor_initializer (setup_group_k k) ve (PTree.set _t'8 (ConfigTask.vord c) te) after).
Proof.
  cbn zeta. intros Linked Index Config Group Load Store.
  set (ge := Clight.globalenv program) in *.
  pose proof linked_setup_config_layout as Layout. rewrite Linked in Layout. unfold setup_config_layout in Layout. fold ge in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  destruct Layout as (_ & Offset).
  rewrite setup_group_update_generated. unfold setup_count_store.
  do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord c) |].
  { eapply eval_Elvalue with (loc := cnt) (ofs := Ptrofs.zero) (bf := Full).
    - apply eval_Evar_local. apply PTree.gss.
    - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next.
  - eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 4)) (Ptrofs.repr (4 * g)))
      (bf := Full) (v := ConfigTask.vord c).
    + unfold setup_count_dest. apply eval_Ederef.
      eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.add ofs (Ptrofs.repr 4))) (v2 := size_word g).
      * eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 4)) (bf := Full).
        -- eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 4);
            [|reflexivity | exact Composite | exact Offset].
           apply ConfigDelaySearch.eval_struct_temp. now rewrite (@PTree.gso val _config _t'8) by discriminate.
        -- apply deref_loc_reference. reflexivity.
      * apply eval_Etempvar. now rewrite (@PTree.gso val _group _t'8) by discriminate.
      * change (Some (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 4))
          (Ptrofs.mul (Ptrofs.repr 4) (Ptrofs.of_int64 (Int64.repr g))))) =
          Some (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 4)) (Ptrofs.repr (4 * g))))).
        unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. now rewrite ptrofs_mul_repr.
    + apply eval_Ecast with (v1 := ConfigTask.vord c); [apply eval_Etempvar, PTree.gss | reflexivity].
    + reflexivity.
    + eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact Store].
  - eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Theorem fair_reader_setup_writes_group_count points program call run ep opened log ids jm k cap cnt b ofs te c
    capacity counts actors R n :
  let cfg := Vptr b ofs in
  let g := Zlength counts in
  let ve := setup_env cap cnt in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  heap_matches ids jm -> 0 <= g < 4 -> PTree.get _config te = Some cfg -> PTree.get _group te = Some (size_word g) ->
  (setup_cells cap cnt capacity (ConfigTask.vord c) * building cfg capacity counts actors * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_setup setup_group_update (setup_group_k k) ve te (m_dry jm)) ->
  exists j after,
    reader_number_current call run ep opened log ids j
      (Clight.State linked_setup setup_actor_initializer (setup_group_k k) ve (PTree.set _t'8 (ConfigTask.vord c) te) (m_dry after)) /\
    reader_number_segment run n [] j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\
    (setup_cells cap cnt capacity (ConfigTask.vord c) * building cfg capacity (counts ++ [c]) actors * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Heap Index Config Group Owned Root.
  set (cfg := Vptr b ofs) in *.
  set (g := Zlength counts) in *.
  set (count_ofs := Ptrofs.add ofs (Ptrofs.repr 4)).
  set (p := Vptr b count_ofs).
  set (F := (setup_cells cap cnt capacity (ConfigTask.vord c) * capacity_field cfg capacity * actor_table actors cfg *
    vacant_actors (Zlength actors) cfg * R)%logic).
  assert (Counts : (counts_field counts cfg * F)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold building, F. cancel. }
  unfold counts_field in Counts.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_config [StructField _group_count] _ _) Counts)
    as (part & rest & _ & [Fit _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Counts by exact Fit.
  change ((data_at Tsh (tarray tuint 4) (counts_repr counts) p * F)%logic (m_phi jm)) in Counts.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Counts) as ArrayFit.
  assert (CellFit : field_compatible (tarray tuint 4) [ArraySubsc g] p).
  { apply (proj2 (field_compatible_cons _ _ [] _)). split; [exact Index | exact ArrayFit]. }
  destruct (ScalarArrayStore.store_owned_array_cell jm tuint Mint32 4 (counts_repr counts) p g
    (ConfigTask.vord c) (Znth g (counts_repr counts)) (ConfigTask.vord c) F Index eq_refl eq_refl
    (JMeq_refl _) (JMeq_refl _) I (decode_encode_val_general (ConfigTask.vord c) Mint32 Mint32) Counts)
    as (after & Store & Ghost & Stored).
  rewrite field_compatible_field_address in Store by exact CellFit.
  change (nested_field_offset (tarray tuint 4) [ArraySubsc g]) with (4 * g) in Store.
  unfold p in Store. cbn [offset_val Mem.storev] in Store.
  assert (Load : Mem.load Mint32 (m_dry jm) cnt 0 = Some (ConfigTask.vord c)).
  { change (Mem.loadv Mint32 (m_dry jm) (Vptr cnt Ptrofs.zero) = Some (ConfigTask.vord c)).
    refine (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr cnt Ptrofs.zero) (ConfigTask.vord c)
      VST.msl.seplog.TT (ConfigTask.vord c) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) _).
    eapply WritevMemory.use_derives; [|exact Owned]. unfold setup_cells, setup_cell. cancel. }
  pose proof (setup_count_steps program cap cnt b ofs g c te k (m_dry jm) (m_dry after)
    Linked Index Config Group Load Store) as Steps.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n
    Linked Exec Fairly Steps Root) as (j & Final & Segment).
  exists j, after. refine (conj Final (conj Segment (conj _ (conj _ _)))).
  - eapply image_scalar_store; [exact Store|constructor].
  - eapply ConfigReadStack.heap_matches_after_stack_free; [exact Heap | exact Ghost |].
    erewrite Mem.nextblock_store by exact Store. reflexivity.
  - assert (Changed : (counts_field (counts ++ [c]) cfg * F)%logic (m_phi after)).
    { unfold counts_field. rewrite field_at_data_at, field_compatible_field_address by exact Fit.
      change ((data_at Tsh (tarray tuint 4) (counts_repr (counts ++ [c])) p * F)%logic (m_phi after)).
      rewrite <- counts_repr_add by lia. exact Stored. }
    eapply WritevMemory.use_derives; [|exact Changed]. unfold F, building. cancel.
Qed.

Definition setup_actor_guard := Ssequence (Sset _t'7 (Evar _count tint))
  (Sifthenelse (Ebinop Cop.Ole (Etempvar _i tint) (Etempvar _t'7 tint) tint) Sskip Sbreak).
Definition setup_actor_writes := match setup_actor_initializer with
  | Ssequence _ (Sloop (Ssequence _ writes) _) => writes | _ => Sskip end.
Definition setup_actor_body := Ssequence setup_actor_guard setup_actor_writes.
Definition setup_actor_next := Sset _i (Ebinop Cop.Oadd (Etempvar _i tint) (Econst_int Int.one tint) tint).
Definition setup_actor_loop := Sloop setup_actor_body setup_actor_next.
Definition setup_actor_k k := Clight.Kloop1 setup_actor_body setup_actor_next (setup_group_k k).
Definition setup_group_increment_k k := Clight.Kloop2 setup_group_body setup_group_next (setup_groups_k k).

Theorem setup_actor_control_generated :
  setup_actor_initializer = Ssequence (Sset _i (Econst_int Int.one tint)) setup_actor_loop.
Proof. reflexivity. Qed.

Theorem setup_initializes_actor_index ge cap cnt te k m :
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_actor_initializer (setup_group_k k) (setup_env cap cnt) te m)
    (Clight.State linked_setup setup_actor_loop (setup_group_k k) (setup_env cap cnt) (PTree.set _i (ConfigTask.vord 1) te) m).
Proof.
  rewrite setup_actor_control_generated. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set, eval_Econst_int |]. eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Local Lemma eval_setup_cell ge cap cnt te m : forall c,
  Mem.load Mint32 m cnt 0 = Some (ConfigTask.vord c) ->
  Clight.eval_expr ge (setup_env cap cnt) te m (Evar _count tint) (ConfigTask.vord c).
Proof.
  intros c Load. eapply eval_Elvalue with (loc := cnt) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_local, PTree.gss.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load].
Qed.

Theorem setup_actor_tests_index ge cap cnt te k m i c :
  1 <= c <= 8 -> 1 <= i <= c + 1 -> PTree.get _i te = Some (ConfigTask.vord i) ->
  Mem.load Mint32 m cnt 0 = Some (ConfigTask.vord c) ->
  let ve := setup_env cap cnt in
  let temps := PTree.set _t'7 (ConfigTask.vord c) te in
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_actor_loop (setup_group_k k) ve te m)
    (if i <=? c then Clight.State linked_setup setup_actor_writes (setup_actor_k k) ve temps m
     else Clight.State linked_setup setup_group_next (setup_group_increment_k k) ve temps m).
Proof.
  intros Count Index Has Load. cbn zeta. unfold setup_actor_loop at 1. unfold setup_actor_k.
  eapply next; [apply ClightLocal.step_loop |]. unfold setup_actor_body at 1.
  eapply next; [apply ClightLocal.step_seq |]. unfold setup_actor_guard at 1.
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord c) |].
  { now apply eval_setup_cell. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := i <=? c) (v1 := Val.of_bool (i <=? c)).
    + eapply eval_Ebinop with (v1 := ConfigTask.vord i) (v2 := ConfigTask.vord c).
      * apply eval_Etempvar. now rewrite (@PTree.gso val _i _t'7) by discriminate.
      * apply eval_Etempvar, PTree.gss.
      * change (Some (Val.of_bool (Int.cmp Cle (Int.repr i) (Int.repr c))) = Some (Val.of_bool (i <=? c))).
        unfold Int.cmp, Int.lt. rewrite !Int.signed_repr by rep_lia.
        destruct (zlt c i) as [Less | NotLess].
        -- assert (Test : (i <=? c) = false) by (apply Z.leb_gt; lia). now rewrite Test.
        -- assert (Test : (i <=? c) = true) by (apply Z.leb_le; lia). now rewrite Test.
    + destruct (i <=? c); reflexivity.
  - destruct (i <=? c).
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
    + eapply next; [apply ClightLocal.step_break_seq |]. eapply next; [apply ClightLocal.step_break_loop1 |].
      eapply next; [apply ClightLocal.step_skip_or_continue_loop1; left; reflexivity | apply done].
Qed.

Theorem setup_actor_advances_index ge ve te k m i :
  PTree.get _i te = Some (ConfigTask.vord i) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup Sskip (setup_actor_k k) ve te m)
    (Clight.State linked_setup setup_actor_loop (setup_group_k k) ve (PTree.set _i (ConfigTask.vord (i + 1)) te) m).
Proof.
  intro Has. unfold setup_actor_k. eapply next; [apply ClightLocal.step_skip_or_continue_loop1; left; reflexivity |].
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord (i + 1)) |].
  - eapply eval_Ebinop with (v1 := ConfigTask.vord i) (v2 := Vint Int.one).
    + now apply eval_Etempvar.
    + apply eval_Econst_int.
    + change (Some (Vint (Int.add (Int.repr i) (Int.repr 1))) = Some (Vint (Int.repr (i + 1)))).
      now rewrite add_repr.
  - eapply next; [apply ClightLocal.step_skip_loop2 | apply done].
Qed.

Theorem setup_group_advances_index ge ve te k m g :
  PTree.get _group te = Some (size_word g) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_setup setup_group_next (setup_group_increment_k k) ve te m)
    (Clight.State linked_setup setup_groups (setup_groups_k k) ve (PTree.set _group (size_word (g + 1)) te) m).
Proof.
  intro Has. rewrite setup_group_control_generated. unfold setup_group_increment_k.
  eapply next; [apply ClightLocal.step_set with (v := size_word (g + 1)) |].
  - eapply eval_Ebinop with (v1 := size_word g) (v2 := Vint Int.one).
    + now apply eval_Etempvar.
    + apply eval_Econst_int.
    + change (Some (Vlong (Int64.add (Int64.repr g) (Int64.repr 1))) = Some (Vlong (Int64.repr (g + 1)))).
      now rewrite add64_repr.
  - eapply next; [apply ClightLocal.step_skip_loop2 | apply done].
Qed.
