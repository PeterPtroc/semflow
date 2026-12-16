From Coq Require Import Lia List Relation_Operators.
From VST.floyd Require Import proofauto unfold_data_at.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Errors Maps.
From SemFlow Require Import ConfigClight ConfigCompareMemory ConfigOwned ConfigReadStart MainReadParser ProcessCore ProductionExecution
  ProductionReaderCompare ProductionReaderDelay ProductionReaderEntry ProductionReaderTaskControl ProductionReaderTaskId.
From SemFlow Require ClightLocal ClightStackInit ConfigLibc ConfigTask ConfigWords ProcessInput ProgramLink
  ProductionDiagnostics ScalarStore WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition task_id_member := Efield (Ederef (Ebinop Cop.Oadd
  (Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _tasks (tarray t_task 100))
  (Etempvar _i tulong) (tptr t_task)) t_task) _id uchar_ptr.
Definition task_search_guard := Ssequence (Sset _t'15 task_count_expr)
  (Sifthenelse (Ebinop Cop.Olt (Etempvar _i tulong) (Etempvar _t'15 tulong) tint) Sskip Sbreak).
Definition task_search_compare := Ssequence (Sset _t'14 task_id_member)
  (Scall (Some _t'6) (Evar _strcmp (Tfunction [uchar_ptr; uchar_ptr] tint cc_default))
    [Etempvar _t'14 uchar_ptr; Etempvar _id uchar_ptr]).
Definition task_search_hit := task_diagnostic ConfigTask.Duplicate 18.
Definition task_search_test := task_type_test _t'6 task_search_hit Sskip.
Definition task_search_one := Ssequence task_search_compare task_search_test.
Definition task_search_body := Ssequence task_search_guard task_search_one.
Definition task_search_next := Sset _i (Ebinop Cop.Oadd (Etempvar _i tulong) (Econst_int Int.one tint) tulong).
Definition task_search_loop := Sloop task_search_body task_search_next.
Definition task_copy_tail := match task_search with Ssequence _ tail => tail | _ => Sskip end.
Definition task_search_k k := Clight.Kseq task_copy_tail k.
Definition task_search_body_k k := Clight.Kloop1 task_search_body task_search_next (task_search_k k).
Definition task_search_cmp_k ve te k := Clight.Kcall (Some _t'6) linked_task ve te (Clight.Kseq task_search_test (task_search_body_k k)).

Theorem task_search_generated : task_search = Ssequence
  (Ssequence (Sset _i (Ecast (Econst_int Int.zero tint) tulong)) task_search_loop) task_copy_tail.
Proof. reflexivity. Qed.

Local Lemma task_enters_search ge ve te k m :
  ClightStackInit.ordinary_steps ge (Clight.State linked_task task_search k ve te m)
    (Clight.State linked_task task_search_loop (task_search_k k) ve (PTree.set _i (size_word 0) te) m).
Proof.
  rewrite task_search_generated. unfold task_search_k. do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set, eval_Ecast with (v1 := Vint Int.zero); [constructor | reflexivity] |].
  eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition task_search_index_exit k ve te m more :=
  if more : bool then Clight.State linked_task task_search_one (task_search_body_k k) ve te m
  else Clight.State linked_task task_copy_tail k ve te m.

Local Lemma task_search_tests_index program ve te k m b ofs i count :
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) -> PTree.get _i te = Some (size_word i) ->
  Mem.loadv Mint64 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word count) ->
  0 <= i <= count -> 0 <= count <= 100 ->
  ClightStackInit.ordinary_steps (Clight.globalenv program)
    (Clight.State linked_task task_search_loop (task_search_k k) ve te m)
    (task_search_index_exit k ve (PTree.set _t'15 (size_word count) te) m (Z.ltb i count)).
Proof.
  intros Linked Config Index Load Bounds Extent. unfold task_search_loop at 1. unfold task_search_body_k.
  eapply next; [apply ClightLocal.step_loop |]. unfold task_search_body at 1.
  eapply next; [apply ClightLocal.step_seq |]. unfold task_search_guard at 1.
  eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_set with (v := size_word count) |].
  { exact (task_eval_count program ve te m b ofs count Linked Config Load). }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Z.ltb i count) (v1 := Val.of_bool (Z.ltb i count)).
    + eapply eval_Ebinop with (v1 := size_word i) (v2 := size_word count).
      * apply eval_Etempvar. now rewrite PTree.gso by discriminate.
      * apply eval_Etempvar, PTree.gss.
      * change (Some (Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr count))) = Some (Val.of_bool (Z.ltb i count))).
        unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia.
        destruct (zlt i count) as [Less | No].
        -- apply Z.ltb_lt in Less. now rewrite Less.
        -- assert (Test : Z.ltb i count = false) by (apply Z.ltb_ge; lia). now rewrite Test.
    + destruct (Z.ltb i count); reflexivity.
  - destruct (Z.ltb i count).
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
    + eapply next; [apply ClightLocal.step_break_seq |]. eapply next; [apply ClightLocal.step_break_loop1 |].
      eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition task_search_offset ofs i := Ptrofs.add ofs (Ptrofs.repr (680 + 24 * i)).

Theorem linked_task_search_layout : match ProgramLink.linked with Some program =>
  let ge := Clight.globalenv program in
  (match PTree.get _Config (genv_cenv ge) with
   | Some co => Ctypes.field_offset ge _tasks (co_members co) = OK (680, Full)
   | None => False
   end) /\
  (match PTree.get _Task (genv_cenv ge) with
   | Some co => Ctypes.field_offset ge _id (co_members co) = OK (0, Full)
   | None => False
   end) /\ @Ctypes.sizeof ge t_task = 24 /\
  PTree.get _strcmp (prog_defmap program) = Some (Gfun strcmp_external)
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma task_search_evaluates_id program ve te m b ofs i text :
  ProgramLink.linked = Some program -> 0 <= i < 100 ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _i te = Some (size_word i) ->
  Mem.loadv Mptr m (Vptr b (task_search_offset ofs i)) = Some text ->
  Clight.eval_expr (Clight.globalenv program) ve te m task_id_member text.
Proof.
  intros Linked Index Cfg Idx Load. set (ge := Clight.globalenv program) in *.
  pose proof linked_task_search_layout as Layout. rewrite Linked in Layout. fold ge in Layout.
  destruct Layout as (Config & Task & Size & _).
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:CfgComposite; [|contradiction].
  destruct (PTree.get _Task (genv_cenv ge)) as [cto|] eqn:TaskComposite; [|contradiction].
  set (base := Ptrofs.add ofs (Ptrofs.repr 680)).
  set (dest := task_search_offset ofs i) in *.
  unfold task_id_member. eapply eval_Elvalue with (loc := b) (ofs := dest) (bf := Full).
  - replace dest with (Ptrofs.add dest (Ptrofs.repr 0)) at 1 by apply Ptrofs.add_zero.
    eapply eval_Efield_struct with (ofs := dest) (co := cto) (delta := 0); [|reflexivity | exact TaskComposite | exact Task].
    eapply eval_Elvalue with (loc := b) (ofs := dest) (bf := Full); [|apply deref_loc_copy; reflexivity].
    apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b base) (v2 := size_word i).
    + eapply eval_Elvalue with (loc := b) (ofs := base) (bf := Full).
      * eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 680);
          [now apply ProductionReaderTaskControl.task_struct_eval | reflexivity | exact CfgComposite | exact Config].
      * apply deref_loc_reference. reflexivity.
    + now apply eval_Etempvar.
    + change (Some (Vptr b (Ptrofs.add base (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge t_task)) (Ptrofs.of_int64 (Int64.repr i))))) = Some (Vptr b dest)).
      rewrite Size. unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
      unfold dest, task_search_offset, base. now rewrite ptrofs_mul_repr, Ptrofs.add_assoc, ptrofs_add_repr.
  - eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact Load].
Qed.

Local Lemma task_search_requests_compare program ve te k m b ofs i stored incoming :
  ProgramLink.linked = Some program -> 0 <= i < 100 -> isptr stored -> isptr incoming ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _i te = Some (size_word i) ->
  PTree.get _id te = Some incoming -> PTree.get _strcmp ve = None ->
  Mem.loadv Mptr m (Vptr b (task_search_offset ofs i)) = Some stored ->
  ClightStackInit.ordinary_steps (Clight.globalenv program) (Clight.State linked_task task_search_one (task_search_body_k k) ve te m)
    (strcmp_request stored incoming (task_search_cmp_k ve (PTree.set _t'14 stored te) k) m).
Proof.
  intros Linked Index Stored Incoming Cfg Idx Id Shadow Load. set (ge := Clight.globalenv program) in *.
  pose proof linked_task_search_layout as Layout. rewrite Linked in Layout.
  destruct Layout as (_ & _ & _ & Site).
  destruct (defmap_callable _ _ _ Site) as (fn & Symbol & Found). fold ge in Symbol, Found.
  unfold task_search_one, task_search_compare. do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := stored) |].
  { exact (task_search_evaluates_id program ve te m b ofs i stored Linked Index Cfg Idx Load). }
  eapply next; [apply ClightLocal.step_skip_seq |]. unfold task_search_cmp_k, strcmp_request.
  eapply next; [|apply done]. eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := stored).
    + apply eval_Etempvar, PTree.gss.
    + destruct stored; try contradiction; reflexivity.
    + eapply eval_Econs with (v1 := incoming).
      * apply eval_Etempvar. now rewrite PTree.gso by discriminate.
      * destruct incoming; try contradiction; reflexivity.
      * constructor.
  - exact Found.
Qed.

Definition task_search_reply stored r te := PTree.set _t'6 (Vint r) (PTree.set _t'14 stored te).
Definition task_search_comparison_exit k ve te m i equal :=
  if equal : bool then Clight.State linked_task task_search_hit (task_search_body_k k) ve te m
  else Clight.State linked_task task_search_loop (task_search_k k) ve (PTree.set _i (size_word (i + 1)) te) m.

Local Lemma task_search_uses_comparison ge ve te k m stored r i :
  0 <= i < 100 -> PTree.get _i te = Some (size_word i) ->
  ClightStackInit.ordinary_steps ge (Clight.Returnstate (Vint r) (task_search_cmp_k ve (PTree.set _t'14 stored te) k) m)
    (task_search_comparison_exit k ve (task_search_reply stored r te) m i (Int.eq r Int.zero)).
Proof.
  intros Bounds Index. unfold task_search_cmp_k. eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |]. unfold task_search_test, task_type_test. eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := Int.eq r Int.zero) (v1 := Val.of_bool (Int.eq r Int.zero)).
    + eapply eval_Ebinop with (v1 := Vint r) (v2 := Vint Int.zero); [apply eval_Etempvar, PTree.gss | constructor | reflexivity].
    + destruct (Int.eq r Int.zero); reflexivity.
  - unfold task_search_comparison_exit. destruct (Int.eq r Int.zero); [apply done |].
    unfold task_search_body_k. eapply next; [apply ClightLocal.step_skip_or_continue_loop1; left; reflexivity |].
    eapply next; [apply ClightLocal.step_set with (v := size_word (i + 1)) |].
    { unfold task_search_next. eapply eval_Ebinop with (v1 := size_word i) (v2 := Vint Int.one).
      - apply eval_Etempvar. cbn [Clight.set_opttemp]. now rewrite !PTree.gso by discriminate.
      - constructor.
      - change (Some (Vlong (Int64.add (Int64.repr i) Int64.one)) = Some (size_word (i + 1))).
        unfold Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
    eapply next; [apply ClightLocal.step_skip_loop2 | apply done].
Qed.

Definition task_search_resources cfg entries target bytes R :=
  (ConfigTask.task_table entries cfg * ConfigTask.task_texts entries * cstring Tsh bytes target * R)%logic.
Definition task_stored_id entries i := id_pointer (ConfigTask.entry_location (Znth i entries)).

Lemma task_search_loads_owned_id jm b ofs i entry (R : mpred) :
  (data_at Tsh t_task (task_repr entry) (task_addr (Vptr b ofs) i) * R)%logic (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) (Vptr b (task_search_offset ofs i)) = Some (id_pointer (id_storage entry)).
Proof.
  set (cfg := Vptr b ofs). set (slot := task_addr cfg i).
  set (ptr := id_pointer (id_storage entry)). intro Own.
  assert (Fit : field_compatible t_config (one_task i) cfg).
  { pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Ptr.
    unfold slot, task_addr, field_address in Ptr. destruct (field_compatible_dec t_config (one_task i) cfg);
      [assumption | exfalso; exact (proj1 Ptr)]. }
  assert (FieldOnly : data_at Tsh t_task (task_repr entry) slot |--
    (field_at Tsh t_task [StructField _id] ptr slot * VST.msl.seplog.TT)%logic).
  { unfold_data_at (data_at Tsh t_task (task_repr entry) slot).
    cbn [task_repr fst snd]. fold ptr.
    rewrite SeparationLogic.derives_eq. intros phi (left & right & Joined & Id & _).
    exists left, right. exact (conj Joined (conj Id I)). }
  assert (Field : (field_at Tsh t_task [StructField _id] ptr slot * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. sep_apply FieldOnly. cancel. }
  pose proof (WritevMemory.from_frame jm _ _ VST.msl.seplog.TT (field_at_local_facts Tsh t_task [StructField _id] _ _) Field)
    as (part & rest & _ & [FieldFit _] & _).
  assert (Address : field_address t_task [StructField _id] slot = Vptr b (task_search_offset ofs i)).
  { rewrite field_compatible_field_address by exact FieldFit.
    change (nested_field_offset t_task [StructField _id]) with 0.
    unfold slot, task_addr. rewrite field_compatible_field_address by exact Fit.
    change (nested_field_offset t_config (one_task i)) with (680 + 24 * i).
    unfold cfg, task_search_offset, offset_val. now rewrite Ptrofs.add_zero. }
  rewrite field_at_data_at, Address in Field.
  exact (ScalarStore.load_owned_scalar jm uchar_ptr Mptr _ _ VST.msl.seplog.TT ptr
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Field).
Qed.

Local Lemma task_search_owned_entry jm b ofs entries i target bytes R :
  0 <= i < Zlength entries ->
  task_search_resources (Vptr b ofs) entries target bytes R (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) (Vptr b (task_search_offset ofs i)) = Some (task_stored_id entries i) /\
  compare_resources Tsh Tsh (task_stored_id entries i) target (ConfigTask.key (Znth i entries)) bytes VST.msl.seplog.TT (m_phi jm).
Proof.
  intros Index Own. unfold task_search_resources, ConfigTask.task_table in Own.
  set (cfg := Vptr b ofs) in *.
  set (entry := Znth i entries) in *.
  set (slot := task_addr cfg i) in *.
  rewrite (ConfigTask.table_entry entries cfg i Index) in Own. fold entry slot in Own.
  split.
  - change (task_stored_id entries i) with (id_pointer (id_storage (ConfigTask.slot entry))).
    apply (task_search_loads_owned_id jm b ofs i (ConfigTask.slot entry) VST.msl.seplog.TT).
    fold cfg slot. eapply WritevMemory.use_derives; [|exact Own].
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - rewrite (ConfigTask.entry_at_index entries i Index) in Own. fold entry in Own.
    eapply WritevMemory.use_derives; [|exact Own]. unfold ConfigTask.entry_text, compare_resources, task_stored_id, entry.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Definition task_search_exit k ve te m (found : option Z) :=
  match found with
  | Some _ => Clight.State linked_task task_search_hit (task_search_body_k k) ve te m
  | None => Clight.State linked_task task_copy_tail k ve te m
  end.

(* The induction follows the concrete run. Only a nonzero reply permits a
   recursive call. In that case the unscanned portion decreases by one. *)
Theorem fair_reader_task_search points program call run ep opened log ids jm k ve te b ofs entries target bytes R n :
  let cfg := Vptr b ofs in
  let cmp := ProcessInput.InputMemory (root_pid call) ProcessInput.CompareReaderStrings in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  PTree.get _strcmp ve = None -> PTree.get _config te = Some cfg -> PTree.get _id te = Some target ->
  Zlength entries <= 100 -> task_search_resources cfg entries target bytes R (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_task task_search k ve te (m_dry jm)) ->
  exists j te' found,
    reader_number_current call run ep opened log ids j (task_search_exit k ve te' (m_dry jm) found) /\
    reader_number_segment run n (List.repeat cmp (Z.to_nat (match found with Some i => i + 1 | None => Zlength entries end))) j /\
    PTree.get _config te' = Some cfg /\ PTree.get _id te' = Some target /\ PTree.get _type te' = PTree.get _type te /\
    (match found with
     | Some i => 0 <= i < Zlength entries /\ ConfigTask.already_scanned entries bytes i /\ ConfigTask.key (Znth i entries) = bytes
     | None => ~ In bytes (map ConfigTask.key entries)
     end).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Shadow Config Target Extent Own AtSearch.
  set (cfg := Vptr b ofs) in *. set (count := Zlength entries) in *.
  set (ge := Clight.globalenv program).
  set (cmp := ProcessInput.InputMemory (root_pid call) ProcessInput.CompareReaderStrings) in *.
  assert (Range : 0 <= count <= 100) by (split; [apply Zlength_nonneg | exact Extent]).
  assert (CountLoad : Mem.loadv Mint64 (m_dry jm) (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word count)).
  { apply (task_load_owned_count jm b ofs count VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Own]. unfold task_search_resources, ConfigTask.task_table, cfg. fold count.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  set (move := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  assert (Drain : forall fuel i te at_i,
    (Z.to_nat (count - i) <= fuel)%nat -> 0 <= i <= count -> ConfigTask.already_scanned entries bytes i ->
    PTree.get _config te = Some cfg -> PTree.get _id te = Some target -> PTree.get _i te = Some (size_word i) ->
    reader_number_current call run ep opened log ids at_i (Clight.State linked_task task_search_loop (task_search_k k) ve te (m_dry jm)) ->
    exists j te' found,
      reader_number_current call run ep opened log ids j (task_search_exit k ve te' (m_dry jm) found) /\
      reader_number_segment run at_i (List.repeat cmp (Z.to_nat (match found with Some hit => hit - i + 1 | None => count - i end))) j /\
      PTree.get _config te' = Some cfg /\ PTree.get _id te' = Some target /\ PTree.get _type te' = PTree.get _type te /\
      (match found with
       | Some hit => i <= hit < count /\ ConfigTask.already_scanned entries bytes hit /\ ConfigTask.key (Znth hit entries) = bytes
       | None => ~ In bytes (map ConfigTask.key entries)
       end)).
  { intro fuel. induction fuel as [fuel IH] using (well_founded_induction lt_wf).
    intros i temps at_i Budget Bounds Scanned Cfg Id Index Root.
    pose proof (task_search_tests_index program ve temps k (m_dry jm) b ofs i count Linked Cfg Index CountLoad Bounds Range) as Guard.
    set (checked := PTree.set _t'15 (size_word count) temps) in *.
    assert (Cfg' : PTree.get _config checked = Some cfg) by (unfold checked; now rewrite PTree.gso by discriminate).
    assert (Id' : PTree.get _id checked = Some target) by (unfold checked; now rewrite PTree.gso by discriminate).
    assert (Type' : PTree.get _type checked = PTree.get _type temps) by (unfold checked; apply PTree.gso; discriminate).
    assert (Index' : PTree.get _i checked = Some (size_word i)) by (unfold checked; now rewrite PTree.gso by discriminate).
    destruct (Z.ltb i count) eqn:Test.
    2: { apply Z.ltb_ge in Test. assert (AtEnd : i = count) by lia. subst i.
         destruct (move _ _ _ Linked Exec Fairly Guard Root) as (j & End & Events).
         exists j, checked, None. refine (conj End (conj _ (conj Cfg' (conj Id' (conj Type' (ConfigTask.scanned_all _ _ Scanned)))))).
         now rewrite Z.sub_diag. }
    apply Z.ltb_lt in Test.
    assert (Slot : 0 <= i < count) by lia.
    assert (Physical : 0 <= i < 100) by lia.
    destruct (move _ _ _ Linked Exec Fairly Guard Root) as (guarded & AtCompare & ToGuard).
    destruct (task_search_owned_entry jm b ofs entries i target bytes R Slot Own) as (Load & Owned).
    set (stored := task_stored_id entries i) in *.
    destruct (ConfigCompareMemory.compare_owned_strings _ _ _ _ _ _ _ _ readable_share_top readable_share_top Owned) as (_ & DryTarget).
    assert (Stored : isptr stored) by (unfold stored, task_stored_id, id_pointer; exact I).
    assert (Incoming : isptr target) by (destruct target; exact I || exact DryTarget).
    pose proof (task_search_requests_compare program ve checked k (m_dry jm) b ofs i stored target
      Linked Physical Stored Incoming Cfg' Index' Id' Shadow Load) as Request.
    destruct (move _ _ _ Linked Exec Fairly Request AtCompare) as (pending & (Pending & Frame) & ToCompare).
    destruct (fair_reader_strcmp_reply points program call run ep opened log ids jm stored target _ Tsh Tsh _ _ _ pending
      Linked Exec Fairly Owner readable_share_top readable_share_top Owned Pending Frame)
      as (replied & r & Later & AtReply & ReplyFrame & In & Out & Events & Compared).
    assert (Reply : reader_number_segment run pending [cmp] replied) by exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Events))).
    pose proof (task_search_uses_comparison ge ve checked k (m_dry jm) stored r i Physical Index') as Branch.
    destruct (move _ _ replied Linked Exec Fairly Branch (conj AtReply ReplyFrame)) as (branch & AtBranch & Branched).
    assert (Step : reader_number_segment run at_i [cmp] branch).
    { refine (ProductionReaderDelay.reader_number_append run at_i guarded branch [] _ ToGuard _).
      refine (ProductionReaderDelay.reader_number_append run guarded pending branch [] _ ToCompare _).
      exact (ProductionReaderDelay.reader_number_append run pending replied branch [cmp] [] Reply Branched). }
    set (reply := task_search_reply stored r checked) in *.
    assert (CfgR : PTree.get _config reply = Some cfg) by (unfold reply, task_search_reply; now rewrite !PTree.gso by discriminate).
    assert (IdR : PTree.get _id reply = Some target) by (unfold reply, task_search_reply; now rewrite !PTree.gso by discriminate).
    assert (TypeR : PTree.get _type reply = PTree.get _type temps).
    { unfold reply, task_search_reply. rewrite !PTree.gso by discriminate. exact Type'. }
    destruct (Int.eq r Int.zero) eqn:Match.
    - apply Int.same_if_eq in Match. exists branch, reply, (Some i).
      refine (conj AtBranch (conj _ (conj CfgR (conj IdR (conj TypeR (conj (conj (Z.le_refl i) Test) (conj Scanned (proj1 Compared Match)))))))).
      replace (i - i + 1) with 1 by lia. exact Step.
    - set (more := PTree.set _i (size_word (i + 1)) reply) in *.
      assert (Diff : ConfigTask.key (Znth i entries) <> bytes).
      { intro Same. rewrite (proj2 Compared Same), Int.eq_true in Match. discriminate. }
      assert (Fuel : (Z.to_nat (count - (i + 1)) < fuel)%nat) by lia.
      destruct (IH _ Fuel (i + 1) more branch (Nat.le_refl _) ltac:(lia) (ConfigTask.scanned_successor _ _ _ Scanned Diff)
        ltac:(unfold more; now rewrite PTree.gso by discriminate) ltac:(unfold more; now rewrite PTree.gso by discriminate)
        (PTree.gss _ _ _) AtBranch) as (j & out & found & End & Rest & CfgEnd & IdEnd & TypeEnd & Verdict).
      exists j, out, found. refine (conj End (conj _ (conj CfgEnd (conj IdEnd (conj _ _))))).
      + pose proof (ProductionReaderDelay.reader_number_append run at_i branch j [cmp] _ Step Rest) as Path.
        destruct found as [hit|].
        * destruct Verdict as (Where & _). replace (Z.to_nat (hit - i + 1)) with (S (Z.to_nat (hit - (i + 1) + 1))) by lia. exact Path.
        * replace (Z.to_nat (count - i)) with (S (Z.to_nat (count - (i + 1)))) by lia. exact Path.
      + rewrite TypeEnd. unfold more. rewrite PTree.gso by discriminate. exact TypeR.
      + destruct found as [hit|]; [|exact Verdict]. cbn in Verdict |- *.
        destruct Verdict as (Where & Other). split; [lia | exact Other]. }
  destruct (move _ _ n Linked Exec Fairly (task_enters_search ge ve te k (m_dry jm)) AtSearch) as (started & Started & Prefix).
  set (initial := PTree.set _i (size_word 0) te) in *.
  destruct (Drain (Z.to_nat count) 0 initial started ltac:(lia) ltac:(lia) ltac:(unfold ConfigTask.already_scanned; lia)
    ltac:(unfold initial; now rewrite PTree.gso by discriminate) ltac:(unfold initial; now rewrite PTree.gso by discriminate)
    (PTree.gss _ _ _) Started) as (j & out & found & End & Rest & CfgEnd & IdEnd & TypeEnd & Verdict).
  assert (Preserved : PTree.get _type out = PTree.get _type te).
  { rewrite TypeEnd. unfold initial. apply PTree.gso. discriminate. }
  exists j, out, found. refine (conj End (conj _ (conj CfgEnd (conj IdEnd (conj Preserved Verdict))))).
  refine (ProductionReaderDelay.reader_number_append run n started j [] _ Prefix _).
  destruct found as [i|]; now rewrite Z.sub_0_r in Rest.
Qed.
