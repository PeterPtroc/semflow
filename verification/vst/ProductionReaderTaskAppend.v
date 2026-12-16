From Coq Require Import Lia List Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto nested_loadstore.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Errors Maps Memdata.
From SemFlow Require Import ConfigClight ConfigHeapCalls ConfigNumber ConfigNumberCall ConfigOwned ConfigReadStart
  ProcessCore ProductionConfigImage ProductionExecution ProductionReaderDelay ProductionReaderEntry ProductionReaderTaskControl
  ProductionReaderTaskNumbers ProductionReaderTaskId ProductionReaderTaskSearch ProductionReaderTaskCopy.
From SemFlow Require ClightLocal ClightStackInit ConfigReadStack ConfigTask ConfigWords ProcessInput ProgramLink
  ProductionDiagnostics Protocol ScalarFieldStore ScalarStore WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition append_base_a := Sset _t'8 (Ecast (Econst_int Int.zero tint) tuint).
Definition append_group_zero := Ederef (Ebinop Cop.Oadd
  (Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _group_count (tarray tuint 4))
  (Econst_int Int.zero tint) (tptr tuint)) tuint.
Definition append_base_b := Ssequence (Sset _t'13 append_group_zero) (Sset _t'8 (Ecast (Etempvar _t'13 tuint) tuint)).
Definition append_base := Ssequence (task_type_test _type append_base_a append_base_b)
  (Sset _first (Ecast (Etempvar _t'8 tuint) tulong)).
Definition append_slot_expr := Ebinop Cop.Oadd
  (Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _tasks (tarray t_task 100))
  (Etempvar _t'12 tulong) (tptr t_task).
Definition append_select := Ssequence (Sset _t'12 task_count_expr) (Sset _task append_slot_expr).
Definition append_field field ty := Efield (Ederef (Etempvar _task (tptr t_task)) t_task) field ty.
Definition append_id := Sassign (append_field _id uchar_ptr) (Etempvar _copy uchar_ptr).
Definition append_type := Sassign (append_field _type tint) (Etempvar _type tint).
Definition append_value := Ssequence (Sset _t'11 (Evar _value tint))
  (Sassign (append_field _value tint) (Etempvar _t'11 tint)).
Definition append_producer_expr := Ebinop Cop.Osub
  (Ebinop Cop.Oadd (Etempvar _first tulong) (Ecast (Etempvar _t'10 tint) tulong) tulong) (Econst_int Int.one tint) tulong.
Definition append_producer := Ssequence (Sset _t'10 (Evar _producer tint)) (Sassign (append_field _producer tulong) append_producer_expr).
Definition append_increment := Ssequence (Sset _t'9 task_count_expr)
  (Sassign task_count_expr (Ebinop Cop.Oadd (Etempvar _t'9 tulong) (Econst_int Int.one tint) tulong)).
Definition append_writes := Ssequence append_id (Ssequence append_type (Ssequence append_value (Ssequence append_producer
  (Ssequence append_increment id_bad)))).

Theorem task_append_generated : task_append_tail = Ssequence append_base (Ssequence append_select append_writes).
Proof. reflexivity. Qed.

Definition appended_task a bytes lane pa ordinal value := ConfigTask.entry
  (task_fields a (ConfigTask.vord (ConfigTask.lane_index lane)) (ConfigTask.vord value)
    (size_word (ConfigTask.producer_base pa lane + ordinal - 1))) bytes.

Local Lemma append_field_compatible p field :
  field_compatible t_task [] p -> in_members field (co_members (get_co _Task)) ->
  field_compatible t_task [StructField field] p.
Proof. intros Fit Member. apply (proj2 (field_compatible_cons _ _ [] _)). exact (conj Member Fit). Qed.

Local Lemma task_slot_address cfg i : field_compatible t_config (one_task i) cfg ->
  task_addr cfg i = offset_val (680 + 24 * i) cfg.
Proof.
  intro Fit. unfold task_addr. rewrite field_compatible_field_address by exact Fit.
  reflexivity.
Qed.

Local Lemma task_slot_compatible jm entries cfg R :
  0 <= Zlength entries < 100 ->
  (ConfigTask.table_unused entries cfg * R)%logic (m_phi jm) -> field_compatible t_config (one_task (Zlength entries)) cfg.
Proof.
  intros Room Own. rewrite (ConfigTask.unused_first _ _ Room) in Own.
  assert (Slot : (data_at_ Tsh t_task (task_addr cfg (Zlength entries)) * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  unfold data_at_, task_addr in Slot.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Slot) as Fit.
  unfold field_address in Fit. if_tac in Fit; [assumption | exfalso; exact (proj1 Fit)].
Qed.

Definition slot_attach z ofs := Ptrofs.add ofs (Ptrofs.repr z).

(* Each store uses the generic field ramification theorem. Its restored
   data_at retains the previous writes and the frame of the free slots. *)
Local Lemma task_slot_stores jm b ofs a lane pa ordinal value R :
  (data_at_ Tsh t_task (Vptr b ofs) * R)%logic (m_phi jm) ->
  exists id_written type_written value_written after,
    Mem.storev Mptr (m_dry jm) (Vptr b ofs) (id_pointer a) = Some (m_dry id_written) /\
    Mem.storev Mint32 (m_dry id_written) (Vptr b (slot_attach 8 ofs)) (ConfigTask.vord (ConfigTask.lane_index lane)) = Some (m_dry type_written) /\
    Mem.storev Mint32 (m_dry type_written) (Vptr b (slot_attach 12 ofs)) (ConfigTask.vord value) = Some (m_dry value_written) /\
    Mem.storev Mint64 (m_dry value_written) (Vptr b (slot_attach 16 ofs))
      (size_word (ConfigTask.producer_base pa lane + ordinal - 1)) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (exists repr, (data_at Tsh t_task repr (Vptr b ofs) * R)%logic (m_phi type_written)) /\
    (exists repr, (data_at Tsh t_task repr (Vptr b ofs) * R)%logic (m_phi value_written)) /\
    (data_at Tsh t_task (task_repr (ConfigTask.slot (appended_task a [] lane pa ordinal value))) (Vptr b ofs) * R)%logic (m_phi after).
Proof.
  intro Own. unfold data_at_ in Own.
  set (addr := Vptr b ofs) in *.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  assert (IdFit : field_compatible t_task [StructField _id] addr) by (apply append_field_compatible; [exact Fit | vm_compute; intuition congruence]).
  assert (TypeFit : field_compatible t_task [StructField _type] addr) by (apply append_field_compatible; [exact Fit | vm_compute; intuition congruence]).
  assert (ValueFit : field_compatible t_task [StructField _value] addr) by (apply append_field_compatible; [exact Fit | vm_compute; intuition congruence]).
  assert (ProducerFit : field_compatible t_task [StructField _producer] addr) by (apply append_field_compatible; [exact Fit | vm_compute; intuition congruence]).
  set (ty := ConfigTask.vord (ConfigTask.lane_index lane)) in *.
  set (vl := ConfigTask.vord value) in *.
  set (pd := size_word (ConfigTask.producer_base pa lane + ordinal - 1)) in *.
  destruct (@ScalarFieldStore.store_owned_scalar_field ConfigWords.CompSpecs jm t_task [StructField _id] Mptr _
    (id_pointer a) (id_pointer a) addr R IdFit eq_refl eq_refl (JMeq_refl _) I
    (decode_encode_val_general (id_pointer a) Mptr Mptr) Own) as (m1 & S1 & G1 & O1).
  destruct (@ScalarFieldStore.store_owned_scalar_field ConfigWords.CompSpecs m1 t_task [StructField _type] Mint32 _
    ty ty addr R TypeFit eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general ty Mint32 Mint32) O1)
    as (m2 & S2 & G2 & O2).
  destruct (@ScalarFieldStore.store_owned_scalar_field ConfigWords.CompSpecs m2 t_task [StructField _value] Mint32 _
    vl vl addr R ValueFit eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general vl Mint32 Mint32) O2)
    as (m3 & S3 & G3 & O3).
  destruct (@ScalarFieldStore.store_owned_scalar_field ConfigWords.CompSpecs m3 t_task [StructField _producer] Mint64 _
    pd pd addr R ProducerFit eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general pd Mint64 Mint64) O3)
    as (after & S4 & G4 & Post).
  rewrite field_compatible_field_address in S1, S2, S3, S4 by assumption.
  change (nested_field_offset t_task [StructField _id]) with 0 in S1.
  unfold addr in S1. rewrite offset_val_zero_Vptr in S1.
  exists m1, m2, m3, after. refine (conj S1 (conj S2 (conj S3 (conj S4 (conj _ (conj _ (conj _ Post))))))).
  - congruence.
  - eexists; exact O2.
  - eexists; exact O3.
Qed.

Local Lemma eval_append_group_zero program ve te m b ofs pa :
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) ->
  Mem.loadv Mint32 m (Vptr b (task_group_offset ofs Protocol.A)) = Some (ConfigTask.vord pa) ->
  Clight.eval_expr (Clight.globalenv program) ve te m append_group_zero (ConfigTask.vord pa).
Proof.
  intros Linked Config Load. set (ge := Clight.globalenv program) in *.
  pose proof linked_task_config_layout as Layout. rewrite Linked in Layout. fold ge in Layout.
  unfold task_config_layout in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  set (base := Ptrofs.add ofs (Ptrofs.repr 4)) in *.
  unfold append_group_zero. eapply eval_Elvalue with (loc := b) (ofs := base) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b base) (v2 := Vint Int.zero).
    + eapply eval_Elvalue with (loc := b) (ofs := base) (bf := Full).
      * eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 4);
        [now apply ProductionReaderTaskControl.task_struct_eval | reflexivity | exact Composite | exact (proj2 Layout)].
      * apply deref_loc_reference. reflexivity.
    + constructor.
    + change (Some (Vptr b (Ptrofs.add base Ptrofs.zero)) = Some (Vptr b base)). now rewrite Ptrofs.add_zero.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity |].
    unfold task_group_offset in Load. change (Ptrofs.repr (4 * ConfigTask.lane_index Protocol.A)) with Ptrofs.zero in Load.
    now rewrite Ptrofs.add_zero in Load.
Qed.

Local Lemma eval_append_slot program ve te m b ofs i :
  ProgramLink.linked = Some program -> 0 <= i < 100 ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _t'12 te = Some (size_word i) ->
  Clight.eval_expr (Clight.globalenv program) ve te m append_slot_expr (Vptr b (task_search_offset ofs i)).
Proof.
  intros Linked Index Cfg Idx. set (ge := Clight.globalenv program) in *.
  pose proof linked_task_search_layout as Layout. rewrite Linked in Layout. fold ge in Layout.
  destruct Layout as (Config & _ & Size & _).
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  set (base := Ptrofs.add ofs (Ptrofs.repr 680)).
  unfold append_slot_expr. eapply eval_Ebinop with (v1 := Vptr b base) (v2 := size_word i).
  - eapply eval_Elvalue with (loc := b) (ofs := base) (bf := Full).
    + eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 680);
      [now apply ProductionReaderTaskControl.task_struct_eval | reflexivity | exact Composite | exact Config].
    + apply deref_loc_reference. reflexivity.
  - now apply eval_Etempvar.
  - change (Some (Vptr b (Ptrofs.add base (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge t_task)) (Ptrofs.of_int64 (Int64.repr i))))) = Some (Vptr b (task_search_offset ofs i))).
    rewrite Size. unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
    unfold task_search_offset, base. now rewrite ptrofs_mul_repr, Ptrofs.add_assoc, ptrofs_add_repr.
Qed.

Definition append_base_temps lane pa te :=
  let base := ConfigTask.producer_base pa lane in
  let t := match lane with Protocol.A => te | Protocol.B => PTree.set _t'13 (ConfigTask.vord pa) te end in
  PTree.set _first (size_word base) (PTree.set _t'8 (ConfigTask.vord base) t).
Definition task_append_temps b ofs i lane pa te :=
  PTree.set _task (Vptr b (task_search_offset ofs i)) (PTree.set _t'12 (size_word i) (append_base_temps lane pa te)).

Local Lemma task_append_calculates_base program ve te k m b ofs lane pa :
  ProgramLink.linked = Some program -> 1 <= pa <= 8 ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  (lane = Protocol.B -> Mem.loadv Mint32 m (Vptr b (task_group_offset ofs Protocol.A)) = Some (ConfigTask.vord pa)) ->
  ClightStackInit.ordinary_steps (Clight.globalenv program)
    (Clight.State linked_task append_base (Clight.Kseq (Ssequence append_select append_writes) k) ve te m)
    (Clight.State linked_task (Ssequence append_select append_writes) k ve (append_base_temps lane pa te) m).
Proof.
  intros Linked Pa Config TypeReg Load. unfold append_base, task_type_test.
  eapply next; [apply ClightLocal.step_seq |]. eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := match lane with Protocol.A => true | Protocol.B => false end)
      (v1 := Val.of_bool (match lane with Protocol.A => true | Protocol.B => false end)).
    + eapply eval_Ebinop; [apply eval_Etempvar; exact TypeReg | constructor | destruct lane; reflexivity].
    + destruct lane; reflexivity.
  - assert (Cast : forall n, 0 <= n <= 8 -> Cop.sem_cast (ConfigTask.vord n) tuint tulong m = Some (size_word n)).
    { intros n Bound. change (Some (Vlong (Int64.repr (Int.unsigned (Int.repr n)))) = Some (size_word n)).
      now rewrite Int.unsigned_repr by rep_lia. }
    destruct lane.
    + unfold append_base_a. eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord 0); eapply eval_Ecast; [constructor | reflexivity] |].
      eapply next; [apply ClightLocal.step_skip_seq |].
      eapply next; [apply ClightLocal.step_set with (v := size_word 0); eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | apply Cast; lia] |].
      eapply next; [apply ClightLocal.step_skip_seq | apply done].
    + unfold append_base_b. eapply next; [apply ClightLocal.step_seq |].
      eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord pa) |].
      { exact (eval_append_group_zero program ve te m b ofs pa Linked Config (Load eq_refl)). }
      eapply next; [apply ClightLocal.step_skip_seq |].
      eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord pa); eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | reflexivity] |].
      eapply next; [apply ClightLocal.step_skip_seq |].
      eapply next; [apply ClightLocal.step_set with (v := size_word pa); eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | apply Cast; lia] |].
      eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Local Lemma task_append_prepares_slot program ve te k m b ofs lane pa i :
  ProgramLink.linked = Some program -> 1 <= pa <= 8 -> 0 <= i < 100 ->
  PTree.get _config te = Some (Vptr b ofs) -> PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  (lane = Protocol.B -> Mem.loadv Mint32 m (Vptr b (task_group_offset ofs Protocol.A)) = Some (ConfigTask.vord pa)) ->
  Mem.loadv Mint64 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word i) ->
  ClightStackInit.ordinary_steps (Clight.globalenv program) (Clight.State linked_task task_append_tail k ve te m)
    (Clight.State linked_task append_writes k ve (task_append_temps b ofs i lane pa te) m).
Proof.
  intros Linked Pa Room Cfg Lane Group Count. rewrite task_append_generated.
  eapply next; [apply ClightLocal.step_seq |].
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
  - exact (task_append_calculates_base program ve te k m b ofs lane pa Linked Pa Cfg Lane Group).
  - assert (Config : PTree.get _config (append_base_temps lane pa te) = Some (Vptr b ofs)) by
      (destruct lane; unfold append_base_temps; now rewrite !PTree.gso by discriminate).
    unfold append_select. do 2 (eapply next; [apply ClightLocal.step_seq |]).
    eapply next; [apply ClightLocal.step_set with (v := size_word i) |].
    { exact (task_eval_count program ve _ m b ofs i Linked Config Count). }
    eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [apply ClightLocal.step_set with (v := Vptr b (task_search_offset ofs i)) |].
    { apply eval_append_slot; [exact Linked | exact Room | | apply PTree.gss]. now rewrite PTree.gso by discriminate. }
    eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition task_append_layout (ge : Clight.genv) :=
  match PTree.get _Task (genv_cenv ge) with
  | Some co => forall field delta, In (field, delta) [(_id, 0); (_type, 8); (_value, 12); (_producer, 16)] ->
      Ctypes.field_offset ge field (co_members co) = OK (delta, Full)
  | None => False
  end.

Theorem linked_task_append_layout : match ProgramLink.linked with Some program =>
  task_append_layout (Clight.globalenv program) | None => False end.
Proof.
  vm_compute. intros field delta [E | [E | [E | [E | E]]]]; [inversion E; reflexivity .. | contradiction].
Qed.

Local Lemma eval_append_field program ve te m b ofs field ty delta :
  ProgramLink.linked = Some program -> PTree.get _task te = Some (Vptr b ofs) ->
  In (field, delta) [(_id, 0); (_type, 8); (_value, 12); (_producer, 16)] ->
  Clight.eval_lvalue (Clight.globalenv program) ve te m (append_field field ty) b (slot_attach delta ofs) Full.
Proof.
  intros Linked Task Field. pose proof linked_task_append_layout as Layout. rewrite Linked in Layout.
  unfold task_append_layout in Layout.
  destruct (PTree.get _Task (genv_cenv (Clight.globalenv program))) as [co|] eqn:Composite; [|contradiction].
  unfold append_field, slot_attach. eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := delta).
  - eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full).
    + apply eval_Ederef. now apply eval_Etempvar.
    + apply deref_loc_copy. reflexivity.
  - reflexivity.
  - exact Composite.
  - exact (Layout field delta Field).
Qed.

Local Lemma eval_append_count_target program ve te m b ofs :
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) ->
  Clight.eval_lvalue (Clight.globalenv program) ve te m task_count_expr b (Ptrofs.add ofs (Ptrofs.repr 32)) Full.
Proof.
  intros Linked Config. pose proof linked_task_config_layout as Layout. rewrite Linked in Layout.
  unfold task_config_layout in Layout.
  destruct (PTree.get _Config (genv_cenv (Clight.globalenv program))) as [co|] eqn:Composite; [|contradiction].
  unfold task_count_expr. eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 32).
  - now apply ProductionReaderTaskControl.task_struct_eval.
  - reflexivity.
  - exact Composite.
  - exact (proj1 Layout).
Qed.

Local Lemma eval_append_stack ge producer value te m x b n :
  PTree.get x (task_env producer value) = Some (b, tint) ->
  Mem.loadv Mint32 m (Vptr b Ptrofs.zero) = Some (ConfigTask.vord n) ->
  Clight.eval_expr ge (task_env producer value) te m (Evar x tint) (ConfigTask.vord n).
Proof.
  intros Slot Load. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_local.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load].
Qed.

Local Lemma eval_append_producer ge ve te m base ordinal :
  0 <= base <= 8 -> 1 <= ordinal <= 8 -> PTree.get _first te = Some (size_word base) ->
  PTree.get _t'10 te = Some (ConfigTask.vord ordinal) ->
  Clight.eval_expr ge ve te m append_producer_expr (size_word (base + ordinal - 1)).
Proof.
  intros Bound Ordinal Base Register. unfold append_producer_expr.
  eapply eval_Ebinop with (v1 := size_word (base + ordinal)) (v2 := Vint Int.one).
  - eapply eval_Ebinop with (v1 := size_word base) (v2 := size_word ordinal).
    + now apply eval_Etempvar.
    + eapply eval_Ecast with (v1 := ConfigTask.vord ordinal); [now apply eval_Etempvar |].
      change (Some (Vlong (Int64.repr (Int.signed (Int.repr ordinal)))) = Some (size_word ordinal)).
      now rewrite Int.signed_repr by rep_lia.
    + change (Some (Vlong (Int64.add (Int64.repr base) (Int64.repr ordinal))) = Some (size_word (base + ordinal))).
      unfold Int64.add. now rewrite !Int64.unsigned_repr by rep_lia.
  - constructor.
  - change (Some (Vlong (Int64.sub (Int64.repr (base + ordinal)) (Int64.repr 1))) = Some (size_word (base + ordinal - 1))).
    unfold Int64.sub. now rewrite !Int64.unsigned_repr by rep_lia.
Qed.

Local Lemma task_append_executes_writes program producer value_slot te k m m1 m2 m3 m4 m5 b ofs i a lane pa ordinal value :
  ProgramLink.linked = Some program -> 1 <= pa <= 8 -> 0 <= i < 100 -> 1 <= ordinal <= 8 ->
  PTree.get _config te = Some (Vptr b ofs) ->
  PTree.get _task te = Some (Vptr b (task_search_offset ofs i)) ->
  PTree.get _copy te = Some (id_pointer a) ->
  PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  PTree.get _first te = Some (size_word (ConfigTask.producer_base pa lane)) ->
  Mem.storev Mptr m (Vptr b (task_search_offset ofs i)) (id_pointer a) = Some m1 ->
  Mem.storev Mint32 m1 (Vptr b (slot_attach 8 (task_search_offset ofs i))) (ConfigTask.vord (ConfigTask.lane_index lane)) = Some m2 ->
  Mem.loadv Mint32 m2 (Vptr value_slot Ptrofs.zero) = Some (ConfigTask.vord value) ->
  Mem.storev Mint32 m2 (Vptr b (slot_attach 12 (task_search_offset ofs i))) (ConfigTask.vord value) = Some m3 ->
  Mem.loadv Mint32 m3 (Vptr producer Ptrofs.zero) = Some (ConfigTask.vord ordinal) ->
  Mem.storev Mint64 m3 (Vptr b (slot_attach 16 (task_search_offset ofs i)))
    (size_word (ConfigTask.producer_base pa lane + ordinal - 1)) = Some m4 ->
  Mem.loadv Mint64 m4 (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word i) ->
  Mem.storev Mint64 m4 (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) (size_word (i + 1)) = Some m5 ->
  exists te', ClightStackInit.ordinary_steps (Clight.globalenv program)
    (Clight.State linked_task append_writes k (task_env producer value_slot) te m)
    (Clight.State linked_task id_bad k (task_env producer value_slot) te' m5).
Proof.
  intros Linked Pa Room Ordinal Config Task Copy Lane Base S1 S2 LoadValue S3 LoadOrdinal S4 LoadCount S5.
  set (dest := task_search_offset ofs i) in *. unfold append_writes.
  eexists. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [|eapply next; [apply ClightLocal.step_skip_seq |]].
  { unfold append_id. eapply ClightLocal.step_assign with (loc := b) (ofs := dest) (bf := Full) (v2 := id_pointer a) (v := id_pointer a).
    - rewrite <- (Ptrofs.add_zero dest) at 1. apply eval_append_field; [exact Linked | exact Task | now left].
    - now apply eval_Etempvar.
    - reflexivity.
    - eapply assign_loc_value with (chunk := Mptr); [reflexivity | exact S1]. }
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [|eapply next; [apply ClightLocal.step_skip_seq |]].
  { unfold append_type. eapply ClightLocal.step_assign with (v2 := ConfigTask.vord (ConfigTask.lane_index lane)).
    - exact (eval_append_field program _ te m1 b dest _type tint 8 Linked Task ltac:(now right; left)).
    - now apply eval_Etempvar.
    - reflexivity.
    - eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact S2]. }
  unfold append_value. do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord value) |].
  { eapply eval_append_stack; [apply PTree.gss | exact LoadValue]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|eapply next; [apply ClightLocal.step_skip_seq |]].
  { eapply ClightLocal.step_assign with (loc := b) (ofs := slot_attach 12 dest) (bf := Full) (v2 := ConfigTask.vord value).
    - eapply eval_append_field with (delta := 12); [exact Linked | now rewrite PTree.gso by discriminate | now right; right; left].
    - apply eval_Etempvar, PTree.gss.
    - reflexivity.
    - eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact S3]. }
  unfold append_producer. do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord ordinal) |].
  { eapply eval_append_stack; [reflexivity | exact LoadOrdinal]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|eapply next; [apply ClightLocal.step_skip_seq |]].
  { eapply ClightLocal.step_assign with (loc := b) (ofs := slot_attach 16 dest) (bf := Full)
      (v2 := size_word (ConfigTask.producer_base pa lane + ordinal - 1)).
    - eapply eval_append_field with (delta := 16); [exact Linked | now rewrite !PTree.gso by discriminate | now right; right; right; left].
    - apply eval_append_producer; [destruct lane; cbn [ConfigTask.producer_base]; lia | exact Ordinal | now rewrite !PTree.gso by discriminate | apply PTree.gss].
    - reflexivity.
    - eapply assign_loc_value with (chunk := Mint64); [reflexivity | exact S4]. }
  unfold append_increment. do 2 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := size_word i) |].
  { apply (task_eval_count program _ _ m4 b ofs i); [exact Linked | now rewrite !PTree.gso by discriminate | exact LoadCount]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|eapply next; [apply ClightLocal.step_skip_seq | apply done]].
  eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.add ofs (Ptrofs.repr 32)) (bf := Full) (v2 := size_word (i + 1)).
  - apply eval_append_count_target; [exact Linked | now rewrite !PTree.gso by discriminate].
  - eapply eval_Ebinop with (v1 := size_word i) (v2 := Vint Int.one).
    + apply eval_Etempvar, PTree.gss.
    + constructor.
    + change (Some (Vlong (Int64.add (Int64.repr i) (Int64.repr 1))) = Some (size_word (i + 1))). unfold Int64.add. now rewrite !Int64.unsigned_repr by rep_lia.
  - reflexivity.
  - eapply assign_loc_value with (chunk := Mint64); [reflexivity | exact S5].
Qed.

Definition task_stack producer value_slot := [id_allocation producer 4; id_allocation value_slot 4].

Local Lemma task_stack_layout ge producer value_slot :
  Clight.blocks_of_env ge (task_env producer value_slot) = map ConfigReadStack.stack_range (task_stack producer value_slot).
Proof. reflexivity. Qed.

Theorem task_return_drops_stack ge producer value_slot te k jm ids e result pv vv R :
  Clight.eval_expr ge (task_env producer value_slot) te (m_dry jm) e result ->
  Cop.sem_cast result (typeof e) (fn_return linked_task) (m_dry jm) = Some result ->
  heap_matches ids jm -> (task_cells producer value_slot pv vv * R)%logic (m_phi jm) ->
  exists after,
    ClightStackInit.ordinary_steps ge (Clight.State linked_task (Sreturn (Some e)) k (task_env producer value_slot) te (m_dry jm))
      (Clight.Returnstate result (Clight.call_cont k) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ R (m_phi after).
Proof.
  intros Eval Cast Heap Own.
  assert (Stack : (owned (task_stack producer value_slot) * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold task_cells, task_cell, task_stack.
    apply VST.msl.seplog.sepcon_derives; [|apply VST.msl.seplog.derives_refl].
    change ((data_at Tsh tint pv (Vptr producer Ptrofs.zero) * data_at Tsh tint vv (Vptr value_slot Ptrofs.zero))%logic |--
      (memory_block Tsh 4 (Vptr producer Ptrofs.zero) *
        (memory_block Tsh 4 (Vptr value_slot Ptrofs.zero) * VST.msl.seplog.emp))%logic).
    apply VST.msl.seplog.sepcon_derives; [apply data_at_memory_block |].
    rewrite VST.msl.seplog.sepcon_emp. apply data_at_memory_block. }
  destruct (ConfigReadStack.free_owned_stack (task_stack producer value_slot) jm R ltac:(repeat constructor; simpl; lia) Stack)
    as (after & Free & Ghost & Blocks & Post).
  exists after. split; [|split; [eapply image_release; exact Free|exact (conj (ConfigReadStack.heap_matches_after_stack_free jm after ids Heap Ghost Blocks) Post)]].
  eapply next; [|apply done]. eapply ClightLocal.step_return_1 with (v := result); [exact Eval | exact Cast |].
  now rewrite task_stack_layout.
Qed.

Local Lemma task_load_owned_cell jm b n R :
  (task_cell b (ConfigTask.vord n) * R)%logic (m_phi jm) ->
  Mem.loadv Mint32 (m_dry jm) (Vptr b Ptrofs.zero) = Some (ConfigTask.vord n).
Proof.
  exact (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr b Ptrofs.zero) (ConfigTask.vord n)
    R (ConfigTask.vord n) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate)).
Qed.

Local Lemma task_count_increments jm b ofs i R :
  (task_count Tsh i (Vptr b ofs) * R)%logic (m_phi jm) ->
  exists after, Mem.storev Mint64 (m_dry jm) (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) (size_word (i + 1)) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (task_count Tsh (i + 1) (Vptr b ofs) * R)%logic (m_phi after).
Proof.
  intro Own. unfold task_count in *.
  pose proof (WritevMemory.from_frame jm _ _ R (field_at_local_facts Tsh t_config [StructField _task_count] _ _) Own)
    as (part & rest & _ & [Fit _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Own by exact Fit.
  set (addr := Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) in *.
  change ((data_at Tsh tulong (size_word i) addr * R)%logic (m_phi jm)) in Own.
  destruct (ScalarStore.scalar_store jm tulong Mint64 (size_word i) (size_word (i + 1)) addr R
    (size_word i) (size_word (i+1)) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I
    (decode_encode_val_general (size_word (i + 1)) Mint64 Mint64) Own) as (after & Store & Ghost & Post).
  exists after. rewrite field_at_data_at, field_compatible_field_address by exact Fit.
  exact (conj Store (conj Ghost Post)).
Qed.


Theorem task_append_returns program jm ids producer value_slot te k b ofs entries a bytes lane pa pb ca cb ordinal value R :
  let cfg := Vptr b ofs in
  let groups := ConfigTask.group_counts pa pb ca cb cfg in
  let cells := task_cells producer value_slot (ConfigTask.vord ordinal) (ConfigTask.vord value) in
  let added := appended_task a bytes lane pa ordinal value in
  ProgramLink.linked = Some program -> 1 <= pa <= 8 -> 1 <= ordinal <= 8 -> Zlength entries < 100 ->
  PTree.get _config te = Some cfg -> PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  PTree.get _copy te = Some (id_pointer a) -> heap_matches ids jm ->
  (cells * (groups * (ConfigTask.task_table entries cfg * R)))%logic (m_phi jm) ->
  exists after,
    ClightStackInit.ordinary_steps (Clight.globalenv program)
      (Clight.State linked_task task_append_tail k (task_env producer value_slot) te (m_dry jm))
      (Clight.Returnstate nullval (Clight.call_cont k) (m_dry after)) /\
    image_publish b (id_block a) (m_dry jm) (m_dry after) /\
    heap_matches ids after /\ (groups * (ConfigTask.task_table (entries ++ [added]) cfg * R))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Pa Ordinal Room Config Lane Copy Heap Own.
  set (cfg := Vptr b ofs) in *. set (i := Zlength entries) in *.
  set (groups := ConfigTask.group_counts pa pb ca cb cfg) in *.
  set (cells := task_cells producer value_slot (ConfigTask.vord ordinal) (ConfigTask.vord value)) in *.
  set (used := ConfigTask.table_used entries cfg) in *.
  set (unused := array_at_ Tsh t_config tasks_path (i + 1) 100 cfg).
  set (added := appended_task a bytes lane pa ordinal value).
  assert (Range : 0 <= i < 100) by (split; [apply Zlength_nonneg | exact Room]).
  assert (GroupLoad : Mem.loadv Mint32 (m_dry jm) (Vptr b (task_group_offset ofs Protocol.A)) = Some (ConfigTask.vord pa)).
  { apply (task_load_owned_producer_count jm pa pb ca cb b ofs Protocol.A VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Own]. fold cfg groups.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Count : Mem.loadv Mint64 (m_dry jm) (Vptr b (Ptrofs.add ofs (Ptrofs.repr 32))) = Some (size_word i)).
  { apply (task_load_owned_count jm b ofs i VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Own]. unfold ConfigTask.task_table. fold i cfg.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  set (rest := (cells * (groups * (task_count Tsh i cfg * (used * (unused * R)))))%logic).
  assert (Addr : task_addr cfg i = Vptr b (task_search_offset ofs i)).
  { assert (Unused : (ConfigTask.table_unused entries cfg * VST.msl.seplog.TT)%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold ConfigTask.task_table.
      cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    pose proof (task_slot_compatible jm entries cfg _ Range Unused) as Fit.
    exact (task_slot_address cfg i Fit). }
  assert (Slot : (data_at_ Tsh t_task (Vptr b (task_search_offset ofs i)) * rest)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold ConfigTask.task_table, rest.
    rewrite (ConfigTask.unused_first entries cfg Range). fold i cfg used unused. rewrite Addr. cancel. }
  destruct (task_slot_stores jm b (task_search_offset ofs i) a lane pa ordinal value rest Slot)
    as (id_written & type_written & value_written & written & S1 & S2 & S3 & S4 & Ghost & (r2 & Post2) & (r3 & Post3) & NewSlot).
  change ((data_at Tsh t_task (task_repr (ConfigTask.slot added)) (Vptr b (task_search_offset ofs i)) * rest)%logic (m_phi written)) in NewSlot.
  assert (LoadValue : Mem.loadv Mint32 (m_dry type_written) (Vptr value_slot Ptrofs.zero) = Some (ConfigTask.vord value)).
  { apply (task_load_owned_cell type_written value_slot value VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Post2]. unfold rest, cells, task_cells.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (LoadOrdinal : Mem.loadv Mint32 (m_dry value_written) (Vptr producer Ptrofs.zero) = Some (ConfigTask.vord ordinal)).
  { apply (task_load_owned_cell value_written producer ordinal VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Post3]. unfold rest, cells, task_cells.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  set (keep := (cells * (groups * (ConfigTask.table_used (entries ++ [added]) cfg * (unused * R))))%logic).
  assert (Ready : (task_count Tsh i cfg * keep)%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact NewSlot]. unfold keep, rest.
    rewrite ConfigTask.used_append by lia. fold cfg i. rewrite Addr. fold used. cancel. }
  pose proof (task_load_owned_count written b ofs i keep Ready) as LoadCount.
  destruct (task_count_increments written b ofs i keep Ready) as (counted & StoreCount & CountGhost & Counted).
  pose proof (task_append_prepares_slot program (task_env producer value_slot) te k (m_dry jm) b ofs lane pa i
    Linked Pa Range Config Lane (fun _ => GroupLoad) Count) as Prepare.
  set (temps := task_append_temps b ofs i lane pa te) in *.
  assert (Config' : PTree.get _config temps = Some cfg) by
    (destruct lane; unfold temps, task_append_temps, append_base_temps; now rewrite !PTree.gso by discriminate).
  assert (Copy' : PTree.get _copy temps = Some (id_pointer a)) by
    (destruct lane; unfold temps, task_append_temps, append_base_temps; now rewrite !PTree.gso by discriminate).
  assert (Lane' : PTree.get _type temps = Some (ConfigTask.vord (ConfigTask.lane_index lane))) by
    (destruct lane; unfold temps, task_append_temps, append_base_temps; now rewrite !PTree.gso by discriminate).
  assert (Base' : PTree.get _first temps = Some (size_word (ConfigTask.producer_base pa lane))).
  { unfold temps, task_append_temps. rewrite !PTree.gso by discriminate.
    unfold append_base_temps. apply PTree.gss. }
  assert (Task' : PTree.get _task temps = Some (Vptr b (task_search_offset ofs i))) by apply PTree.gss.
  destruct (task_append_executes_writes program producer value_slot temps k (m_dry jm) (m_dry id_written)
    (m_dry type_written) (m_dry value_written) (m_dry written) (m_dry counted) b ofs i a lane pa ordinal value
    Linked Pa Range Ordinal Config' Task' Copy' Lane' Base' S1 S2 LoadValue S3 LoadOrdinal S4 LoadCount StoreCount)
    as (returned_te & Writes).
  assert (CountHeap : heap_matches ids counted).
  { eapply ConfigReadStack.heap_matches_after_stack_free; [exact Heap | congruence |].
    erewrite (Mem.nextblock_store _ _ _ _ _ _ StoreCount), (Mem.nextblock_store _ _ _ _ _ _ S4),
      (Mem.nextblock_store _ _ _ _ _ _ S3), (Mem.nextblock_store _ _ _ _ _ _ S2), (Mem.nextblock_store _ _ _ _ _ _ S1).
    reflexivity. }
  set (F := (groups * (ConfigTask.task_table (entries ++ [added]) cfg * R))%logic).
  assert (Framed : (cells * F)%logic (m_phi counted)).
  { eapply WritevMemory.use_derives; [|exact Counted]. unfold F, keep, ConfigTask.task_table, ConfigTask.table_unused.
    rewrite Zlength_app, Zlength_cons, Zlength_nil. change (Z.succ 0) with 1. fold cfg i unused. cancel. }
  destruct (task_return_drops_stack (Clight.globalenv program) producer value_slot returned_te k counted ids
    id_null nullval _ _ F ltac:(unfold id_null; eapply eval_Ecast; [constructor | reflexivity]) eq_refl CountHeap Framed)
    as (after & Released & Drop & FinalHeap & Post).
  assert (Image : image_publish b (id_block a) (m_dry jm) (m_dry after)).
  { eapply image_publish_join; [eapply image_publish_store; exact S1|].
    eapply image_join; [eapply image_scalar_store; [exact S2|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact S3|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact S4|constructor]|].
    eapply image_join; [eapply image_scalar_store; [exact StoreCount|constructor]|exact Drop]. }
  exists after. split; [|exact (conj Image (conj FinalHeap Post))].
  apply clos_rt_rt1n. eapply rt_trans; [apply clos_rt1n_rt; exact Prepare |].
  eapply rt_trans; apply clos_rt1n_rt; [exact Writes | exact Released].
Qed.
