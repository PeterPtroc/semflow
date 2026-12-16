From Coq Require Import Lia List Strings.Ascii ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ConfigClight ProcessCore ProductionParent ProductionRoleEntry ProductionSpawn
  ProductionTaskImage ProductionTaskLoads ProductionTraceFields.
From SemFlow Require Buffer ConfigId ConfigLibc ConfigNumber ConfigOwned ConfigTask ConfigTaskRefinement ConfigWords
  IdNormalization Input ProcessFork ProductionReap Protocol ScalarStore WorkerSpawnResources WritevMemory.
#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation task := ConfigOwned.t_task.
Local Notation vi n := (Vint (Int.repr n)).
Definition task_pos j := 680 + 24*j.
Definition id_of e := ConfigOwned.id_block (ConfigTask.entry_location e).

Lemma canonical_first e n : ConfigTaskRefinement.entry_has_id e n ->
  exists digit tail, 49 <= digit <= 57 /\ ConfigTask.key e = Byte.repr digit :: tail.
Proof.
  intros (src & Integer & Positive & Key).
  destruct (proj2 (IdNormalization.id_normalization_spec _ _) (conj Integer Positive)) as (Nonempty & All & _).
  unfold ConfigTask.canonical_bytes, ConfigId.canonical in Key.
  destruct (IdNormalization.canonical_id (ConfigTask.chars src)) as [|c rest] eqn:Canonical; [contradiction|].
  pose proof (IdNormalization.zeroes_stripped _ _ _ Canonical) as Ne.
  inversion All as [|? ? First _]; subst. unfold IdNormalization.decimal_byte, IdNormalization.digit_value in First.
  exists (Z.of_nat (nat_of_ascii c)), (ConfigNumber.token_bytes rest). split; [|exact Key].
  assert (nat_of_ascii c <> 48%nat).
  { intro Eq. apply Ne. rewrite <- (ascii_nat_embedding c), Eq. reflexivity. }
  lia.
Qed.

Lemma task_id_digit m e n : ConfigTaskRefinement.entry_has_id e n ->
  ConfigLibc.dry_cstring m (ptr (id_of e)) (ConfigTask.key e) ->
  exists digit, 49 <= digit <= 57 /\ Mem.load Mint8unsigned m (id_of e) 0 = Some (vi digit).
Proof.
  intros Has (_ & _ & Load). destruct (canonical_first _ _ Has) as (digit & tail & Range & Key).
  rewrite Key, Ptrofs.unsigned_zero in Load. unfold ConfigLibc.cstring_size in Load. rewrite Zlength_cons in Load.
  replace (Z.succ (Zlength tail) + 1) with (1+(Zlength tail + 1)) in Load by lia.
  destruct (Mem.loadbytes_split _ _ _ 1 (Zlength tail+1) _ Load ltac:(lia) ltac:(pose proof (Zlength_nonneg tail); lia))
    as (one & rest & Head & _ & All).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Head) as Len.
  destruct one as [|x [|y ys]]; try discriminate. injection All as Eq _. subst x.
  exists digit. split; [exact Range|].
  pose proof (Mem.loadbytes_load Mint8unsigned _ _ _ _ Head ltac:(exists 0; reflexivity)) as Read.
  rewrite Read. assert (digit = 49 \/ digit = 50 \/ digit = 51 \/ digit = 52 \/ digit = 53 \/ digit = 54 \/
    digit = 55 \/ digit = 56 \/ digit = 57) by lia. repeat destruct H as [->|H]; subst; reflexivity.
Qed.

Local Lemma split_for_copy e p :
  data_at Tsh task (ConfigOwned.task_repr (ConfigTask.slot e)) p =
    (field_at Tsh task [StructField _id] (ptr (id_of e)) p *
     field_at Tsh task [StructField _type] (ConfigOwned.task_type (ConfigTask.slot e)) p *
     field_at Tsh task [StructField _value] (ConfigOwned.task_value (ConfigTask.slot e)) p *
     field_at Tsh task [StructField _producer] (stored_index e) p)%logic.
Proof.
  unfold data_at at 1.
  rewrite (@field_at_Tstruct ConfigWords.CompSpecs Tsh task [] _Task noattr (ConfigOwned.task_repr (ConfigTask.slot e))
    (ConfigOwned.task_repr (ConfigTask.slot e)) p eq_refl (JMeq_refl _)).
  simpl co_members. cbv [nested_sfieldlist_at struct_pred aggregate_pred.struct_pred list_rect fst snd].
  unfold mapsto_memory_block.withspacer. simpl. unfold stored_index, id_of, ConfigTask.entry_location, ConfigOwned.id_pointer.
  apply VST.msl.seplog.pred_ext; cancel.
Qed.

Local Transparent mpred Nveric Sveric.
Local Lemma source_image jm cfg j e pa job :
  0 <= j < 100 -> ConfigTaskRefinement.entry_matches pa e job ->
  (data_at Tsh task (ConfigOwned.task_repr (ConfigTask.slot e)) (task_pointer cfg j) * TT)%logic (m_phi jm) ->
  task_image (m_dry jm) cfg (task_pos j) (id_of e) (Buffer.lane_index (lane_bit (Input.task_kind job)))
    (Input.task_value job) (assigned_index pa job).
Proof.
  intros Index (_ & _ & Typ & Value & Owner) Owned.
  assert (TypeWord : ConfigOwned.task_type (ConfigTask.slot e) = vi (Buffer.lane_index (lane_bit (Input.task_kind job)))).
  { rewrite Typ. destruct (Input.task_kind job); reflexivity. }
  change (stored_index e = ConfigOwned.size_word (assigned_index pa job)) in Owner.
  rewrite split_for_copy, TypeWord, Value, Owner in Owned.
  assert (Pointer : task_pointer cfg j = Vptr cfg (Ptrofs.repr (task_pos j))).
  { unfold task_pointer, ProductionReaderTaskSearch.task_search_offset. now rewrite Ptrofs.add_zero_l. }
  rewrite Pointer in Owned.
  set (p := Vptr cfg (Ptrofs.repr (task_pos j))) in *.
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  Local Ltac load_cell memory frame room addr field datum ty chunk delta :=
    let Cell := fresh "Cell" in let Fit := fresh "Fit" in let Read := fresh "Read" in
    assert (Cell : (field_at Tsh task [StructField field] datum addr * TT)%logic (m_phi memory)) by
      (rewrite <- room; eapply WritevMemory.use_derives; [|exact frame];
       cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _));
    pose proof (WritevMemory.from_frame memory _ _ _
      (field_at_local_facts Tsh task [StructField field] datum addr) Cell) as (? & ? & _ & [Fit _] & _);
    rewrite field_at_data_at, field_compatible_field_address in Cell by exact Fit;
    pose proof (ScalarStore.load_owned_scalar memory ty chunk _ _ TT datum eq_refl eq_refl eq_refl
      (JMeq_refl _) ltac:(discriminate) Cell) as Read;
    match goal with |- Mem.load _ _ ?block (?base+_) = _ =>
      change (Mem.loadv chunk (m_dry memory) (Vptr block (Ptrofs.add (Ptrofs.repr base) (Ptrofs.repr delta))) = Some datum) in Read
    end; cbn [Mem.loadv] in Read; rewrite ptrofs_add_repr, Ptrofs.unsigned_repr in Read by (unfold task_pos; rep_lia); exact Read.
  repeat split.
  - load_cell jm Owned Room p _id (ptr (id_of e)) (tptr tuchar) Mint64 0.
  - load_cell jm Owned Room p _type (vi (Buffer.lane_index (lane_bit (Input.task_kind job)))) tint Mint32 8.
  - load_cell jm Owned Room p _value (ConfigTask.vord (Input.task_value job)) tint Mint32 12.
  - load_cell jm Owned Room p _producer (ConfigOwned.size_word (assigned_index pa job)) tulong Mint64 16.
Qed.

Theorem synced_put_source ep b rb cfg actors tasks jm bytes m j pa job :
  role_snapshot ep b rb cfg actors tasks None jm -> import_shared (Some (shared_view b bytes)) (m_dry jm) = Some m ->
  0 <= j < Zlength tasks -> Zlength tasks <= 100 -> ConfigTaskRefinement.entry_matches pa (Znth j tasks) job ->
  let id := id_of (Znth j tasks) in
  task_image m cfg (task_pos j) id (Buffer.lane_index (lane_bit (Input.task_kind job)))
    (Input.task_value job) (assigned_index pa job) /\
  exists digit, 49 <= digit <= 57 /\ Mem.load Mint8unsigned m id 0 = Some (vi digit).
Proof.
  intros [_ (eb & eo & sid & conf & producers & status & children & cells & _ & _ & _ & Table & Cfg & Private & Own)]
    Import Index Size Match id.
  pose proof (ProductionReap.spawn_frame_outside children cells cfg (Zlength actors) b _ Table Cfg Private) as Outside.
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import (Outside bytes) Own)
    as (ready & <- & Frame).
  split.
  - eapply source_image; [lia|exact Match|].
    destruct (selected_task_storage cfg tasks j Index Size) as (R & Split).
    eapply WritevMemory.use_derives; [|exact Frame].
    unfold spawn_frame, table_frame, spawn_private, parent_payload. rewrite Split.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - assert (Texts : (ConfigTask.task_texts tasks * TT)%logic (m_phi ready)).
    { eapply WritevMemory.use_derives; [|exact Frame].
      unfold spawn_frame, table_frame, spawn_private, parent_payload.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    pose proof (ProcessFork.task_texts_in_memory _ _ _ Texts) as All.
    eapply task_id_digit; [exact (proj1 (proj2 Match))|].
    exact ((proj1 (Forall_forall _ _) All) _ (Znth_In _ _ Index)).
Qed.
