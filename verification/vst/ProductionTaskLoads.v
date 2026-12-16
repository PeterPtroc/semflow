From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProductionControl ProductionParent ProductionRoleEntry ProductionSpawn
  ProductionReaderTaskControl ProductionReaderTaskSearch ConfigClight.
From SemFlow Require ConfigOwned ConfigReadPrefix ConfigTask ConfigTaskRefinement ConfigWords Input
  ScalarStore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Notation word := ConfigOwned.size_word.
Local Notation task := ConfigOwned.t_task.

Definition assigned_index pa job := ConfigTask.producer_base pa (Input.task_kind job) + Input.producer job - 1.
Definition assignments conf records := map (assigned_index (Input.pa_count conf)) (Input.tasks records).
Definition stored_index e := ConfigOwned.task_producer (ConfigTask.slot e).

Local Lemma stored_indices pa entries jobs : Forall2 (ConfigTaskRefinement.entry_matches pa) entries jobs ->
  map stored_index entries = map word (map (assigned_index pa) jobs).
Proof.
  induction 1 as [|e j es js (_ & _ & _ & _ & Owner) _ IH]; [reflexivity|].
  cbn [map]. rewrite IH. now f_equal.
Qed.

Theorem assignment_bounds accepted conf records actors entries :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors entries) ->
  let owners := assignments conf records in
  Zlength owners <= 100 /\ Forall (fun n => 0 <= n < 16) owners /\ map stored_index entries = map word owners.
Proof.
  intros (Tokens & _ & _ & _ & Match & _) owners. split; [|split; [|now apply stored_indices]].
  - unfold owners, assignments. rewrite Zlength_map, Zlength_correct. destruct Tokens. lia.
  - unfold owners, assignments. destruct Tokens as [kw paw pbw caw cbw k pa pb ca cb tail rs K Pa Pb Ca Cb Data Size Distinct].
    apply Forall_map. eapply Forall_impl; [|exact (Input.configured_task_results _ _ _ Data)].
    intros j (_ & _ & Ordinal). unfold assigned_index, ConfigTask.producer_base, Input.bounded in *.
    destruct (Input.task_kind j); simpl in Ordinal |- *; lia.
Qed.

Definition task_pointer cfg j := Vptr cfg (task_search_offset Ptrofs.zero j).
Definition task_loads cfg (owners : list Z) m :=
  Mem.loadv Mint64 m (Vptr cfg (Ptrofs.add Ptrofs.zero (Ptrofs.repr 32))) = Some (word (Zlength owners)) /\
  forall j, 0 <= j < Zlength owners ->
    Mem.loadv Mint64 m (Vptr cfg (Ptrofs.add (task_search_offset Ptrofs.zero j) (Ptrofs.repr 16))) =
      Some (word (Znth j owners)).

Local Lemma split_owner e p : exists rest, data_at Tsh task (ConfigOwned.task_repr (ConfigTask.slot e)) p =
  (field_at Tsh task [StructField _producer] (stored_index e) p * rest)%logic.
Proof.
  unfold data_at at 1.
  rewrite (@field_at_Tstruct ConfigWords.CompSpecs Tsh task [] _Task noattr (ConfigOwned.task_repr (ConfigTask.slot e))
    (ConfigOwned.task_repr (ConfigTask.slot e)) p eq_refl (JMeq_refl _)).
  simpl co_members. cbv [nested_sfieldlist_at struct_pred aggregate_pred.struct_pred list_rect fst snd].
  unfold mapsto_memory_block.withspacer. simpl. unfold stored_index.
  exists (@field_at ConfigWords.CompSpecs Tsh task [StructField _id]
    (ConfigOwned.id_pointer (ConfigTask.entry_location e)) p *
    @field_at ConfigWords.CompSpecs Tsh task [StructField _type] (ConfigOwned.task_type (ConfigTask.slot e)) p *
    @field_at ConfigWords.CompSpecs Tsh task [StructField _value] (ConfigOwned.task_value (ConfigTask.slot e)) p)%logic.
  unfold ConfigTask.entry_location. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Local Transparent mpred Nveric Sveric.
Local Lemma load_owner jm cfg j e n : stored_index e = word n ->
  (data_at Tsh task (ConfigOwned.task_repr (ConfigTask.slot e))
    (ConfigOwned.task_addr (Vptr cfg Ptrofs.zero) j) * TT)%logic (m_phi jm) ->
  Mem.loadv Mint64 (m_dry jm) (Vptr cfg (Ptrofs.add (task_search_offset Ptrofs.zero j) (Ptrofs.repr 16))) = Some (word n).
Proof.
  intros Owner Own. set (p := ConfigOwned.task_addr (Vptr cfg Ptrofs.zero) j) in *.
  assert (Address : p = task_pointer cfg j).
  { pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Ptr.
    unfold p, ConfigOwned.task_addr, field_address in Ptr |- *.
    destruct (field_compatible_dec _ _ _); [reflexivity | exfalso; exact (proj1 Ptr)]. }
  assert (Cell : (field_at Tsh task [StructField _producer] (word n) p * TT)%logic (m_phi jm)).
  { assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Own].
    destruct (split_owner e p) as (rest & Split). rewrite Split, Owner.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh task [StructField _producer] (word n) p) Cell)
    as (u & v & _ & [Fit _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Cell by exact Fit. rewrite Address in Cell.
  exact (ScalarStore.load_owned_scalar jm tulong Mint64 _ _ TT (word n) eq_refl eq_refl eq_refl
    (JMeq_refl _) ltac:(discriminate) Cell).
Qed.

Theorem role_task_loads ep b rb cfg actors entries slot jm owners :
  role_snapshot ep b rb cfg actors entries slot jm -> map stored_index entries = map word owners ->
  task_loads cfg owners (m_dry jm).
Proof.
  intros [_ (eb & eo & sid & conf & producers & status & children & cells & _ & _ & _ & _ & _ & _ & Owned)] Match.
  assert (Length : Zlength entries = Zlength owners) by
    (apply (f_equal (@Zlength val)) in Match; now rewrite !Zlength_map in Match).
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  assert (Table : (ConfigTask.task_table entries (Vptr cfg Ptrofs.zero) * TT)%logic (m_phi jm)).
  { rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned].
    unfold spawn_frame, table_frame, spawn_private, parent_payload.
    destruct slot; cbn [role_frame]; cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  unfold ConfigTask.task_table in Table. rewrite VST.msl.seplog.sepcon_assoc in Table. split.
  - rewrite <- Length. exact (task_load_owned_count _ _ _ _ _ Table).
  - intros j Range. assert (Index : 0 <= j < Zlength entries) by lia.
    rewrite (ConfigTask.table_entry _ _ _ Index) in Table.
    apply (load_owner jm cfg j (Znth j entries)).
    + apply (f_equal (Znth j)) in Match. now rewrite !Znth_map in Match by lia.
    + rewrite <- Room. eapply WritevMemory.use_derives; [|exact Table].
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Lemma task_loads_refresh cfg b owners base :
  cfg <> b -> task_loads cfg owners base -> refresh_guard b base (task_loads cfg owners).
Proof.
  intros Private [Count Load] bytes m Import. split; [|intros j Index]; cbn [Mem.loadv];
    rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint64 cfg _ (or_introl Private)); [exact Count|exact (Load j Index)].
Qed.
