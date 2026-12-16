From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From VST.veric Require juicy_base.
From compcert Require Import Memdata.
From SemFlow Require Import Ipc IpcClight SysV.
From SemFlow Require ProcessCore WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Import juicy_base.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Definition top : mpred := VST.msl.seplog.TT.

(* The Clight fields contain a nonzero signed short and either zero or
   SEM_UNDO. A source-level triple using a symbolic SemOp must establish
   this representability before equating it with the decoded kernel request. *)
Definition delta_fits op := -32768 <= sem_delta op <= 32767 /\ sem_delta op <> 0.

Local Definition cell sh op p := data_at sh t_sembuf (repr_change op) p.

Local Lemma cell_fields sh op p : cell sh op p =
  (field_at sh t_sembuf [StructField _sem_num] (Vint (Int.repr (sem_index op))) p *
   (field_at sh t_sembuf [StructField _sem_op] (Vint (Int.repr (sem_delta op))) p *
    field_at sh t_sembuf [StructField _sem_flg] (Vint (Int.repr (sem_flags op))) p))%logic.
Proof. unfold cell. unfold_data_at (data_at sh t_sembuf (repr_change op) p). reflexivity. Qed.

(* Field offsets are computed from the generated production IPC unit. *)
Local Lemma read_short_field jm sh op b ofs fld ch value offset R
    (contents : reptype (nested_field_type t_sembuf [StructField fld])) :
  readable_share sh -> in_members fld (co_members (get_co _sembuf)) ->
  nested_field_offset t_sembuf [StructField fld] = offset -> 0 <= offset < 6 ->
  access_mode (nested_field_type t_sembuf [StructField fld]) = By_value ch ->
  type_is_volatile (nested_field_type t_sembuf [StructField fld]) = false ->
  JMeq (Vint value) contents ->
  (cell sh op (Vptr b ofs) * R |--
    field_at sh t_sembuf [StructField fld] contents (Vptr b ofs) * top) ->
  (cell sh op (Vptr b ofs) * R)%logic (m_phi jm) ->
  Mem.load ch (m_dry jm) b (Ptrofs.unsigned ofs + offset) = Some (Vint value).
Proof.
  intros Read Legal Offset Range Mode Nonvolatile Value Part Owned.
  pose proof (WritevMemory.data_at_facts_in_frame jm sh t_sembuf (repr_change op) (Vptr b ofs) R Owned) as Fit.
  assert (Field : field_compatible t_sembuf [StructField fld] (Vptr b ofs)).
  { rewrite field_compatible_cons. exact (conj Legal Fit). }
  assert (Within : Ptrofs.unsigned ofs + offset <= Ptrofs.max_unsigned).
  { destruct Fit as (_ & _ & Space & _).
    change (Ptrofs.unsigned ofs + 6 < Ptrofs.modulus) in Space. unfold Ptrofs.max_unsigned. lia. }
  pose proof (WritevMemory.use_derives jm _ _ Part Owned) as FieldOwned.
  rewrite field_at_data_at, field_compatible_field_address, Offset, WritevMemory.unsigned_offset in FieldOwned
    by (try exact Field; lia).
  set (addr := Ptrofs.repr (Ptrofs.unsigned ofs + offset)) in *.
  set (t := nested_field_type t_sembuf [StructField fld]) in *.
  assert (Scalar : type_is_by_value t = true) by (eapply access_mode_by_value'; exact Mode).
  pose proof (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ FieldOwned) as ScalarFit.
  rewrite <- (mapsto_data_at' sh t (Vint value) contents (Vptr b addr) Scalar Nonvolatile ScalarFit Value) in FieldOwned.
  pose proof (WritevMemory.readable_mapsto_load jm sh t ch b addr (Vint value)
    Read Mode Nonvolatile ltac:(discriminate) FieldOwned) as Loaded.
  unfold addr in Loaded. rewrite Ptrofs.unsigned_repr in Loaded
    by (pose proof (Ptrofs.unsigned_range ofs); lia).
  exact Loaded.
Qed.

Local Lemma sem_index_decodes key :
  ProcessCore.decode_key (Int.unsigned (Int.repr (key_number key))) = Some key.
Proof. now destruct key. Qed.

Local Lemma read_sembuf jm sh op b ofs n tail R :
  readable_share sh -> delta_fits op ->
  (cell sh op (Vptr b ofs) * R)%logic (m_phi jm) ->
  ProcessCore.read_batch (m_dry jm) b (Ptrofs.unsigned ofs + 6) n = Some tail ->
  ProcessCore.read_batch (m_dry jm) b (Ptrofs.unsigned ofs) (S n) = Some (op :: tail).
Proof.
  intros Read (Delta & Nonzero) Owned Tail.
  assert (Num : Mem.load Mint16unsigned (m_dry jm) b (Ptrofs.unsigned ofs) = Some (Vint (Int.repr (sem_index op)))).
  { rewrite <- Z.add_0_r at 1.
    eapply (read_short_field jm sh op b ofs _sem_num Mint16unsigned (Int.repr (sem_index op)) 0 R
      (Vint (Int.repr (sem_index op)))); try eassumption; try reflexivity; try lia; try apply JMeq_refl.
    - vm_compute. auto.
    - rewrite cell_fields. cancel; unfold top; apply TT_right. }
  assert (Op : Mem.load Mint16signed (m_dry jm) b (Ptrofs.unsigned ofs + 2) = Some (Vint (Int.repr (sem_delta op)))).
  { eapply (read_short_field jm sh op b ofs _sem_op Mint16signed (Int.repr (sem_delta op)) 2 R
      (Vint (Int.repr (sem_delta op)))); try eassumption; try reflexivity; try lia; try apply JMeq_refl.
    - vm_compute. auto.
    - rewrite cell_fields. cancel; unfold top; apply TT_right. }
  assert (Flags : Mem.load Mint16signed (m_dry jm) b (Ptrofs.unsigned ofs + 4) = Some (Vint (Int.repr (sem_flags op)))).
  { eapply (read_short_field jm sh op b ofs _sem_flg Mint16signed (Int.repr (sem_flags op)) 4 R
      (Vint (Int.repr (sem_flags op)))); try eassumption; try reflexivity; try lia; try apply JMeq_refl.
    - vm_compute. auto.
    - rewrite cell_fields. cancel; unfold top; apply TT_right. }
  cbn [ProcessCore.read_batch]. rewrite Num, Op, Flags, Tail. unfold sem_index.
  rewrite sem_index_decodes.
  assert (NE : Int.eq (Int.repr (sem_delta op)) Int.zero = false).
  { apply Int.eq_false. intro Zero. apply (f_equal Int.signed) in Zero.
    rewrite Int.signed_repr in Zero by rep_lia. change (sem_delta op = 0) in Zero. contradiction. }
  rewrite NE, Int.signed_repr by rep_lia.
  destruct op as [key value []]; reflexivity.
Qed.

Local Lemma read_sembuf_array jm sh batch b ofs :
  readable_share sh -> Forall delta_fits batch ->
  (@data_at Ipc.CompSpecs sh (tarray t_sembuf (Zlength batch)) (map repr_change batch) (Vptr b ofs) * top)%logic (m_phi jm) ->
  ProcessCore.read_batch (m_dry jm) b (Ptrofs.unsigned ofs) (List.length batch) = Some batch.
Proof.
  intros Read Good. revert ofs.
  induction Good as [|op batch Valid Good IH]; intros ofs Owned; [reflexivity |].
  pose proof (WritevMemory.data_at_facts_in_frame jm sh (tarray t_sembuf (Zlength (op :: batch)))
    (map repr_change (op :: batch)) (Vptr b ofs) top Owned) as Fit.
  assert (Len : 0 <= Zlength batch) by apply Zlength_nonneg.
  assert (Within : Ptrofs.unsigned ofs + 6 <= Ptrofs.max_unsigned).
  { destruct Fit as (_ & _ & Space & _).
    change (Ptrofs.unsigned ofs + 6 * Z.max 0 (Zlength (op :: batch)) < Ptrofs.modulus) in Space.
    rewrite Zlength_cons, Z.max_r in Space by lia. unfold Ptrofs.max_unsigned. lia. }
  cbn [map] in Owned. rewrite Zlength_cons in Owned, Fit.
  change (repr_change op :: map repr_change batch) with ([repr_change op] ++ map repr_change batch) in Owned.
  rewrite (split2_data_at_Tarray_app 1) in Owned by (autorewrite with sublist; lia).
  rewrite data_at_singleton_array_eq with (v := repr_change op) in Owned by reflexivity.
  replace (Z.succ (Zlength batch) - 1) with (Zlength batch) in Owned by lia.
  rewrite field_address0_offset in Owned by
    (eapply field_compatible0_cons_Tarray; [reflexivity | exact Fit | lia]).
  change (nested_field_offset (tarray t_sembuf (Z.succ (Zlength batch))) [ArraySubsc 1]) with 6 in Owned.
  rewrite WritevMemory.unsigned_offset in Owned by lia.
  cbn [List.length].
  set (rest := @data_at Ipc.CompSpecs sh (tarray t_sembuf (Zlength batch)) (map repr_change batch)
    (Vptr b (Ptrofs.repr (Ptrofs.unsigned ofs + 6)))) in *.
  eapply (read_sembuf jm sh op b ofs (List.length batch) batch (rest * top)%logic); [exact Read | exact Valid | |].
  - eapply WritevMemory.use_derives; [|exact Owned]. unfold cell. cancel.
  - specialize (IH (Ptrofs.repr (Ptrofs.unsigned ofs + 6))).
    rewrite Ptrofs.unsigned_repr in IH by (pose proof (Ptrofs.unsigned_range ofs); lia).
    apply IH. fold rest. eapply WritevMemory.use_derives; [|exact Owned]. unfold top. cancel; apply TT_right.
Qed.

(* Decode the kernel batch directly from ownership in the VST precondition. *)
Theorem read_owned_semop_batch jm sh batch b ofs R :
  readable_share sh -> Forall delta_fits batch ->
  (batch_at sh batch (Vptr b ofs) * R)%logic (m_phi jm) ->
  ProcessCore.read_batch (m_dry jm) b (Ptrofs.unsigned ofs) (List.length batch) = Some batch.
Proof.
  intros Read Valid Owned. apply (read_sembuf_array jm sh batch b ofs Read Valid).
  eapply WritevMemory.from_frame; [|exact Owned]. unfold batch_at.
  destruct batch as [|x [|y tail]]; try apply VST.msl.seplog.derives_refl.
  change (Zlength [x]) with 1. simpl map. apply data_at_singleton_array. reflexivity.
Qed.

Theorem production_semop_batches_fit lane count :
  1 <= count <= 8 ->
  Forall (fun b => request_good b /\ Forall delta_fits b)
    [lock_batch; unlock_batch; begin_put_batch lane; publish_batch lane count;
     begin_get_batch lane; finish_get_batch lane].
Proof.
  intro Range. destruct lane;
    cbv [lock_batch unlock_batch begin_put_batch publish_batch begin_get_batch finish_get_batch quota_key ready_key];
    repeat first [apply Forall_nil | apply Forall_cons | match goal with |- _ /\ _ => split end];
    cbv [request_good delta_fits sem_delta Zlength]; simpl; lia.
Qed.
