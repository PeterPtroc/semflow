From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem binop_lemmas4.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore SharedProjection TraceClight TraceWriteAll.
From SemFlow Require ScalarFieldStore TraceRecordWrite WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.

(* Join the two disjoint stores by comparing CompCert's three memory fields. *)
Lemma bytes_concat m b ofs a mid c after : Mem.storebytes m b ofs a = Some mid ->
  Mem.storebytes mid b (ofs + Z.of_nat (length a)) c = Some after ->
  Mem.storebytes m b ofs (a ++ c) = Some after.
Proof.
  intros A C. pose proof (Mem.storebytes_range_perm _ _ _ _ _ A) as Left.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ C) as Right.
  assert (Range : Mem.range_perm m b ofs (ofs + Z.of_nat (length (a ++ c))) Cur Writable).
  { rewrite app_length, Nat2Z.inj_add. intros z Inside. destruct (zlt z (ofs + Z.of_nat (length a))).
    - apply Left. lia.
    - eapply Mem.perm_storebytes_2; [exact A|apply Right;lia]. }
  destruct (Mem.range_perm_storebytes _ _ _ _ Range) as (done & Store).
  replace after with done; [exact Store|]. apply memory_fields_extensional.
  - rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Store),(Mem.storebytes_mem_contents _ _ _ _ _ C),
      (Mem.storebytes_mem_contents _ _ _ _ _ A), PMap.gss, Mem.setN_concat. symmetry. apply PMap.set2.
  - rewrite (Mem.storebytes_access _ _ _ _ _ Store),(Mem.storebytes_access _ _ _ _ _ C). symmetry. exact (Mem.storebytes_access _ _ _ _ _ A).
  - rewrite (Mem.nextblock_storebytes _ _ _ _ _ Store),(Mem.nextblock_storebytes _ _ _ _ _ C). symmetry. exact (Mem.nextblock_storebytes _ _ _ _ _ A).
Qed.
Definition iovec_bytes addr len := encode_val Mptr addr ++ encode_val Mint64 (Vlong len).
Lemma descriptor_bytes m b ofs addr mid len after : Mem.store Mptr m b ofs addr = Some mid ->
  Mem.store Mint64 mid b (ofs+8) (Vlong len) = Some after ->
  Mem.loadbytes after b ofs 16 = Some (iovec_bytes addr len) /\
  Mem.storebytes m b ofs (iovec_bytes addr len) = Some after.
Proof.
  intros A B. unfold iovec_bytes. split.
  - eapply Mem.loadbytes_concat with (n1 := 8) (n2 := 8); try lia.
    + rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ B) by (left + right; cbn; intuition lia).
      exact (Mem.loadbytes_store_same _ _ _ _ _ _ A).
    + exact (Mem.loadbytes_store_same _ _ _ _ _ _ B).
  - eapply bytes_concat; [exact (SharedProjection.store_as_storebytes _ _ _ _ _ _ A)|].
    rewrite encode_val_length, <- size_chunk_conv. exact (SharedProjection.store_as_storebytes _ _ _ _ _ _ B).
Qed.

Definition pair_repr (addr : val) len : reptype t_iovec := (addr,Vlong len).
Lemma iovec_base jm b ofs addr old R : isptr addr -> 0 <= ofs <= Ptrofs.max_unsigned ->
  (data_at Tsh t_iovec old (Vptr b (Ptrofs.repr ofs)) * R)%logic (m_phi jm) ->
  exists after, Mem.store Mptr (m_dry jm) b ofs addr = Some (m_dry after) /\
    (data_at Tsh t_iovec (addr,snd old) (Vptr b (Ptrofs.repr ofs)) * R)%logic (m_phi after).
Proof.
  intros Pointer Range Own. pose proof (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Own) as Fit.
  set (p := Vptr b (Ptrofs.repr ofs)).
  assert (Field : field_compatible t_iovec [StructField _iov_base] p).
  { apply field_compatible_cons. split; [vm_compute;tauto|exact Fit]. }
  destruct (@ScalarFieldStore.store_owned_scalar_field TraceWriteAll.CompSpecs jm t_iovec [StructField _iov_base] Mptr old addr addr p R Field
    eq_refl eq_refl (JMeq_refl _) ltac:(destruct addr;try contradiction;exact I)
    ltac:(apply TraceRecordWrite.scalar_round_trip;destruct addr;try contradiction;reflexivity) Own) as (after & Store & _ & Ret).
  rewrite field_compatible_field_address in Store by exact Field.
  change (Mem.store Mptr (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr ofs) Ptrofs.zero)) addr = Some (m_dry after)) in Store.
  rewrite Ptrofs.add_zero, Ptrofs.unsigned_repr in Store by lia. exists after. exact (conj Store Ret).
Qed.
Lemma iovec_len jm b ofs addr rest len R : 0 <= ofs -> ofs + 8 <= Ptrofs.max_unsigned ->
  (data_at Tsh t_iovec (addr,rest) (Vptr b (Ptrofs.repr ofs)) * R)%logic (m_phi jm) ->
  exists after, Mem.store Mint64 (m_dry jm) b (ofs+8) (Vlong len) = Some (m_dry after) /\
    (data_at Tsh t_iovec (pair_repr addr len) (Vptr b (Ptrofs.repr ofs)) * R)%logic (m_phi after).
Proof.
  intros Start Limit Own. pose proof (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Own) as Fit.
  set (p := Vptr b (Ptrofs.repr ofs)).
  assert (Field : field_compatible t_iovec [StructField _iov_len] p).
  { apply field_compatible_cons. split; [vm_compute;tauto|exact Fit]. }
  destruct (@ScalarFieldStore.store_owned_scalar_field TraceWriteAll.CompSpecs jm t_iovec [StructField _iov_len] Mint64 (addr,rest)
    (Vlong len) (Vlong len) p R Field eq_refl eq_refl (JMeq_refl _) I
    ltac:(apply TraceRecordWrite.scalar_round_trip;reflexivity) Own) as (after & Store & _ & Ret).
  rewrite field_compatible_field_address in Store by exact Field.
  change (Mem.store Mint64 (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr ofs) (Ptrofs.repr 8))) (Vlong len) = Some (m_dry after)) in Store.
  rewrite ptrofs_add_repr, Ptrofs.unsigned_repr in Store by lia. exists after. exact (conj Store Ret).
Qed.
Theorem iovec_copy_store jm b ofs addr len R : isptr addr -> 0 <= ofs -> ofs + 8 <= Ptrofs.max_unsigned ->
  (data_at_ Tsh t_iovec (Vptr b (Ptrofs.repr ofs)) * R)%logic (m_phi jm) ->
  exists after, Mem.storebytes (m_dry jm) b ofs (iovec_bytes addr len) = Some (m_dry after) /\
    (data_at Tsh t_iovec (pair_repr addr len) (Vptr b (Ptrofs.repr ofs)) * R)%logic (m_phi after).
Proof.
  intros Pointer Start Limit Own.
  destruct (iovec_base jm b ofs addr _ R Pointer ltac:(lia) Own) as (mid & A & Mid).
  destruct (iovec_len mid b ofs addr _ len R Start Limit Mid) as (after & B & Ret).
  exists after. exact (conj (proj2 (descriptor_bytes _ _ _ _ _ _ _ A B)) Ret).
Qed.
