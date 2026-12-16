From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops mapsto_memory_block rmaps_lemmas.
From compcert Require Import Memdata Maps.
From SemFlow Require Import ConfigAllocation ProcessCore ProcessProjectionLifecycle.
From SemFlow Require MainClight MainWait MainClose Buffer.
Import JuicyMemOps.

#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic.

Definition zero_bytes size := repeat (Byte Byte.zero) (Z.to_nat size).

Local Lemma zero_bytes_size size : 0 <= size -> Zlength (zero_bytes size) = size.
Proof. intro Nonneg. unfold zero_bytes. rewrite Zlength_correct, repeat_length. lia. Qed.

(* VST's initialization lemma requires ownership of the zero bytes, and
   not merely permission to read them in the dry memory. The allocation
   splits off exactly that ownership and preserves the whole caller frame. *)
Theorem mapping_allocates_zeroes jm allocated b size ready F :
  0 <= size < Ptrofs.modulus ->
  Mem.alloc (m_dry jm) 0 size = (allocated, b) ->
  Mem.storebytes allocated b 0 (zero_bytes size) = Some ready ->
  app_pred F (m_phi jm) ->
  exists after, m_dry after = ready /\
    app_pred (F * SeparationLogic.mapsto_zeros size Tsh (Vptr b Ptrofs.zero)) (m_phi after).
Proof.
  intros Bounds Alloc Store Frame.
  destruct (juicy_mem_alloc jm 0 size) as [ja fresh] eqn:JAlloc.
  pose proof (juicy_mem_alloc_succeeds _ _ _ _ _ JAlloc) as JDry.
  rewrite Alloc in JDry. injection JDry as Dry Block. subst fresh.
  assert (Len : Zlength (zero_bytes size) = size) by (apply zero_bytes_size; lia).
  rewrite <- Dry in Store. rewrite <- Len in JAlloc.
  destruct (join_fresh_stored_bytes jm ja b _ ready Store JAlloc) as (part & Join & Cells).
  exists (storebytes_juicy_mem ja ready b 0 (zero_bytes size) Store).
  split; [reflexivity |]. exists (m_phi jm), part. split; [exact Join |].
  split; [exact Frame |].
  change (mapsto_memory_block.mapsto_zeros size Tsh (Vptr b Ptrofs.zero) part).
  unfold mapsto_memory_block.mapsto_zeros. rewrite Ptrofs.unsigned_zero, Z.add_0_r.
  split; [exact (conj (Z.le_refl 0) (proj2 Bounds)) |].
  rewrite address_mapsto_zeros_eq, Z2Nat.id by lia.
  unfold address_mapsto_zeros'. rewrite Z.max_l by lia.
  intros [peer pos]. simpl. specialize (Cells (peer, pos)). rewrite Len in Cells.
  destruct (adr_range_dec (b, 0) size (peer, pos)) as [[Same In] | Out].
  - unfold adr_range in In, Same. cbn in Same, In. subst peer.
    rewrite Cells. cbn [snd]. unfold zero_bytes.
    rewrite nth_repeat_lt by (apply Z2Nat.inj_lt; lia).
    now exists readable_share_top.
  - change (identity (resource_at part (peer, pos))). rewrite Cells. apply core_identity.
Qed.

Definition shared_size := sizeof MainClose.t_shared.
Definition zero_shared p := data_at Tsh MainClose.t_shared (zero_val MainClose.t_shared) p.

Local Lemma shared_pointer_compatible b :
  field_compatible MainClose.t_shared [] (Vptr b Ptrofs.zero).
Proof.
  repeat split; try reflexivity.
  change (align_compatible_rec cenv_cs MainClose.t_shared (Ptrofs.unsigned Ptrofs.zero)).
  rewrite Ptrofs.unsigned_zero. eapply (natural_aligned_sound 8); try reflexivity.
  apply Z.divide_0_r.
Qed.

(* This applies at the successful mmap reply of the linked Clight
   program with the actual size of struct Shared. *)
Theorem mapped_shared_owns_zeroes w pid b w' jm F :
  clight_production_fragment w pid (Mapped b shared_size) w' ->
  (forall p s, PTree.get pid (processes w) = Some p -> life p = Running s -> state_mem s = m_dry jm) ->
  app_pred F (m_phi jm) ->
  exists p k after,
    mapping w' = Some (shared_view b (zero_bytes shared_size)) /\
    PTree.get pid (processes w') = Some (process (parent_pid p) (errno_cell p)
       (Running (Returnstate (Vptr b Ptrofs.zero) k (m_dry after)))) /\
    app_pred (F * zero_shared (Vptr b Ptrofs.zero)) (m_phi after).
Proof.
  intros Step Dry Frame.
  destruct (production_mapping_transition _ _ _ _ _ Step) as
    (_ & p & before & allocated & ready & k & Present & Live & Alloc & Store & ->).
  rewrite (Dry p before Present Live) in Alloc.
  assert (0 <= shared_size < Ptrofs.modulus) as Bounds by (vm_compute; split; congruence).
  destruct (mapping_allocates_zeroes _ _ _ _ _ _ Bounds Alloc Store Frame) as (after & After & Owned).
  exists p, k, after. split; [reflexivity |]. split.
  - unfold update_life. cbn [processes replace_processes replace_mapping]. rewrite PTree.gss, After. reflexivity.
  - revert Owned. apply sepcon_derives; [apply derives_refl |].
    unfold zero_shared, shared_size.
    apply mapsto_zero_data_at_zero; try reflexivity.
    + apply readable_share_top.
    + apply shared_pointer_compatible.
Qed.
