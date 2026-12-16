From Coq Require Import Lia ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionDelayStack ProductionParent ProductionStartupFrame.
From SemFlow Require ProductionWaitFrame ScalarStore WorkerDelay WorkerSpawnResources WritevMemory.

#[local] Existing Instance WorkerDelay.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.

Definition ticks z := Vlong (Int64.repr z).
Definition timer_cells slot (s ns : val) :=
  (data_at Tsh tlong s (Vptr slot Ptrofs.zero) * data_at Tsh tlong ns (Vptr slot (Ptrofs.repr 8)))%logic.
Definition timer_frame slot s ns (P : mpred) := (timer_cells slot s ns * P)%logic.

Lemma timer_cells_empty slot : memory_block Tsh 16 (Vptr slot Ptrofs.zero) = timer_cells slot Vundef Vundef.
Proof.
  change (memory_block Tsh 16 (Vptr slot Ptrofs.zero) =
    (data_at_ Tsh tlong (Vptr slot Ptrofs.zero) * data_at_ Tsh tlong (Vptr slot (Ptrofs.repr 8)))%logic).
  rewrite <- !memory_block_data_at_ by (unfold field_compatible, size_compatible, align_compatible;
    repeat split; try reflexivity; try exact I; try (apply la_env_cs_sound; reflexivity); vm_compute; congruence).
  apply (memory_block_split Tsh slot 0 8 8); change Ptrofs.modulus with 18446744073709551616; lia.
Qed.

Lemma timer_frame_private slot b s ns P : slot <> b -> private_to b P -> private_to b (timer_frame slot s ns P).
Proof.
  intros Different Outside bytes. apply WorkerSpawnResources.sepcon_private; [|apply Outside].
  apply WorkerSpawnResources.sepcon_private; apply WorkerSpawnResources.data_at_private;
    intros view [= <-]; exact Different.
Qed.

Lemma forget_timer jm slot s ns P : (timer_frame slot s ns P * TT)%logic (m_phi jm) ->
  (delay_frame slot P * TT)%logic (m_phi jm).
Proof.
  intro Own. eapply WritevMemory.use_derives; [|exact Own]. unfold delay_frame, timer_frame.
  rewrite timer_cells_empty. apply VST.msl.seplog.sepcon_derives; [|apply VST.msl.seplog.derives_refl].
  apply VST.msl.seplog.sepcon_derives; [|apply VST.msl.seplog.derives_refl].
  apply VST.msl.seplog.sepcon_derives; apply data_at_data_at_.
Qed.

Lemma timer_load jm slot s ns F : WorkerDelay.ts_norm s ns ->
  (timer_cells slot (ticks s) (ticks ns) * F)%logic (m_phi jm) ->
  read_timespec (m_dry jm) (Vptr slot Ptrofs.zero) = Some (s, ns).
Proof.
  intros [Sec Nsec] Own. unfold timer_cells in Own. rewrite VST.msl.seplog.sepcon_assoc in Own.
  pose proof (ScalarStore.load_owned_scalar jm tlong Mint64 _ (ticks s) _ (ticks s)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Own) as S.
  rewrite <- VST.msl.seplog.sepcon_assoc, (VST.msl.seplog.sepcon_comm (data_at _ _ _ _) (data_at _ _ _ _)),
    VST.msl.seplog.sepcon_assoc in Own.
  pose proof (ScalarStore.load_owned_scalar jm tlong Mint64 _ (ticks ns) _ (ticks ns)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Own) as N.
  unfold read_timespec. cbn [add_byte_offset]. rewrite Ptrofs.add_zero_l, S, N.
  unfold ticks. now rewrite !Int64.signed_repr by rep_lia.
Qed.

Lemma timer_store_seconds jm slot old other s F :
  (timer_cells slot old other * F)%logic (m_phi jm) -> exists after,
    Mem.store Mint64 (m_dry jm) slot 0 (ticks s) = Some (m_dry after) /\
    (timer_cells slot (ticks s) other * F)%logic (m_phi after).
Proof.
  unfold timer_cells. rewrite !VST.msl.seplog.sepcon_assoc. intro Own.
  destruct (ScalarStore.scalar_store jm tlong Mint64 old (ticks s) _ _ old (ticks s) eq_refl eq_refl
    (JMeq_refl _) (JMeq_refl _) I (decode_encode_val_general (ticks s) Mint64 Mint64) Own)
    as (after & Store & _ & Frame). exists after. exact (conj Store Frame).
Qed.

Lemma timer_store_nanos jm slot other old ns F :
  (timer_cells slot other old * F)%logic (m_phi jm) -> exists after,
    Mem.store Mint64 (m_dry jm) slot 8 (ticks ns) = Some (m_dry after) /\
    (timer_cells slot other (ticks ns) * F)%logic (m_phi after).
Proof.
  unfold timer_cells. rewrite !(VST.msl.seplog.sepcon_comm (data_at _ _ _ (Vptr slot Ptrofs.zero)) (data_at _ _ _ _)),
    !VST.msl.seplog.sepcon_assoc. intro Own.
  destruct (ScalarStore.scalar_store jm tlong Mint64 old (ticks ns) _ _ old (ticks ns) eq_refl eq_refl
    (JMeq_refl _) (JMeq_refl _) I (decode_encode_val_general (ticks ns) Mint64 Mint64) Own)
    as (after & Store & _ & Frame). exists after. exact (conj Store Frame).
Qed.

Theorem interrupted_timer_frame jm slot old other eb eo s ns F written out :
  (timer_cells slot old other * (errno_bytes eb eo * F))%logic (m_phi jm) ->
  write_timespec (m_dry jm) (Vptr slot Ptrofs.zero) s ns = Some written ->
  Mem.store Mint32 written eb (Ptrofs.unsigned eo) (int_arg 4) = Some out ->
  exists after, m_dry after = out /\ (timer_cells slot (ticks s) (ticks ns) * (errno_bytes eb eo * F))%logic (m_phi after).
Proof.
  intros Own Write Error. destruct (timer_store_seconds _ _ _ _ s _ Own) as (middle & S & First).
  destruct (timer_store_nanos _ _ _ _ ns _ First) as (ready & N & Both).
  change (match Mem.store Mint64 (m_dry jm) slot 0 (ticks s) with
    | Some m => Mem.store Mint64 m slot 8 (ticks ns) | None => None end = Some written) in Write.
  rewrite S, N in Write. injection Write as <-.
  rewrite <- VST.msl.seplog.sepcon_assoc, (VST.msl.seplog.sepcon_comm (timer_cells _ _ _) (errno_bytes _ _)),
    VST.msl.seplog.sepcon_assoc in Both |- *.
  exact (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Both Error).
Qed.
