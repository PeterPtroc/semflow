From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps.
From VST.veric Require semax_call.
From compcert Require Import Memdata Memory.
From SemFlow Require Import ProcessCore InitialMemoryFrame SharedImportJuicy WorkerSpawnResources.
From SemFlow Require WritevMemory.

Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.

(* Freeable bytes have the full value share in any coherent juicy memory,
   including snapshots reconstructed after private allocation and fork. *)
Lemma freeable_full_cell jm b ofs :
  Mem.perm (m_dry jm) b ofs Cur Freeable ->
  m_phi jm @ (b, ofs) = value_resource Tsh (contents_at (m_dry jm) (b, ofs)).
Proof.
  intro Perm. change (Mem.perm_order' (Memory.access_at (m_dry jm) (b, ofs) Cur) Freeable) in Perm.
  rewrite (juicy_mem_access jm (b, ofs)) in Perm.
  assert (Full : perm_of_res (m_phi jm @ (b, ofs)) = Some Freeable).
  { destruct (perm_of_res _) as [[| | |]|]; try reflexivity; inversion Perm. }
  destruct (semax_call.perm_of_res_val _ Full) as (v & pp & Cell).
  destruct (juicy_mem_contents jm _ _ _ _ _ Cell) as [Value ->].
  rewrite Cell, Value. unfold value_resource. destruct (readable_share_dec Tsh) as [Read|Unread].
  - f_equal. apply proof_irr.
  - exfalso. apply Unread. exact readable_share_top.
Qed.

(* Split the pool out of the selected process's own refreshed rmap. This
   never joins worlds from two different processes or duplicates a share. *)
Theorem refresh_shared_pool b bytes jm synced P :
  let region := Some (shared_view b bytes) in
  import_shared region (m_dry jm) = Some synced ->
  Mem.range_perm synced b 0 (Zlength bytes) Cur Freeable -> private_assertion region P ->
  (P * TT)%logic (m_phi jm) ->
  exists ready, m_dry ready = synced /\ level ready = level jm /\
    (dry_slice synced Tsh (b, 0) (Zlength bytes) * (P * TT))%logic (m_phi ready).
Proof.
  intros region Import Full Private (part & rest & Joined & Own & Other).
  destruct (import_shared_preserves_frame region jm synced rest part Import (sepalg.join_comm Joined) (Private part Own))
    as (ready & pool & Dry & Level & Merge & _ & _ & Inside).
  assert (Available : owns_slice synced pool Tsh (b, 0) (Zlength bytes)).
  { intros [peer pos] InRange. exists Tsh. split; [apply join_sub_refl|].
    rewrite Inside by (intro Outside; exact (Outside InRange)).
    destruct InRange as (Same & Range). cbn in Same, Range. subst peer. rewrite <- Dry.
    apply freeable_full_cell. rewrite Dry. apply Full. lia. }
  destruct (split_dry_slice _ _ _ _ _ readable_share_top Available) as (shared & remain & Split & Slice & _).
  destruct (sepalg.join_assoc Split Merge) as (frame & Frames & Total).
  exists ready. refine (conj Dry (conj Level _)). exists shared, frame. refine (conj Total (conj Slice _)).
  exists part, remain. exact (conj (sepalg.join_comm Frames) (conj Own I)).
Qed.
