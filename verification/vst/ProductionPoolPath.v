From Coq Require Import Lia List Relation_Operators ZArith.
From compcert Require Import Clight Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessPublication ProductionPoolStore ProductionSharedPath.

Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Lemma peer_load b bytes raw m base peer ch ofs v :
  import_shared (backing b bytes) raw = Some m -> import_shared (backing b bytes) base = Some peer ->
  0 <= ofs -> ofs + size_chunk ch <= Z.of_nat (length bytes) ->
  Mem.load ch m b ofs = Some v -> Mem.load ch peer b ofs = Some v.
Proof.
  intros Import Peer Start Bound Read.
  destruct (Mem.load_loadbytes _ _ _ _ _ Read) as (cells & Data & ->).
  apply Mem.loadbytes_load; [|exact (proj2 (Mem.load_valid_access _ _ _ _ _ Read))].
  rewrite <- (same_mapped_subrange _ _ b _ _ ofs (size_chunk ch) (imported_view_is_current _ _ _ Import)
    (imported_view_is_current _ _ _ Peer) Start ltac:(pose proof (size_chunk_pos ch); lia) Bound). exact Data.
Qed.

Definition pool_image (family : meminj -> mem -> Prop) (allowed : val -> Prop) image :=
  exists v, allowed v /\ forall f base, family f base -> Val.inject f v image.

(* Iterate the shared-store rule with one fixed family. Entry and exit
   imports pin the projected bytes to the actual archived snapshots. *)
Theorem pool_path ge family b n allowed s t raw bytes next target common :
  mapped_path ge b n allowed s t -> projected_pool family b bytes target common -> (exists f, family f raw) ->
  (forall v, allowed v -> exists image, forall f base, family f base -> Val.inject f v image) ->
  Z.of_nat (length bytes) = n -> length next = length bytes ->
  import_shared (backing b bytes) raw = Some (state_mem s) -> import_shared (backing b next) raw = Some (state_mem t) ->
  exists updated, projected_pool family b next target updated /\
    clos_refl_trans_1n mem (mapped_edit target n (pool_image family allowed)) common updated.
Proof.
  intros Path. revert bytes common. induction Path as [s|s mid t (Step & Edit) Tail IH];
    intros bytes common Pool Member Values Size Len Import Direct.
  - pose proof (imported_view_is_current _ _ _ Import) as A. pose proof (imported_view_is_current _ _ _ Direct) as B.
    cbn [shared_block shared_bytes] in A, B. rewrite Len in B. assert (next = bytes) as -> by congruence.
    exists common. split; [exact Pool|constructor].
  - destruct Edit as [Same|(ch & ofs & v & Start & Bound & Permit & Store)].
    + rewrite Same in Import. exact (IH bytes common Pool Member Values Size Len Import Direct).
    + destruct (Values v Permit) as (image & Value).
      apply Z.min_glb_l in Bound.
      destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ Pool Member Import Store Start ltac:(now rewrite Size) Value)
        as (out & changed & L & Refresh & Write & More).
      destruct (IH out changed More Member Values ltac:(now rewrite L) ltac:(congruence) Refresh Direct)
        as (updated & Result & Writes).
      exists updated. split; [exact Result|]. eapply rt1n_trans; [|exact Writes]. right. exists ch, ofs, image.
      exact (conj Start (conj Bound (conj (ex_intro _ v (conj Permit Value)) Write))).
Qed.
