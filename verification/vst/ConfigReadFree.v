From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ConfigOwned ConfigHeap ConfigHeapCalls ConfigReadFields HeapOracle.
From SemFlow Require ConfigLibc ConfigTask WritevMemory.

Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.


Lemma live_after_free left right a jm m' :
  Mem.free (m_dry jm) (id_block a) 0 (id_size a) = Some m' ->
  ConfigLibc.live_id_blocks (left ++ a :: right) (m_dry jm) ->
  ConfigLibc.live_id_blocks (left ++ right) m'.
Proof.
  intros Released Valid. unfold ConfigLibc.live_id_blocks in *.
  apply Forall_app in Valid as [L R]. inversion R; subst.
  apply Forall_app. split; eapply Forall_impl; try eassumption;
    unfold Mem.valid_block; intros alloc Live;
    erewrite Mem.nextblock_free by exact Released; exact Live.
Qed.

Lemma table_delete_preserves_distinct left a right :
  NoDup (map id_block (left ++ a :: right)) -> NoDup (map id_block (left ++ right)).
Proof. rewrite !map_app. cbn [map]. apply NoDup_remove_1. Qed.

(* Realize the cleanup call from a reader heap, including NULL, with any
   other live allocations still present in their original order. *)
Theorem reader_free_realizes_contract jm a left right (R : mpred) k :
  let before := left ++ allocation_member a ++ right in
  let after := left ++ right in
  allocation_size_positive a -> heap_matches before jm ->
  (optional_allocation a * (heap_ids before * R))%logic (m_phi jm) ->
  exists m' jm',
    free_call before
      (free_request (ConfigTask.duplicate_address a) k (m_dry jm))
      after (Clight.Returnstate Vundef k m') /\
    m_dry jm' = m' /\ heap_matches after jm' /\ (heap_ids after * R)%logic (m_phi jm').
Proof.
  destruct a as [a |]; cbn [allocation_member optional_allocation allocation_size_positive app ConfigTask.duplicate_address].
  - intros Size (Oracle & Live & Distinct) Owned.
    destruct (free_call_preserves_frame jm a [] _ k Size Owned)
      as (m' & Released & _ & Frame).
    set (jm1 := free_juicy_mem jm m' (id_block a) 0 (id_size a) Released) in Frame.
    assert (At1 : hd_error (ghost_of (m_phi jm1)) = Some (oracle_entry (heap_members (left ++ a :: right)))).
    { unfold jm1. now rewrite free_preserves_ghost. }
    destruct (replace_oracle_preserves_frame _ (heap_members (left ++ right)) jm1 R At1 Frame)
      as (jm2 & Dry & _ & _ & Ghost & Post).
    change (m_dry jm2 = m') in Dry. exists m', jm2.
    split; [constructor; now constructor | split; [exact Dry | split; [|exact Post]]].
    unfold heap_matches. rewrite Dry, Ghost. split; [reflexivity | split].
    + eapply live_after_free; eassumption.
    + now apply table_delete_preserves_distinct in Distinct.
  - intros _ Heap Owned. exists (m_dry jm), jm. split.
    + apply ExecFree, FreeNull.
    + split; [reflexivity | split; [exact Heap |]].
      eapply WritevMemory.use_derives; [|exact Owned]. cancel.
Qed.
