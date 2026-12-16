From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ConfigOwned ConfigTask ConfigLibc ConfigAllocation ConfigHeap HeapOracle.
From SemFlow Require ConfigNumber ConfigWords ProcessCore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition heap_matches ids jm :=
  hd_error (ghost_of (m_phi jm)) = Some (oracle_entry (heap_members ids)) /\
  live_id_blocks ids (m_dry jm) /\ NoDup (map id_block ids).

Lemma distinct_snoc {A : Type} (xs : list A) x :
  NoDup xs -> ~ In x xs -> NoDup (xs ++ [x]).
Proof.
  intros Distinct Fresh. induction Distinct as [|y ys YNotIn YDistinct IH]; simpl.
  - constructor; [tauto | constructor].
  - constructor.
    + intro Found. apply in_app_or in Found as [Found | Found]; [contradiction |].
      simpl in Found. destruct Found as [Eq | []]. subst y. apply Fresh. now left.
    + apply IH. intro Found. apply Fresh. now right.
Qed.

Definition dup_resources sh src bytes pr e ids (R : mpred) :=
  (cstring sh bytes src * (ConfigNumber.errno_at (ProcessCore.errno_cell pr) e * (heap_ids ids * R)))%logic.

(* Each modeled strdup transition implements the memory part of the
   declared VST contract, including the actual change of heap oracle. *)
Theorem strdup_call_realizes_contract jm pr sh src bytes old ids (R : mpred) r m' :
  readable_share sh -> heap_matches ids jm ->
  dup_resources sh src bytes pr old ids R (m_phi jm) ->
  libc_strdup pr src (m_dry jm) r m' ->
  exists jm' e, m_dry jm' = m' /\ duplicate_result ids bytes r /\
    heap_matches (duplicate_allocations ids r) jm' /\
    (duplicate_content bytes r * dup_resources sh src bytes pr e
       (duplicate_allocations ids r) R)%logic (m_phi jm').
Proof.
  intros Read (Oracle & Live & Distinct) Owned Step.
  pose proof (owned_cstring_load jm sh src bytes _ Read Owned) as DryCString.
  destruct (strdup_dry_post pr src ids bytes _ _ _ DryCString Live Step) as (Result & StillLive & Memory).
  destruct r as [a |].
  - destruct (strdup_success_preserves_frame pr jm sh src bytes a m' _ Read Owned Step)
      as (jm1 & Dry1 & Ghost1 & Owned1).
    assert ((heap_ids ids * (cstring Tsh bytes (id_pointer a) *
               (cstring sh bytes src * (ConfigNumber.errno_at (ProcessCore.errno_cell pr) old * R))))%logic
              (m_phi jm1)) as Before.
    { eapply WritevMemory.use_derives; [|exact Owned1]. unfold heap_ids. cancel. }
    assert (hd_error (ghost_of (m_phi jm1)) = Some (oracle_entry (heap_members ids))) as At1 by now rewrite Ghost1.
    destruct (replace_oracle_preserves_frame (heap_members ids) (heap_members (ids ++ [a])) jm1 _ At1 Before)
      as (jm2 & Dry2 & _ & _ & Ghost2 & After).
    exists jm2, old. split; [congruence | split; [exact Result |]].
    split.
    + unfold heap_matches. cbn [duplicate_allocations]. split; [now rewrite Ghost2 | split; [now rewrite Dry2, Dry1 |]].
      rewrite map_app. apply distinct_snoc; [exact Distinct | exact (proj2 Result)].
    + eapply WritevMemory.use_derives; [|exact After]. unfold dup_resources, duplicate_content, duplicate_allocations, heap_ids.
      cancel.
  - assert ((ConfigNumber.errno_at (ProcessCore.errno_cell pr) old *
               (cstring sh bytes src * (heap_ids ids * R)))%logic (m_phi jm)) as Before.
    { eapply WritevMemory.use_derives; [|exact Owned]. unfold dup_resources. cancel. }
    destruct (WritevMemory.errno_mapsto_store_frame_and_ghost jm pr old 12 _ m' Before Memory)
      as (jm' & Dry & Ghost & After).
    exists jm', (Int.repr 12). split; [exact Dry | split; [exact Result |]].
    split.
    + cbn [duplicate_allocations]. unfold heap_matches. now rewrite Ghost, Dry.
    + eapply WritevMemory.use_derives; [|exact After]. unfold dup_resources, duplicate_content, duplicate_allocations.
      change (ProcessCore.int_arg 12) with (Vint (Int.repr 12)). fold (ConfigNumber.errno_at (ProcessCore.errno_cell pr) (Int.repr 12)).
      cancel.
Qed.

Lemma free_preserves_ghost jm m' b lo hi (Released : Mem.free (m_dry jm) b lo hi = Some m') :
  ghost_of (m_phi (free_juicy_mem jm m' b lo hi Released)) = ghost_of (m_phi jm).
Proof. simpl m_phi. unfold inflate_free. apply ghost_of_make_rmap. Qed.

(* Once the head allocation's ownership holds, the dry free exists and
   the same deallocation is reflected in the oracle used by VST. *)
Theorem free_call_realizes_contract jm a ids (R : mpred) k :
  0 < id_size a -> heap_matches (a :: ids) jm ->
  (allocation_at a * (heap_ids (a :: ids) * R))%logic (m_phi jm) ->
  exists m' jm',
    free_call (a :: ids)
      (free_request (id_pointer a) k (m_dry jm))
      ids (Clight.Returnstate Vundef k m') /\
    m_dry jm' = m' /\ heap_matches ids jm' /\ (heap_ids ids * R)%logic (m_phi jm').
Proof.
  intros Size (Oracle & Live & Distinct) Owned.
  destruct (free_call_preserves_frame jm a ids _ k Size Owned) as (m' & Released & Called & Frame).
  set (jm1 := free_juicy_mem jm m' (id_block a) 0 (id_size a) Released) in Frame.
  assert (At1 : hd_error (ghost_of (m_phi jm1)) = Some (oracle_entry (heap_members (a :: ids)))).
  { unfold jm1. now rewrite free_preserves_ghost. }
  destruct (replace_oracle_preserves_frame (heap_members (a :: ids)) (heap_members ids) jm1 R At1 Frame)
    as (jm2 & Dry & _ & _ & Ghost & Post).
  change (m_dry jm2 = m') in Dry. exists m', jm2. split; [exact Called | split; [exact Dry |]].
  split; [|exact Post]. unfold heap_matches. rewrite Ghost, Dry. split; [reflexivity |].
  inversion Distinct; subst. inversion Live; subst. split; [|assumption].
  unfold live_id_blocks in *. eapply Forall_impl; [|eassumption]. intros alloc Valid.
  unfold Mem.valid_block in *. erewrite Mem.nextblock_free by exact Released. exact Valid.
Qed.

Lemma free_head_effect a ids before ids' after :
  NoDup (map id_block (a :: ids)) ->
  libc_free (a :: ids) before (id_pointer a) ids' after ->
  ids' = ids /\ Mem.free before (id_block a) 0 (id_size a) = Some after.
Proof.
  intros Distinct Step. inversion Step as [xs m | left target right m m' Positive Released]; subst.
  destruct left as [|head more].
  - simpl in H. injection H as Head Tail. subst target right. now split.
  - simpl in H. injection H as Head Tail. subst head ids. exfalso.
    inversion Distinct as [|head rest NotIn Remainder]; subst.
    apply NotIn. rewrite map_app. apply in_or_app. right. simpl. auto.
Qed.
