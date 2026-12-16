From Coq Require Import Lia.
From VST.msl Require Import predicates_hered.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops semax_call res_predicates rmaps rmaps_lemmas.
From compcert Require Import Memdata.
From SemFlow Require Import ConfigOwned ConfigHeap ConfigAllocation.
From SemFlow Require ConfigWords WritevMemory.
Import JuicyMemOps.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Theorem alloc_buffer_preserves_frame jm n m' b (R : mpred) :
  0 <= n < Ptrofs.modulus -> Mem.alloc (m_dry jm) 0 n = (m', b) -> R (m_phi jm) ->
  exists jm', m_dry jm' = m' /\ ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    (R * allocation_at (id_allocation b n))%logic (m_phi jm').
Proof.
  intros Fit Alloc Frame.
  destruct (juicy_mem_alloc jm 0 n) as [jm' block] eqn:Allocate.
  pose proof (juicy_mem_alloc_succeeds _ _ _ _ _ Allocate) as Dry.
  rewrite Alloc in Dry. inversion Dry; subst m' block.
  exists jm'. split; [reflexivity |]. split; [eapply alloc_preserves_ghost; exact Allocate |].
  eapply juicy_mem_alloc_block; eassumption.
Qed.

Local Lemma stored_resource m phi loc :
  resource_at (inflate_store m phi) loc =
  match resource_at phi loc with
  | YES sh read (VAL _) _ => YES sh read (VAL (contents_at m loc)) NoneP
  | r => r
  end.
Proof.
  unfold inflate_store. rewrite resource_at_make_rmap.
  generalize (resource_at_approx phi loc).
  destruct (resource_at phi loc) as [| ? ? k ? |]; simpl; auto. now destruct k.
Qed.

Local Lemma store_preserves_identity_at m phi loc :
  identity (phi @ loc) -> inflate_store m phi @ loc = phi @ loc.
Proof.
  intro Empty. rewrite stored_resource.
  destruct (phi @ loc); try reflexivity. exfalso. eapply YES_not_identity. exact Empty.
Qed.

(* The updated range has the full share. The caller's framed resource
   map can be reused verbatim, including cells in the rest of the block. *)
Theorem write_owned_bytes_preserves_frame jm b bs m' (R : mpred) :
  0 < Zlength bs < Ptrofs.modulus ->
  Mem.storebytes (m_dry jm) b 0 (map Byte bs) = Some m' ->
  (allocation_at (id_allocation b (Zlength bs)) * R)%logic (m_phi jm) ->
  exists jm', m_dry jm' = m' /\ ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    (WritevMemory.byte_array Tsh bs (Vptr b Ptrofs.zero) * R)%logic (m_phi jm').
Proof.
  intros Fit Store Own.
  pose proof (allocation_at_range (id_allocation b (Zlength bs)) (proj1 Fit)) as Span.
  assert (Range : (VALspec_range (Zlength bs) Tsh (b, 0) * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [apply VST.msl.seplog.sepcon_derives; [exact Span | apply VST.msl.seplog.derives_refl] | exact Own]. }
  destruct Range as (part & frame & Joined & Cells & Frame).
  set (jm' := storebytes_juicy_mem jm m' b 0 (map Byte bs) Store).
  exists jm'. split; [reflexivity |]. split; [apply storebytes_preserves_ghost |].
  pose (changed := inflate_store m' part).
  exists changed, frame. split; [|split; [|exact Frame]].
  - apply resource_at_join2.
    + unfold changed, jm'. simpl m_phi. unfold inflate_store at 1 2. rewrite !level_make_rmap.
      exact (proj1 (join_level _ _ _ Joined)).
    + unfold jm'. simpl m_phi. unfold inflate_store. rewrite level_make_rmap.
      exact (proj2 (join_level _ _ _ Joined)).
    + intros loc. pose proof (resource_at_join _ _ _ loc Joined) as JoinAt.
      unfold changed, jm'. simpl m_phi.
      specialize (Cells loc). unfold VALspec_range in Cells. cbn in Cells.
      destruct (adr_range_dec (b, 0) (Zlength bs) loc) as [Inside | Outside].
      * rewrite !stored_resource.
        destruct Cells as (old & read & Cell). rewrite Cell in JoinAt |- *.
        destruct (YES_join_full _ _ _ _ _ _ JoinAt) as (sh & nonread & NoCell); [apply WritevMemory.writable_errno_share |].
        rewrite NoCell in JoinAt |- *. inversion JoinAt; subst. constructor. assumption.
      * change (identity (part @ loc)) in Cells.
        rewrite store_preserves_identity_at by exact Cells. rewrite stored_resource.
        destruct (m_phi jm @ loc) as [| sh read k pp |] eqn:At; [exact JoinAt | |exact JoinAt].
        destruct k; try exact JoinAt.
        destruct (juicy_mem_contents _ _ _ _ _ _ At) as (Pred & Bytes). subst pp.
        assert (Outside' : ~ adr_range (b, 0) (Zlength (map Byte bs)) loc) by now rewrite Zlength_map.
        rewrite (storebytes_phi_elsewhere_eq _ _ _ _ _ Store _ _ _ _ Outside' At).
        exact JoinAt.
    + unfold changed, jm'. simpl m_phi. unfold inflate_store at 1 2. rewrite !ghost_of_make_rmap.
      exact (ghost_of_join _ _ _ Joined).
  - pose proof (stored_bytes_data_at (cs := ConfigWords.CompSpecs) b Ptrofs.zero bs) as Convert.
    rewrite Ptrofs.unsigned_zero, SeparationLogic.derives_eq in Convert.
    apply Convert; [lia |].
    unfold stored_byte_span. intro loc. cbn. unfold changed.
    specialize (Cells loc). unfold VALspec_range in Cells. cbn in Cells.
    destruct (adr_range_dec (b, 0) (Zlength bs) loc) as [Inside | Outside].
    + rewrite stored_resource. destruct Cells as (old & read & Cell). rewrite Cell. exists read.
      destruct loc as (peer, pos). destruct Inside as (Same & Bounds). cbn in Same, Bounds. subst peer.
      rewrite (contents_of_storebytes _ _ _ _ _ Store) by (rewrite Zlength_map; lia).
      cbn [snd]. now rewrite Z.sub_0_r.
    + change (identity (part @ loc)) in Cells.
      change (identity (inflate_store m' part @ loc)).
      now rewrite store_preserves_identity_at.
Qed.
