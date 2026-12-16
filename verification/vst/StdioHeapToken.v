From VST.floyd Require Import proofauto.
From VST.msl Require Import ghost predicates_hered psepalg.
From VST.veric Require Import ghosts ghost_PCM compcert_rmaps juicy_mem juicy_extspec semax_lemmas.
From VST.veric Require fupd.
From SemFlow Require Import HeapOracle StdioToken.

Local Transparent mpred Nveric Sveric.

Local Definition oracle_ref_entry {A} (value : A) := Some (ext_ref value, NoneP).

Local Lemma heap_frame_pairs_with_reference {A} (value : A) jm :
  hd_error (ghost_of (m_phi jm)) = Some (oracle_entry value) ->
  joins (ghost_of (m_phi jm)) (own.ghost_approx jm [oracle_ref_entry value]).
Proof.
  intro Has. rewrite (level_juice_level_phi jm).
  change (joins (ghost_of (m_phi jm)) [oracle_ref_entry value]).
  destruct (ghost_of (m_phi jm)) as [|head rest]; [discriminate |]. injection Has as Head. subst head.
  exists (Some (ext_both value, NoneP) :: rest). constructor.
  - unfold oracle_entry, oracle_ref_entry. constructor. split; [apply semax_prog.ext_ref_join | repeat constructor].
  - constructor.
Qed.

Local Lemma oracle_owned_in_frame {A} (value : A) rho R :
  (has_ext value * R)%logic rho -> join_sub [oracle_entry value] (ghost_of rho).
Proof.
  rewrite oracle_ownership. intros (token & frame & Whole & [_ Has] & _).
  change (join_sub [oracle_entry value] (ghost_of token)) in Has.
  eapply join_sub_trans; [exact Has |]. exists (ghost_of frame). now apply ghost_of_join.
Qed.

(* Full ownership at index zero rules out an extra fraction. The framed
   reference rules out the update introducing an extra reference there. *)
Local Lemma oracle_entry_from_reference {A} (value : A) part head after :
  join (oracle_entry value) part head -> join head (oracle_ref_entry value) after ->
  head = oracle_entry value.
Proof.
  intros Owned Ref. destruct part as [[g p] |]; [|now inv Owned].
  unfold oracle_entry, oracle_ref_entry in *.
  destruct head as [[gout pout] |]; [|solve [inversion Owned]].
  assert (pout = NoneP) by (symmetry; eapply fupd.join_preds; exact Owned).
  subst pout. inv Owned.
  match goal with J : join (_, _) (_, _) (_, _) |- _ => destruct J as [Elem _] end.
  cbn in Elem.
  unfold ext_ghost in Elem. inv Elem. apply inj_pair2 in H1. subst a0.
  destruct b0 as [[[part who] |] ref], c0 as [observed other]; unfold join in H3; simpl in H3.
  - destruct observed as [[received seen] |]; simpl in H3; [|tauto].
    destruct H3 as [(_ & NotBot & Shares & _) _].
    exfalso. apply NotBot, only_bot_joins_top. exists received. exact Shares.
  - destruct H3 as [Same RefPart]. destruct observed as [owned |]; simpl in Same; try contradiction.
    subst owned. destruct ref as [shared |].
    + inv RefPart. inv Ref. destruct a3 as [gout pout']. destruct H1 as [Collision _]. cbn in Collision.
      unfold ext_ref in Collision. inv Collision. apply inj_pair2 in H1, H2. subst a1 b0.
      unfold join in H3. destruct H3 as [_ NoRef]. cbn in NoRef. inv NoRef. contradiction.
    + inv RefPart; replace vc with (valid_ext value) by apply proof_irr; reflexivity.
Qed.

Local Lemma oracle_head_from_reference {A} (value : A) jm :
  join_sub [oracle_entry value] (ghost_of (m_phi jm)) ->
  joins (ghost_of (m_phi jm)) (own.ghost_approx jm [oracle_ref_entry value]) ->
  hd_error (ghost_of (m_phi jm)) = Some (oracle_entry value).
Proof.
  intros (extension & Join) Ref.
  change (joins (ghost_of (m_phi jm)) [oracle_ref_entry value]) in Ref.
  destruct Ref as (both & Ref).
  destruct extension as [|other tail].
  - pose proof (ghost_identity1 _ _ (join_comm Join)) as <-. reflexivity.
  - inv Join. rewrite <- H4 in Ref. inv Ref. cbn. f_equal. eapply oracle_entry_from_reference; eassumption.
Qed.

Theorem stdio_rebind_preserves_heap_oracle {A B} jm slot previous next (old new : A) (heap : B) R :
  hd_error (ghost_of (m_phi jm)) = Some (oracle_entry heap) ->
  (stdio_at slot previous old * (has_ext heap * R))%logic (m_phi jm) ->
  exists jm', jm_update jm jm' /\ hd_error (ghost_of (m_phi jm')) = Some (oracle_entry heap) /\
    (stdio_at slot next new * (has_ext heap * R))%logic (m_phi jm').
Proof.
  intros Head Owned.
  assert (Update : own.bupd (stdio_at slot next new * (has_ext heap * R))%logic (m_phi jm)).
  { eapply derives_trans with (Q := (own.bupd (stdio_at slot next new) * (has_ext heap * R))%logic).
    - apply sepcon_derives; [apply exclusive_update | apply derives_refl].
    - apply own.bupd_frame_r.
    - exact Owned. }
  destruct (bupd_jm_bupd jm _ _ Update (heap_frame_pairs_with_reference heap jm Head))
    as (jm' & Updated & Post & Reference).
  exists jm'. split; [exact Updated | split; [|exact Post]].
  eapply oracle_head_from_reference; [|exact Reference].
  apply oracle_owned_in_frame with (R := (R * stdio_at slot next new)%logic).
  rewrite <- VST.msl.seplog.sepcon_assoc, (VST.msl.seplog.sepcon_comm _ (stdio_at slot next new)).
  exact Post.
Qed.

Theorem stdio_update_preserves_heap_oracle {A B} jm slot handle (old new : A) (heap : B) R :
  hd_error (ghost_of (m_phi jm)) = Some (oracle_entry heap) ->
  (stdio_at slot handle old * (has_ext heap * R))%logic (m_phi jm) ->
  exists jm', jm_update jm jm' /\ hd_error (ghost_of (m_phi jm')) = Some (oracle_entry heap) /\
    (stdio_at slot handle new * (has_ext heap * R))%logic (m_phi jm').
Proof. apply stdio_rebind_preserves_heap_oracle. Qed.
