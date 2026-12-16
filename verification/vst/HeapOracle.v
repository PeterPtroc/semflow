From VST.floyd Require Import proofauto.
From VST.msl Require Import ghost predicates_hered psepalg.
From VST.veric Require Import juicy_base juicy_mem own ghost_PCM juicy_extspec.
From VST.veric Require Import ghosts initial_world.

Local Transparent mpred Nveric Sveric.

Definition oracle_entry {Z : Type} (value : Z) := Some (ext_ghost value, NoneP).

Lemma oracle_ownership {Z : Type} (value : Z) :
  has_ext value = Own [oracle_entry value].
Proof.
  unfold has_ext, own, oracle_entry, ext_ghost. apply pred_ext.
  - intros phi [v Owned]. replace v with (valid_ext value) in Owned by apply proof_irr.
    exact Owned.
  - intros phi Owned. exists (valid_ext value). exact Owned.
Qed.

Lemma oracle_entry_join {Z : Type} (old new : Z) frame :
  join (oracle_entry old) frame (oracle_entry old) ->
  join (oracle_entry new) frame (oracle_entry new).
Proof.
  unfold oracle_entry. intros J. destruct frame as [[g p] |]; [|constructor].
  inversion J; subst. destruct H2 as [Elem Preds].
  unfold ext_ghost in Elem. inv Elem.
  apply inj_pair2 in H1, H3. subst a0 c0. simpl in H0. subst g.
  destruct b0 as [[[part value] |] ref]; simpl in H2.
  - destruct H2 as [(_ & NotBot & Shares & _) _].
    exfalso. apply NotBot, only_bot_joins_top. exists Tsh. exact Shares.
  - destruct H2 as [_ Ref]. destruct ref; [inversion Ref |].
    constructor. split; [unfold ext_ghost; constructor; split; [reflexivity | constructor] | exact Preds].
Qed.

Lemma replace_ghost_head_join {Z : Type} (old new : Z) frame tail :
  join [oracle_entry old] frame (oracle_entry old :: tail) ->
  join [oracle_entry new] frame (oracle_entry new :: tail).
Proof.
  intro J. destruct frame as [|head remainder].
  - pose proof (ghost_identity1 _ _ (join_comm J)) as Eq.
    inversion Eq. constructor.
  - inv J. constructor; [eapply oracle_entry_join; eassumption | assumption].
Qed.

Lemma retagged_ghost_closed {Z : Type} (new : Z) phi :
  ghost_fmap (approx (level phi)) (approx (level phi))
    (oracle_entry new :: tl (ghost_of phi)) = oracle_entry new :: tl (ghost_of phi).
Proof.
  pose proof (ghost_of_approx phi) as Fixed. destruct (ghost_of phi); [reflexivity |].
  cbn [ghost_fmap] in Fixed. injection Fixed as _ Tail.
  change (oracle_entry new :: ghost_fmap (approx (level phi)) (approx (level phi)) g = oracle_entry new :: g).
  now rewrite Tail.
Qed.

(* VST starts a program with its authoritative external state at ghost
   index zero. External calls change that value while framing every other
   resource, including ghost resources at other indices. *)
Theorem replace_oracle_preserves_frame {Z : Type} (old new : Z) jm (R : mpred) :
  hd_error (ghost_of (m_phi jm)) = Some (oracle_entry old) ->
  (has_ext old * R)%logic (m_phi jm) ->
  exists jm', m_dry jm' = m_dry jm /\ level jm' = level jm /\
    resource_at (m_phi jm') = resource_at (m_phi jm) /\
    ghost_of (m_phi jm') = oracle_entry new :: tl (ghost_of (m_phi jm)) /\
    (has_ext new * R)%logic (m_phi jm').
Proof.
  intros AtZero Owned. rewrite !oracle_ownership in *.
  destruct Owned as (token & frame & Whole & [TokenCells [extra TokenGhost]] & Frame).
  change (join [oracle_entry old] extra (ghost_of token)) in TokenGhost.
  pose proof (ghost_of_join _ _ _ Whole) as WholeGhost.
  destruct (join_assoc TokenGhost WholeGhost) as (rest & FrameGhost & CombinedGhost).
  assert (Old : ghost_of (m_phi jm) = oracle_entry old :: tl (ghost_of (m_phi jm))).
  { destruct (ghost_of (m_phi jm)) as [|entry tail]; [discriminate |].
    change (Some entry = Some (oracle_entry old)) in AtZero. now injection AtZero as ->. }
  rewrite Old in CombinedGhost. apply (replace_ghost_head_join old new) in CombinedGhost.
  set (next := oracle_entry new :: tl (ghost_of (m_phi jm))).
  pose proof (retagged_ghost_closed new (m_phi jm)) as Fixed.
  fold next in Fixed.
  (* Reserve a token map and a frame map without touching either set of
     physical cells. Approximation keeps the two frame ghost maps legal. *)
  set (next_map := initial_world.set_ghost (m_phi jm) next Fixed).
  assert (CellsNext : resource_at next_map = resource_at (m_phi jm)).
  { unfold next_map, initial_world.set_ghost. apply resource_at_make_rmap. }
  destruct (juicy_mem_resource jm next_map CellsNext) as (jm' & Phi & Dry).
  exists jm'. rewrite Phi. split; [exact Dry |].
  assert (LevelNext : level next_map = level (m_phi jm)).
  { unfold next_map, initial_world.set_ghost. apply level_make_rmap. }
  split; [now rewrite !level_juice_level_phi, Phi, LevelNext | split; [exact CellsNext |]].
  assert (GhostNext : ghost_of next_map = next).
  { unfold next_map, initial_world.set_ghost. apply ghost_of_make_rmap. }
  split; [exact GhostNext |].
  destruct (join_level _ _ _ Whole) as [LevelToken LevelFrame].
  pose (token' := initial_world.set_ghost token [oracle_entry new] eq_refl).
  pose (legal_rest := ghost_fmap (approx (level frame)) (approx (level frame)) rest).
  assert (FixedRest : ghost_fmap (approx (level frame)) (approx (level frame)) legal_rest = legal_rest).
  { unfold legal_rest. rewrite ghost_fmap_fmap, approx_oo_approx. reflexivity. }
  pose (frame' := initial_world.set_ghost frame legal_rest FixedRest).
  exists token', frame'. split; [|split].
  - apply resource_at_join2; unfold token', frame', initial_world.set_ghost;
      try rewrite !level_make_rmap; try congruence.
    + intro loc. rewrite !resource_at_make_rmap, CellsNext. eapply resource_at_join; exact Whole.
    + rewrite !ghost_of_make_rmap, GhostNext. unfold legal_rest. rewrite LevelFrame.
      pose proof (ghost_fmap_join _ _ _ (approx (level (m_phi jm))) (approx (level (m_phi jm)))
        CombinedGhost) as Rejoined.
      change (join [oracle_entry new] (ghost_approx (m_phi jm) rest) (ghost_approx (m_phi jm) next)) in Rejoined.
      rewrite Fixed in Rejoined. exact Rejoined.
  - unfold token', initial_world.set_ghost. split.
    + intro loc. specialize (TokenCells loc). simpl in *. rewrite resource_at_make_rmap. exact TokenCells.
    + simpl. rewrite ghost_of_make_rmap. apply join_sub_refl.
  - eapply pred_upclosed; [|exact Frame]. apply rmap_order.
    unfold frame', initial_world.set_ghost. rewrite level_make_rmap, resource_at_make_rmap, ghost_of_make_rmap.
    repeat split. unfold legal_rest. rewrite <- (ghost_of_approx frame) at 1.
    exists (ghost_fmap (approx (level frame)) (approx (level frame)) extra).
    apply ghost_fmap_join, join_comm, FrameGhost.
Qed.
