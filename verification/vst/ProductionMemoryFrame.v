From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps.
From compcert Require Import Maps.

(* Temporary allocations may advance nextblock. Once their permissions have
   been released the old share and ghost structure still describes the heap. *)
Local Definition refresh (jm : juicy_mem) m
    (Access : forall b ofs k, PMap.get b (Mem.mem_access m) ofs k =
      PMap.get b (Mem.mem_access (m_dry jm)) ofs k)
    (Later : Ple (Mem.nextblock (m_dry jm)) (Mem.nextblock m)) : juicy_mem.
Proof.
  refine (mkJuicyMem m (inflate_store m (m_phi jm)) _ _ _ _).
  - intros sh rd v loc pp Cell. unfold inflate_store in Cell. rewrite resource_at_make_rmap in Cell.
    destruct (m_phi jm @ loc); try destruct k; inversion Cell; auto.
  - intro loc. pose proof (juicy_mem_access jm loc) as Before.
    unfold inflate_store. rewrite resource_at_make_rmap. unfold Memory.access_at in *.
    rewrite Access. destruct (m_phi jm @ loc); try destruct k; auto.
  - intro loc. pose proof (juicy_mem_max_access jm loc) as Before.
    unfold inflate_store. rewrite resource_at_make_rmap. unfold max_access_at, Memory.access_at in *.
    rewrite Access. destruct (m_phi jm @ loc); try destruct k; auto.
  - intros loc New. unfold inflate_store. rewrite resource_at_make_rmap.
    rewrite (juicy_mem_alloc_cohere jm loc); [reflexivity|]. unfold Ple in Later. lia.
Defined.

Local Lemma value_readable jm b ofs sh rd v pp :
  m_phi jm @ (b, ofs) = YES sh rd (VAL v) pp -> Mem.perm (m_dry jm) b ofs Cur Readable.
Proof.
  intro Cell. pose proof (juicy_mem_access jm (b, ofs)) as Access.
  rewrite Cell in Access. unfold Mem.perm. change (Mem.perm_order' (Memory.access_at (m_dry jm) (b, ofs) Cur) Readable).
  rewrite Access. cbn [perm_of_res]. unfold perm_of_sh.
  destruct (writable0_share_dec sh); [destruct (eq_dec sh Share.top)|rewrite if_true by exact rd]; constructor.
Qed.

Theorem unchanged_preserves_private_frame (P : block -> Z -> Prop)
    (dec : forall b ofs, {P b ofs} + {~ P b ofs}) jm m owned frame :
  Mem.unchanged_on P (m_dry jm) m ->
  (forall b ofs k, PMap.get b (Mem.mem_access m) ofs k = PMap.get b (Mem.mem_access (m_dry jm)) ofs k) ->
  sepalg.join owned frame (m_phi jm) ->
  (forall b ofs, ~ P b ofs -> writable (b, ofs) owned) ->
  exists after rest, m_dry after = m /\ level after = level jm /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\ sepalg.join rest frame (m_phi after) /\
    ghost_of rest = ghost_of owned /\
    (forall b ofs, P b ofs -> rest @ (b, ofs) = owned @ (b, ofs)) /\
    (forall b ofs, ~ P b ofs -> rest @ (b, ofs) = inflate_store m owned @ (b, ofs)).
Proof.
  intros Same Access Joined Private.
  pose (after := refresh jm m Access (Mem.unchanged_on_nextblock _ _ _ Same)).
  assert (Level : level (m_phi after) = level (m_phi jm)).
  { unfold after, refresh. cbn [m_phi]. unfold inflate_store. apply level_make_rmap. }
  assert (Ghost : ghost_of (m_phi after) = ghost_of (m_phi jm)).
  { unfold after, refresh. cbn [m_phi]. unfold inflate_store. apply ghost_of_make_rmap. }
  assert (Kept : forall b ofs, P b ofs -> m_phi after @ (b, ofs) = m_phi jm @ (b, ofs)).
  { intros b ofs Safe. unfold after, refresh. cbn [m_phi]. unfold inflate_store. rewrite resource_at_make_rmap.
    pose proof (resource_at_approx (m_phi jm) (b, ofs)) as Approx.
    destruct (m_phi jm @ (b, ofs)) as [|sh rd k pp|] eqn:Cell; try reflexivity.
    destruct k as [v| |]; try exact Approx.
    destruct (juicy_mem_contents jm _ _ _ _ _ Cell) as [Value ->].
    assert (Read := value_readable _ _ _ _ _ _ _ Cell).
    unfold contents_at in *. cbn [fst snd] in *.
    now rewrite (Mem.unchanged_on_contents _ _ _ Same b ofs Safe Read), Value. }
  destruct (join_level _ _ _ Joined) as [OwnedLevel FrameLevel].
  pose (patch loc := if dec (fst loc) (snd loc) then owned @ loc else inflate_store m owned @ loc).
  assert (Approx : resource_fmap (approx (level owned)) (approx (level owned)) oo patch = patch).
  { extensionality loc. unfold compose, patch. destruct (dec (fst loc) (snd loc)).
    - apply resource_at_approx.
    - assert (L : level (inflate_store m owned) = level owned) by (unfold inflate_store; apply level_make_rmap).
      rewrite <- L. apply resource_at_approx. }
  destruct (make_rmap patch (ghost_of owned) (level owned) Approx (ghost_of_approx owned))
    as (rest & RefLevel & RefAt & RefGhost).
  exists after, rest. split; [reflexivity|]. split; [exact Level|]. split; [exact Ghost|]. split.
  - apply resource_at_join2; [congruence|congruence| |].
    + intros [b ofs]. rewrite RefAt. unfold patch. cbn [fst snd]. destruct (dec b ofs) as [Out|In].
      * rewrite (Kept _ _ Out). eapply resource_at_join; exact Joined.
      * pose proof (resource_at_join _ _ _ (b, ofs) Joined) as At.
        destruct (writable_e (Private _ _ In)) as (sh & rd & v & pp & Cell & Write).
        unfold after, refresh. cbn [m_phi]. unfold inflate_store. rewrite !resource_at_make_rmap.
        rewrite Cell in At |- *.
        inv At; [constructor; assumption|].
        exfalso. eapply VST.veric.shares.join_writable0_readable; eassumption.
    + rewrite RefGhost, Ghost. eapply ghost_of_join; exact Joined.
  - split; [exact RefGhost|]. split; intros b ofs Out; rewrite RefAt; unfold patch;
      cbn [fst snd]; now destruct (dec b ofs).
Qed.
