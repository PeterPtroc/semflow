From Coq Require Import ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ProcessCore ProcessFork.

(* Refresh the selected process's memory using the VST storebytes operation.
   Within the mapping the old values are discarded. Shares, step index,
   ghost state and all resources outside the byte range are preserved. *)
Definition outside_mapping region loc : Prop :=
  match region with
  | None => True
  | Some view => ~ adr_range (shared_block view, 0) (Zlength (shared_bytes view)) loc
  end.

Theorem import_shared_reconstructs_juicy region jm synchronized :
  import_shared region (m_dry jm) = Some synchronized ->
  exists after,
    m_dry after = synchronized /\ level after = level jm /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (forall loc, core (m_phi after @ loc) = core (m_phi jm @ loc)) /\
    (forall loc, perm_of_res (m_phi after @ loc) = perm_of_res (m_phi jm @ loc)) /\
    (forall loc, outside_mapping region loc -> m_phi after @ loc = m_phi jm @ loc).
Proof.
  destruct region as [[b bytes] |]; cbn [import_shared shared_block shared_bytes].
  - intro Imported. exists (storebytes_juicy_mem jm synchronized b 0 bytes Imported).
    split; [reflexivity |]. split; [apply level_storebytes_juicy_mem |].
    split; [cbn [storebytes_juicy_mem m_phi]; unfold inflate_store; apply ghost_of_make_rmap |].
    split.
    + intro loc. cbn [storebytes_juicy_mem m_phi]. unfold inflate_store. rewrite resource_at_make_rmap.
      pose proof (resource_at_approx (m_phi jm) loc) as Approx.
      destruct (m_phi jm @ loc) as [|sh rd k pp|]; try reflexivity.
      destruct k; try now rewrite Approx.
      now rewrite !core_YES.
    + split.
      * intro loc. cbn [storebytes_juicy_mem m_phi]. unfold inflate_store. rewrite resource_at_make_rmap.
        destruct (m_phi jm @ loc) as [|sh rd k pp|]; try reflexivity.
        destruct k; reflexivity.
      * intros loc Outside. cbn [storebytes_juicy_mem m_phi]. unfold inflate_store. rewrite resource_at_make_rmap.
        pose proof (resource_at_approx (m_phi jm) loc) as Approx.
        destruct (m_phi jm @ loc) as [|sh rd k pp|] eqn:Cell; try reflexivity.
        destruct k as [v| |]; try exact Approx.
        destruct (juicy_mem_contents jm _ _ _ _ _ Cell) as [_ ->].
        rewrite (storebytes_phi_elsewhere_eq _ _ _ _ _ Imported _ _ _ loc Outside Cell). reflexivity.
  - intros [= <-]. exists jm. repeat split; reflexivity.
Qed.

(* Fork creates two private address spaces. The same snapshot describes
   their initial dry blocks. The resource equality below concerns only
   bytes outside MAP_SHARED in each space. *)
Theorem scheduled_fork_private_resources transition ge w pid child after pr original jm :
  schedule transition ge w pid (Forked child) after ->
  PTree.get pid (processes w) = Some pr -> life pr = Running original ->
  m_dry jm = state_mem original ->
  exists k snapshot,
    PTree.get pid (processes after) =
      Some (process (parent_pid pr) (errno_cell pr) (Running (Clight.Returnstate (pid_result child) k (m_dry snapshot)))) /\
    PTree.get child (processes after) =
      Some (process (Some pid) (errno_cell pr) (Running (Clight.Returnstate (Vint Int.zero) k (m_dry snapshot)))) /\
    mapping after = mapping w /\ adjustment after child = zero_adj /\
    (forall loc, outside_mapping (mapping w) loc -> m_phi snapshot @ loc = m_phi jm @ loc).
Proof.
  intros Scheduled Present RunningAt Dry.
  destruct (scheduled_fork_copies_snapshot _ _ _ _ _ _ _ _ Scheduled Present RunningAt) as
    (k & m & Imported & Parent & Child & Map & Adjustment).
  rewrite <- Dry in Imported.
  destruct (import_shared_reconstructs_juicy _ _ _ Imported) as (snapshot & Mem & _ & _ & _ & _ & Outside).
  exists k, snapshot. rewrite Mem. exact (conj Parent (conj Child (conj Map (conj Adjustment Outside)))).
Qed.

(* The current caller frame must have no linear memory resource at any
   refreshed address. Its private resources and ghost state are kept. *)
Definition frame_outside_mapping region frame :=
  forall loc, ~ outside_mapping region loc -> identity (frame @ loc).

Local Definition outside_mapping_dec region loc :
  {outside_mapping region loc} + {~ outside_mapping region loc}.
Proof.
  destruct region as [view|]; cbn [outside_mapping]; [|now left].
  destruct (adr_range_dec (shared_block view, 0) (Zlength (shared_bytes view)) loc);
    [right | left]; auto.
Defined.

Theorem import_shared_preserves_frame region jm synchronized owned frame :
  import_shared region (m_dry jm) = Some synchronized ->
  sepalg.join owned frame (m_phi jm) -> frame_outside_mapping region frame ->
  exists after refreshed,
    m_dry after = synchronized /\ level after = level jm /\
    sepalg.join refreshed frame (m_phi after) /\
    ghost_of refreshed = ghost_of owned /\
    (forall loc, outside_mapping region loc -> refreshed @ loc = owned @ loc) /\
    (forall loc, ~ outside_mapping region loc -> refreshed @ loc = m_phi after @ loc).
Proof.
  intros Imported Joined Frame.
  destruct (import_shared_reconstructs_juicy _ _ _ Imported)
    as (after & Dry & Level & Ghost & Core & _ & Outside).
  destruct (join_level _ _ _ Joined) as [OwnedLevel FrameLevel].
  change (level (m_phi after) = level (m_phi jm)) in Level.
  pose (patch loc := if outside_mapping_dec region loc then owned @ loc else m_phi after @ loc).
  assert (resource_fmap (approx (level owned)) (approx (level owned)) oo patch = patch) as Approx.
  { extensionality loc. unfold compose, patch. destruct (outside_mapping_dec region loc).
    - apply resource_at_approx.
    - rewrite OwnedLevel, <- Level. apply resource_at_approx. }
  destruct (make_rmap patch (ghost_of owned) (level owned) Approx (ghost_of_approx owned))
    as [refreshed [RefLevel [RefAt RefGhost]]].
  exists after, refreshed. split; [exact Dry |]. split; [exact Level |].
  split.
  - apply resource_at_join2; [congruence | congruence | |].
    + intro loc. rewrite RefAt. unfold patch. destruct (outside_mapping_dec region loc) as [Out|In].
      * rewrite (Outside loc Out). eapply resource_at_join; exact Joined.
      * pose proof (resource_at_join _ _ _ loc Joined) as At.
        rewrite (identity_core (Frame loc In)), (join_core (join_comm At)), <- Core.
        apply join_comm, core_unit.
    + rewrite RefGhost, Ghost. eapply ghost_of_join; exact Joined.
  - split; [exact RefGhost |]. split; intros loc Place; rewrite RefAt; unfold patch;
    destruct (outside_mapping_dec region loc); tauto.
Qed.

(* The identical CompCert block IDs in the two fork results belong to
   separate address spaces. A one-memory thread projection must give
   distinct locations to divergent private writes. *)
Theorem fork_writes_need_distinct_locations
    parent_inj child_inj snapshot parent_mem child_mem thread_mem
    block ofs x y parent_block parent_delta child_block child_delta :
  x <> y ->
  Mem.store Mint32 snapshot block ofs (Vint x) = Some parent_mem ->
  Mem.store Mint32 snapshot block ofs (Vint y) = Some child_mem ->
  Mem.inject parent_inj parent_mem thread_mem -> Mem.inject child_inj child_mem thread_mem ->
  parent_inj block = Some (parent_block, parent_delta) ->
  child_inj block = Some (child_block, child_delta) ->
  (parent_block, (ofs + parent_delta)%Z) <> (child_block, (ofs + child_delta)%Z).
Proof.
  intros Distinct Parent Child ParentInj ChildInj ParentAddr ChildAddr Same.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Parent) as ParentRead.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Child) as ChildRead.
  cbn in ParentRead, ChildRead.
  destruct (Mem.load_inject _ _ _ _ _ _ _ _ _ ParentInj ParentRead ParentAddr)
    as (px & Px & InjectX).
  destruct (Mem.load_inject _ _ _ _ _ _ _ _ _ ChildInj ChildRead ChildAddr)
    as (cy & Cy & InjectY).
  inversion InjectX; inversion InjectY; subst. inversion Same. apply Distinct. congruence.
Qed.
