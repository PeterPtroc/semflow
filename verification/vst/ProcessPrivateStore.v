From Coq Require Import PArith ZArith.
From compcert Require Import AST Coqlib Maps Integers Values Memory Clight.
From SemFlow Require Import ProcessCore SharedProjection ProcessProjectionLifecycle.

Local Open Scope Z_scope.

Local Lemma independent_block_updates {A} (table : PMap.t A) a b x y :
  a <> b -> PMap.set a x (PMap.set b y table) = PMap.set b y (PMap.set a x table).
Proof.
  intro Apart. unfold PMap.set. cbn [fst snd]. f_equal. apply PTree.extensionality. intro at_block.
  rewrite !PTree.gsspec. destruct (peq at_block a), (peq at_block b); congruence.
Qed.

(* A private store commutes with a refresh of the shared block. The input
   memory is already synchronized, so the resulting refresh is redundant. *)
Theorem private_store_keeps_import view raw synced updated chunk b ofs v :
  import_shared (Some view) raw = Some synced -> b <> shared_block view ->
  Mem.store chunk synced b ofs v = Some updated ->
  import_shared (Some view) updated = Some updated.
Proof.
  intros Imported Apart Store.
  pose proof (synced_import_idempotent _ _ _ Imported) as Same.
  destruct view as [shared bytes]. cbn [import_shared shared_block shared_bytes] in Same, Apart |- *.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Same) as Before.
  assert (Mem.range_perm updated shared 0 (0 + Z.of_nat (length bytes)) Cur Writable) as After.
  { intros i Inside. eapply Mem.perm_store_1; [exact Store | exact (Before i Inside)]. }
  destruct (Mem.range_perm_storebytes _ _ _ bytes After) as (refreshed & Refresh).
  assert (refreshed = updated) as ->; [|exact Refresh].
  apply memory_fields_extensional.
  - pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Refresh) as NewContents.
    pose proof (Mem.store_mem_contents _ _ _ _ _ _ Store) as Stored.
    pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Same) as Reloaded.
    rewrite NewContents, Stored, PMap.gso by congruence.
    rewrite independent_block_updates by congruence. now rewrite <- Reloaded.
  - exact (Mem.storebytes_access _ _ _ _ _ Refresh).
  - exact (Mem.nextblock_storebytes _ _ _ _ _ Refresh).
Qed.

Definition peer_images_avoid (f : positive -> meminj) w pid target :=
  forall peer p s b delta, peer <> pid ->
    PTree.get peer (processes w) = Some p -> life p = Running s -> f peer b <> Some (target, delta).

(* CompCert lifts the selected process's store. Its outside-injection rule
   preserves the peers' views because their images avoid the target block. *)
Theorem private_store_projects w w' pid p before synced edited view f shared common chunk b ofs v dst delta v' :
  PTree.get pid (processes w) = Some p -> life p = Running before ->
  import_shared (Some view) (state_mem before) = Some synced ->
  Mem.store chunk synced b ofs v = Some edited -> b <> shared_block view ->
  f pid b = Some (dst, delta) -> Val.inject (f pid) v v' ->
  running_views_project f w view shared common -> peer_images_avoid f w pid dst ->
  (forall pr s, PTree.get pid (processes w') = Some pr -> life pr = Running s -> state_mem s = edited) ->
  (forall peer pr, peer <> pid -> PTree.get peer (processes w') = Some pr -> PTree.get peer (processes w) = Some pr) ->
  exists common_after,
    Mem.store chunk common dst (ofs + delta) v' = Some common_after /\
    running_views_project f w' view shared common_after.
Proof.
  intros Present Live Imported Store Apart At InjectValue Project Avoid Writer Peers.
  destruct (Project _ _ _ Present Live) as (Base & m & Import & Inj).
  assert (m = synced) as -> by congruence.
  destruct (Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ _ Inj Store At InjectValue)
    as (common_after & CommonStore & Edited).
  exists common_after. split; [exact CommonStore |].
  intros peer pr s Found Active. destruct (Pos.eq_dec peer pid) as [-> | Other].
  - rewrite (Writer _ _ Found Active). split; [exact Base |].
    exists edited. split; [eapply private_store_keeps_import; eassumption | exact Edited].
  - pose proof (Peers _ _ Other Found) as Previous.
    destruct (Project _ _ _ Previous Active) as (Base' & peer_mem & PeerImport & PeerInj).
    split; [exact Base' |]. exists peer_mem. split; [exact PeerImport |].
    eapply Mem.store_outside_inject; [exact PeerInj | | exact CommonStore].
    intros src disp pos Mapped _ _. exact (Avoid _ _ _ _ _ Other Previous Active Mapped).
Qed.

Theorem failed_semop_projects_errno w pid batch result w' p s view f shared common b ofs dst delta :
  clight_production_fragment w pid (SemopEnded batch result) w' -> result <> SysV.Committed ->
  PTree.get pid (processes w) = Some p -> life p = Running s -> errno_cell p = Vptr b ofs ->
  mapping w = Some view -> b <> shared_block view -> f pid b = Some (dst, delta) ->
  running_views_project f w view shared common -> peer_images_avoid f w pid dst ->
  exists errno common_after,
    mapping w' = Some view /\
    Mem.store Mint32 common dst (Ptrofs.unsigned ofs + delta) (int_arg errno) = Some common_after /\
    running_views_project f w' view shared common_after.
Proof.
  intros (prog & Linked & Step) Failed Present Live Errno Map Apart At Project Avoid.
  inversion Step as [x reduced who pr original synced event next region Found RunningAt Import Reduce Export]; subst.
  assert (pr = p) as -> by congruence.
  assert (original = s) as -> by congruence.
  inversion Reduce; subst.
  assert (state_mem (with_mem s synced) = synced) as Synced by now destruct s.
  match goal with Eq : _ = with_mem s synced |- _ =>
    apply (f_equal state_mem) in Eq; rewrite Synced in Eq; cbn [state_mem syscall] in Eq; subst m
  end.
  assert (Mem.store Mint32 synced b (Ptrofs.unsigned ofs) (int_arg err) = Some m') as Store.
  { match goal with E : errno_after_semop _ _ _ _ _ |- _ =>
      destruct result; [contradiction | |]; cbn [errno_after_semop] in E;
      decompose [and] E; unfold set_errno in *; now rewrite Errno in *
    end. }
  rewrite Map in Import.
  pose proof (private_store_keeps_import _ _ _ _ _ _ _ _ Import Apart Store) as Reimport.
  pose proof (shared_snapshot_round_trip _ _ _ Reimport) as RoundTrip.
  cbn [reconcile state_mem after_semop mapping] in Export.
  rewrite Map, RoundTrip in Export. injection Export as <-.
  exists err. eapply private_store_projects in Project as (common_after & ProjectedStore & Updated).
  - exists common_after. split; [reflexivity |]. split; eassumption.
  - exact Present.
  - exact Live.
  - exact Import.
  - exact Store.
  - exact Apart.
  - exact At.
  - apply Val.inject_int.
  - exact Avoid.
  - intros self st Lookup Running. cbn [update_life replace_processes after_semop processes] in Lookup.
    rewrite PTree.gss in Lookup. injection Lookup as <-. cbn [life] in Running. now injection Running as <-.
  - intros peer other Different Lookup. cbn [update_life replace_processes after_semop processes] in Lookup.
    now rewrite PTree.gso in Lookup by exact Different.
Qed.
