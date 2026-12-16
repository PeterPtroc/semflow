From Coq Require Import List ZArith Lia Classical_Prop.
From compcert Require Import AST Coqlib Maps Integers Values Memdata Memory Clight.
From VST.sepcomp Require Import mem_lemmas.
From SemFlow Require Import ProcessCore ProcessPublication.

Import ListNotations.
Local Open Scope Z_scope.

(* Mem.mkmem_ext uses CompCert's proof irrelevance axiom. The standard
   library derives the same equality of proof fields from classical logic. *)
Lemma memory_fields_extensional m n :
  Mem.mem_contents m = Mem.mem_contents n ->
  Mem.mem_access m = Mem.mem_access n ->
  Mem.nextblock m = Mem.nextblock n -> m = n.
Proof.
  destruct m, n. simpl. intros. subst. f_equal; apply Classical_Prop.proof_irrelevance.
Qed.

(* The library's Mem.store_storebytes also goes through Mem.mkmem_ext. *)
Local Lemma store_as_storebytes m b ofs chunk v after :
  Mem.store chunk m b ofs v = Some after ->
  Mem.storebytes m b ofs (encode_val chunk v) = Some after.
Proof.
  intro Store.
  destruct (Mem.store_valid_access_3 _ _ _ _ _ _ Store) as (Write & _).
  assert (Mem.range_perm m b ofs (ofs + Z.of_nat (length (encode_val chunk v))) Cur Writable)
    as Range by (now rewrite encode_val_length, <- size_chunk_conv).
  destruct (Mem.range_perm_storebytes _ _ _ _ Range) as (patched & Patch).
  replace after with patched; [exact Patch |].
  apply memory_fields_extensional.
  - rewrite (Mem.store_mem_contents _ _ _ _ _ _ Store), (Mem.storebytes_mem_contents _ _ _ _ _ Patch).
    reflexivity.
  - rewrite (Mem.store_access _ _ _ _ _ _ Store), (Mem.storebytes_access _ _ _ _ _ Patch).
    reflexivity.
  - rewrite (Mem.nextblock_store _ _ _ _ _ _ Store), (Mem.nextblock_storebytes _ _ _ _ _ Patch).
    reflexivity.
Qed.

Local Lemma distinct_byte_stores_commute (c : ZMap.t memval) i j x y :
  i <> j -> ZMap.set i x (ZMap.set j y c) = ZMap.set j y (ZMap.set i x c).
Proof.
  intro Different. unfold ZMap.set, PMap.set. cbn. f_equal.
  apply PTree.extensionality. intro slot. rewrite !PTree.gsspec.
  destruct (peq slot (ZIndexed.index i)) as [AtI|NotI];
    destruct (peq slot (ZIndexed.index j)) as [AtJ|NotJ]; try reflexivity.
  exfalso. apply Different, ZIndexed.index_inj. congruence.
Qed.

Local Lemma set_before_bytes c (bytes : list memval) start i x :
  i < start ->
  Mem.setN bytes start (ZMap.set i x c) = ZMap.set i x (Mem.setN bytes start c).
Proof.
  revert c start. induction bytes as [|y ys IH]; intros c start Before; [reflexivity |].
  cbn [Mem.setN]. rewrite distinct_byte_stores_commute by lia. now rewrite IH by lia.
Qed.

Local Lemma replace_prefix_bytes c old new start :
  (length old <= length new)%nat -> Mem.setN new start (Mem.setN old start c) = Mem.setN new start c.
Proof.
  revert c new start. induction old as [|x xs IH]; intros c [|y ys] start Size;
    cbn [length] in Size; try lia; try reflexivity.
  cbn [Mem.setN]. rewrite <- set_before_bytes by lia.
  rewrite ZMap.set2. apply IH. lia.
Qed.

Local Lemma replace_covered_bytes c patch new start base :
  base <= start -> start + Z.of_nat (length patch) <= base + Z.of_nat (length new) ->
  Mem.setN new base (Mem.setN patch start c) = Mem.setN new base c.
Proof.
  revert c base. induction new as [|x xs IH]; intros c base From Within.
  - assert (length patch = 0)%nat by (cbn in Within; lia).
    now destruct patch.
  - destruct (Z.eq_dec base start) as [->|Distinct].
    + apply replace_prefix_bytes. lia.
    + cbn [Mem.setN]. rewrite <- set_before_bytes by lia. apply IH; cbn in Within; lia.
Qed.

Local Lemma storebytes_covers_patch raw patched b start patch base new direct refreshed :
  base <= start -> start + Z.of_nat (length patch) <= base + Z.of_nat (length new) ->
  Mem.storebytes raw b start patch = Some patched ->
  Mem.storebytes raw b base new = Some direct ->
  Mem.storebytes patched b base new = Some refreshed -> direct = refreshed.
Proof.
  intros From Within Patch Direct Refreshed. apply memory_fields_extensional.
  - pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Direct) as D.
    pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Refreshed) as R.
    rewrite D, R, (Mem.storebytes_mem_contents _ _ _ _ _ Patch), PMap.gss, PMap.set2.
    now rewrite replace_covered_bytes by assumption.
  - pose proof (Mem.storebytes_access _ _ _ _ _ Direct) as D.
    pose proof (Mem.storebytes_access _ _ _ _ _ Refreshed) as R.
    rewrite D, R. symmetry. eapply Mem.storebytes_access; exact Patch.
  - pose proof (Mem.nextblock_storebytes _ _ _ _ _ Direct) as D.
    pose proof (Mem.nextblock_storebytes _ _ _ _ _ Refreshed) as R.
    rewrite D, R. symmetry. eapply Mem.nextblock_storebytes; exact Patch.
Qed.

Local Lemma refresh_after_patch m patched b start patch new refreshed :
  0 <= start -> start + Z.of_nat (length patch) <= Z.of_nat (length new) ->
  Mem.storebytes m b start patch = Some patched -> Mem.storebytes m b 0 new = Some refreshed ->
  Mem.storebytes patched b 0 new = Some refreshed.
Proof.
  intros From Within Patch Direct.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Direct) as CanWrite.
  assert (Mem.range_perm patched b 0 (0 + Z.of_nat (length new)) Cur Writable) as Ready.
  { intros ofs InRange. eapply Mem.perm_storebytes_1; [exact Patch | now apply CanWrite]. }
  destruct (Mem.range_perm_storebytes _ _ _ new Ready) as (refresh & Refresh).
  pose proof (storebytes_covers_patch m patched b start patch 0 new refreshed refresh
    From Within Patch Direct Refresh) as ->.
  exact Refresh.
Qed.

(* Refreshing at consecutive scheduling points replaces the same backing
   bytes while preserving every private block and all access permissions. *)
Theorem import_new_backing b old new raw synchronized :
  length old = length new ->
  import_shared (Some (shared_view b old)) raw = Some synchronized ->
  exists refreshed,
    import_shared (Some (shared_view b new)) raw = Some refreshed /\
    import_shared (Some (shared_view b new)) synchronized = Some refreshed.
Proof.
  cbn [import_shared shared_block shared_bytes]. intros Size Imported.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Imported) as CanWrite.
  rewrite Size in CanWrite.
  destruct (Mem.range_perm_storebytes _ _ _ new CanWrite) as (direct & Direct).
  exists direct. split; [exact Direct |].
  eapply refresh_after_patch; [apply Z.le_refl | | exact Imported | exact Direct].
  lia.
Qed.

(* Process-local block numbers may have different images. Each process's
   mapped block has the common image at displacement zero. *)
Definition projected_view f view target thread_mem raw : Prop :=
  f (shared_block view) = Some (target, 0) /\
  exists synchronized,
    import_shared (Some view) raw = Some synchronized /\ Mem.inject f synchronized thread_mem.

Theorem remap_projected_view f b old new target thread_mem raw image :
  length old = length new ->
  projected_view f (shared_view b old) target thread_mem raw ->
  list_forall2 (memval_inject f) new image ->
  exists thread_after,
    Mem.storebytes thread_mem target 0 image = Some thread_after /\
    projected_view f (shared_view b new) target thread_after raw.
Proof.
  intros Size (Block & synchronized & Imported & Injected) Bytes.
  destruct (import_new_backing _ _ _ _ _ Size Imported) as (refreshed & Direct & Refresh).
  destruct (Mem.storebytes_mapped_inject _ _ _ _ _ _ _ _ _ _ Injected Refresh Block Bytes)
    as (thread_after & Update & After).
  exists thread_after. split; [exact Update |]. split; [exact Block | now exists refreshed].
Qed.

Lemma matching_readback_cells m1 m2 b len bytes ofs :
  Mem.loadbytes m1 b 0 len = Some bytes -> Mem.loadbytes m2 b 0 len = Some bytes ->
  0 <= ofs < len ->
  ZMap.get ofs (PMap.get b (Mem.mem_contents m1)) = ZMap.get ofs (PMap.get b (Mem.mem_contents m2)).
Proof.
  intros Read1 Read2 InRange.
  pose proof (same_mapped_subrange m1 m2 b len bytes ofs 1 Read1 Read2 ltac:(lia) ltac:(lia) ltac:(lia)) as ByteAt.
  pose proof (Mem.loadbytes_range_perm _ _ _ _ _ Read1) as R1.
  assert (Mem.range_perm m1 b ofs (ofs + 1) Cur Readable) as Readable by
    (intros at_byte Bounds; apply R1; lia).
  destruct (Mem.range_perm_loadbytes m1 b ofs 1 Readable) as (cell & Cell).
  rewrite Cell in ByteAt. symmetry in ByteAt.
  destruct (loadbytes_D _ _ _ _ _ Cell) as (_ & Source).
  destruct (loadbytes_D _ _ _ _ _ ByteAt) as (_ & Target).
  change (cell = [ZMap.get ofs (PMap.get b (Mem.mem_contents m1))]) in Source.
  change (cell = [ZMap.get ofs (PMap.get b (Mem.mem_contents m2))]) in Target.
  congruence.
Qed.

(* Refreshing a whole region with the bytes of a scalar edit gives an
   equivalent memory at the permission and byte level. *)
Local Lemma backing_copy_extends_to_scalar m copy scalar b ofs value bytes :
  Mem.storebytes m b 0 bytes = Some copy ->
  Mem.store Mint32 m b ofs (Vint value) = Some scalar ->
  Mem.loadbytes scalar b 0 (Z.of_nat (length bytes)) = Some bytes ->
  0 <= ofs -> ofs + 4 <= Z.of_nat (length bytes) ->
  Mem.extends copy scalar.
Proof.
  intros Copy Store After From Within.
  pose proof (Mem.storebytes_access _ _ _ _ _ Copy) as CopyPerm.
  pose proof (Mem.store_access _ _ _ _ _ _ Store) as StorePerm.
  assert (Mem.mem_access copy = Mem.mem_access scalar) as Perm by congruence.
  constructor.
  - rewrite (Mem.nextblock_storebytes _ _ _ _ _ Copy), (Mem.nextblock_store _ _ _ _ _ _ Store).
    reflexivity.
  - constructor.
    + intros b0 b1 delta pos k perm Eq At. unfold inject_id in Eq. injection Eq as <- <-.
      rewrite Z.add_0_r. unfold Mem.perm in *. now rewrite <- Perm.
    + intros b0 b1 delta chunk pos perm Eq _. unfold inject_id in Eq. injection Eq as <- <-.
      apply Z.divide_0_r.
    + intros b0 pos b1 delta Eq _. unfold inject_id in Eq. injection Eq as <- <-. rewrite Z.add_0_r.
      assert (Cell : ZMap.get pos (PMap.get b0 (Mem.mem_contents copy)) =
        ZMap.get pos (PMap.get b0 (Mem.mem_contents scalar))).
      { destruct (Pos.eq_dec b0 b) as [->|Other].
        - destruct (Z_le_gt_dec 0 pos), (Z_lt_ge_dec pos (Z.of_nat (length bytes))).
          + eapply matching_readback_cells; [eapply Mem.loadbytes_storebytes_same; exact Copy | exact After | lia].
          + rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Copy), (Mem.store_mem_contents _ _ _ _ _ _ Store), !PMap.gss.
            rewrite !Mem.setN_outside; [reflexivity | | ]; rewrite ?encode_val_length; cbn; lia.
          + rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Copy), (Mem.store_mem_contents _ _ _ _ _ _ Store), !PMap.gss.
            rewrite !Mem.setN_outside; [reflexivity | | ]; lia.
          + lia.
        - rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Copy), (Mem.store_mem_contents _ _ _ _ _ _ Store), !PMap.gso by exact Other.
          reflexivity. }
      rewrite Cell. apply memval_lessdef_refl.
  - intros b0 pos k permission At. left. unfold Mem.perm in *. now rewrite Perm.
Qed.

(* Equal backing bytes give equal readbacks after the same scalar store.
   Reuse CompCert's disjoint-load and store-readback lemmas on the prefix,
   the store's footprint, and the suffix. This also accounts for pointer
   fragments outside the footprint, with no premise about their targets. *)
Local Lemma scalar_readback_agrees m1 m2 after1 after2 b len old new ofs value :
  Mem.loadbytes m1 b 0 len = Some old -> Mem.loadbytes m2 b 0 len = Some old ->
  Mem.store Mint32 m1 b ofs (Vint value) = Some after1 ->
  Mem.store Mint32 m2 b ofs (Vint value) = Some after2 ->
  Mem.loadbytes after1 b 0 len = Some new -> 0 <= ofs -> ofs + 4 <= len ->
  Mem.loadbytes after2 b 0 len = Some new.
Proof.
  intros Old1 Old2 Store1 Store2 New From Within.
  assert (forall pos count, 0 <= pos -> 0 <= count -> pos + count <= len ->
    (pos + count <= ofs \/ ofs + 4 <= pos) ->
    Mem.loadbytes after2 b pos count = Mem.loadbytes after1 b pos count) as Outside.
  { intros pos count Start Count Bound Apart.
    assert (b <> b \/ count <= 0 \/ pos + count <= ofs \/ ofs + size_chunk Mint32 <= pos)
      as Disjoint by (right; right; exact Apart).
    rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Store2 _ _ _ Disjoint),
      (Mem.loadbytes_store_other _ _ _ _ _ _ Store1 _ _ _ Disjoint).
    symmetry. exact (same_mapped_subrange _ _ _ _ _ _ _ Old1 Old2 Start Count Bound). }
  set (tail_size := len - (ofs + 4)).
  assert (len = ofs + (4 + tail_size)) as Shape by (unfold tail_size; lia).
  rewrite Shape in New |- *.
  destruct (Mem.loadbytes_split _ _ _ ofs (4 + tail_size) _ New ltac:(lia) ltac:(unfold tail_size; lia))
    as (prefix & tail & Prefix & Tail & ->).
  rewrite Z.add_0_l in Tail.
  destruct (Mem.loadbytes_split _ _ _ 4 tail_size _ Tail ltac:(lia) ltac:(unfold tail_size; lia))
    as (middle & suffix & Middle & Suffix & ->).
  assert (Mem.loadbytes after2 b ofs 4 = Some middle) as Middle2.
  { change 4 with (size_chunk Mint32) in Middle |- *.
    rewrite (Mem.loadbytes_store_same _ _ _ _ _ _ Store2).
    rewrite (Mem.loadbytes_store_same _ _ _ _ _ _ Store1) in Middle. exact Middle. }
  apply Mem.loadbytes_concat; [| |lia | unfold tail_size; lia].
  - rewrite Outside; [exact Prefix | lia..].
  - rewrite Z.add_0_l.
    apply Mem.loadbytes_concat; [exact Middle2 | | lia | unfold tail_size; lia].
    rewrite Outside; [exact Suffix | unfold tail_size; lia..].
Qed.

Local Lemma reimport_scalar_readback b old new raw before after ofs value :
  import_shared (Some (shared_view b old)) raw = Some before ->
  Mem.store Mint32 before b ofs (Vint value) = Some after ->
  Mem.loadbytes after b 0 (Z.of_nat (length old)) = Some new ->
  0 <= ofs -> ofs + 4 <= Z.of_nat (length old) ->
  exists refreshed,
    import_shared (Some (shared_view b new)) raw = Some refreshed /\
    import_shared (Some (shared_view b new)) after = Some refreshed /\
    Mem.extends refreshed after.
Proof.
  intros Import Store Read From Within.
  pose proof (Mem.loadbytes_length _ _ _ _ _ Read) as Length. rewrite Nat2Z.id in Length.
  destruct (import_new_backing _ _ _ _ _ (eq_sym Length) Import) as (refreshed & Imported & Reloaded).
  pose proof (store_as_storebytes _ _ _ _ _ _ Store) as Patch.
  assert (ofs + 4 <= Z.of_nat (length new)) as NewWithin by now rewrite Length.
  exists refreshed. split; [exact Imported | split].
  - cbn [import_shared shared_block shared_bytes] in Reloaded |- *.
    eapply refresh_after_patch; [exact From | | exact Patch | exact Reloaded].
    rewrite encode_val_length. exact NewWithin.
  - apply (backing_copy_extends_to_scalar before refreshed after b ofs value new Reloaded Store);
      [now rewrite Length | exact From | exact NewWithin].
Qed.

Definition running_views_project f w view target thread_mem :=
  forall who p s, PTree.get who (processes w) = Some p -> life p = Running s ->
    projected_view (f who) view target thread_mem (state_mem s).

(* Project an actual mapped release-store to one Mint32 store in the
   common memory. Replaying its local edit on each synchronized snapshot
   yields an injection to that very store, by determinism of Mem.store. *)
Theorem release_projects_to_common_backing w pid b ofs value event w' before
    (f : positive -> meminj) target thread_mem :
  clight_production_fragment w pid event w' -> at_release_store w pid b ofs value ->
  mapping w = Some before -> shared_block before = b ->
  Ptrofs.unsigned ofs + 4 <= Z.of_nat (length (shared_bytes before)) ->
  running_views_project f w before target thread_mem ->
  exists after thread_after,
    mapping w' = Some after /\
    Mem.store Mint32 thread_mem target (Ptrofs.unsigned ofs) (Vint value) = Some thread_after /\
    running_views_project f w' after target thread_after.
Proof.
  intros Step At Map Block InBounds Project.
  destruct (production_release_transition _ _ _ _ _ _ _ _ _ Step At Map)
    as (_ & self & original & k & local_before & local_after & after & Present & Live & Imported & Store & Block' & Bytes & Effect).
  destruct before as [base old], after as [base' new]. cbn in Block, Block', InBounds. subst base base'.
  destruct (Project _ _ _ Present Live) as (Base & sync & ImportSync & Inj).
  assert (sync = local_before) as -> by congruence.
  destruct (Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ _ Inj Store Base (Val.inject_int _ _))
    as (thread_after & ThreadStore & AfterInj).
  rewrite Z.add_0_r in ThreadStore.
  assert (0 <= Ptrofs.unsigned ofs) as Unsigned by apply Ptrofs.unsigned_range_2.
  subst w'. exists (shared_view b new), thread_after. split; [reflexivity |]. split; [exact ThreadStore |].
  intros who p s Found RunningAt. destruct (Pos.eq_dec who pid) as [->|Other].
  - cbn [update_life replace_processes replace_mapping processes] in Found.
    rewrite PTree.gss in Found. injection Found as <-. cbn [life] in RunningAt. injection RunningAt as <-.
    split; [exact Base |].
    destruct (reimport_scalar_readback _ _ _ _ _ _ _ _ Imported Store Bytes Unsigned InBounds)
      as (refreshed & _ & ImportNew & Extends).
    exists refreshed. split; [exact ImportNew |]. eapply Mem.extends_inject_compose; eassumption.
  - cbn [update_life replace_processes replace_mapping processes] in Found.
    rewrite PTree.gso in Found by exact Other.
    destruct (Project _ _ _ Found RunningAt) as (PeerBase & peer_before & PeerImport & PeerInj).
    split; [exact PeerBase |].
    assert (Mem.valid_access peer_before Mint32 b (Ptrofs.unsigned ofs) Writable) as PeerWrite.
    { destruct (Mem.store_valid_access_3 _ _ _ _ _ _ Store) as (_ & Align).
      split; [|exact Align].
      cbn [import_shared shared_block shared_bytes] in PeerImport.
      pose proof (Mem.storebytes_range_perm _ _ _ _ _ PeerImport) as WriteBeforeImport.
      intros pos Range. eapply Mem.perm_storebytes_1; [exact PeerImport |].
      apply WriteBeforeImport. change (Ptrofs.unsigned ofs <= pos < Ptrofs.unsigned ofs + 4) in Range. lia. }
    destruct (Mem.valid_access_store _ _ _ _ (Vint value) PeerWrite) as (peer_after & PeerStore).
    assert (Mem.loadbytes peer_after b 0 (Z.of_nat (length old)) = Some new) as PeerBytes.
    { eapply scalar_readback_agrees; [| | exact Store | exact PeerStore | exact Bytes | exact Unsigned | exact InBounds].
      - exact (imported_view_is_current _ _ _ Imported).
      - exact (imported_view_is_current _ _ _ PeerImport). }
    destruct (reimport_scalar_readback _ _ _ _ _ _ _ _ PeerImport PeerStore PeerBytes Unsigned InBounds)
      as (refreshed & ImportNew & _ & Extends).
    destruct (Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ _ PeerInj PeerStore PeerBase (Val.inject_int _ _))
      as (common & CommonStore & CommonInj).
    rewrite Z.add_0_r in CommonStore. assert (common = thread_after) as -> by congruence.
    exists refreshed. split; [exact ImportNew |]. eapply Mem.extends_inject_compose; eassumption.
Qed.
