From Coq Require Import List.
From compcert Require Import Clight Coqlib Maps Memory Memdata.
From SemFlow Require Import ProcessCore SharedProjection.

Local Open Scope Z_scope.
Local Transparent Mem.alloc.

Local Lemma allocation_keeps_shared_import view m after b lo hi :
  Mem.alloc m lo hi = (after, b) -> Mem.valid_block m (shared_block view) ->
  import_shared (Some view) m = Some m -> import_shared (Some view) after = Some after.
Proof.
  destruct view as [shared bytes]. cbn [import_shared shared_block shared_bytes].
  intros Alloc Valid Imported.
  assert (shared <> b) as Apart.
  { intro Equal. subst shared. exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc Valid). }
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Imported) as Before.
  assert (Mem.range_perm after shared 0 (0 + Z.of_nat (length bytes)) Cur Writable) as After.
  { intros ofs Inside. eapply Mem.perm_alloc_1; [exact Alloc | exact (Before ofs Inside)]. }
  destruct (Mem.range_perm_storebytes _ _ _ bytes After) as (refreshed & Refresh).
  assert (refreshed = after) as ->; [|exact Refresh].
  apply memory_fields_extensional.
  - assert (Mem.mem_contents after = PMap.set b (ZMap.init Undef) (Mem.mem_contents m)) as Contents.
    { unfold Mem.alloc in Alloc. now inversion Alloc. }
    rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Refresh), Contents, PMap.gso by exact Apart.
    transitivity (PMap.set b (ZMap.init Undef)
      (PMap.set shared (Mem.setN bytes 0 (PMap.get shared (Mem.mem_contents m))) (Mem.mem_contents m))).
    + unfold PMap.set. cbn [fst snd]. f_equal. apply PTree.extensionality. intro at_block.
      rewrite !PTree.gsspec. destruct (peq at_block shared), (peq at_block b); reflexivity || congruence.
    + f_equal. symmetry. exact (Mem.storebytes_mem_contents _ _ _ _ _ Imported).
  - exact (Mem.storebytes_access _ _ _ _ _ Refresh).
  - exact (Mem.nextblock_storebytes _ _ _ _ _ Refresh).
Qed.

(* Stack slots are fresh blocks. Allocating a function frame preserves the
   exact shared snapshot that was imported before entering the function. *)
Theorem stack_allocation_preserves_view ge e m vars e' after view :
  alloc_variables ge e m vars e' after -> Mem.valid_block m (shared_block view) ->
  import_shared (Some view) m = Some m -> import_shared (Some view) after = Some after.
Proof.
  induction 1 as [|e m id ty vars middle b e' after Alloc _ IH]; [tauto |].
  intros Valid Imported. apply IH.
  - eapply Mem.valid_block_alloc; eassumption.
  - eapply allocation_keeps_shared_import; eassumption.
Qed.

Local Lemma private_free_keeps_import view m after b lo hi :
  b <> shared_block view -> Mem.free m b lo hi = Some after ->
  import_shared (Some view) m = Some m -> import_shared (Some view) after = Some after.
Proof.
  destruct view as [shared bytes]. cbn [import_shared shared_block shared_bytes].
  intros Apart Free Imported.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Imported) as Before.
  assert (Mem.range_perm after shared 0 (0 + Z.of_nat (length bytes)) Cur Writable) as After.
  { intros ofs Inside. eapply Mem.perm_free_1; [exact Free | left; congruence | exact (Before ofs Inside)]. }
  destruct (Mem.range_perm_storebytes _ _ _ bytes After) as (refreshed & Refresh).
  assert (refreshed = after) as ->; [|exact Refresh].
  apply memory_fields_extensional.
  - rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Refresh).
    assert (Mem.mem_contents after = Mem.mem_contents m) as Same by
      (rewrite (Mem.free_result _ _ _ _ _ Free); reflexivity).
    rewrite Same. symmetry. exact (Mem.storebytes_mem_contents _ _ _ _ _ Imported).
  - exact (Mem.storebytes_access _ _ _ _ _ Refresh).
  - exact (Mem.nextblock_storebytes _ _ _ _ _ Refresh).
Qed.

Theorem stack_release_preserves_view view ranges m after :
  Forall (fun range => fst (fst range) <> shared_block view) ranges ->
  Mem.free_list m ranges = Some after ->
  import_shared (Some view) m = Some m -> import_shared (Some view) after = Some after.
Proof.
  intro Private. revert m. induction Private as [|[[b lo] hi] rest Apart _ IH]; intros m Free Imported.
  - cbn [Mem.free_list] in Free. congruence.
  - cbn [Mem.free_list] in Free. destruct (Mem.free m b lo hi) as [middle|] eqn:One; [|discriminate].
    apply (IH middle Free). eapply private_free_keeps_import; eassumption.
Qed.
