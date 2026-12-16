From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Memdata Memory Values.
From VST.sepcomp Require Import mem_lemmas.
From SemFlow Require Import ProcessCore.
From SemFlow Require SharedProjection.

Local Open Scope Z_scope.

Local Definition explicitly_stored {T} (key : positive) (m : PMap.t T) :=
  exists v, PTree.get key (snd m) = Some v.

Local Lemma inserted_cell {T} key (m : PMap.t T) v :
  explicitly_stored key (PMap.set key v m).
Proof. unfold explicitly_stored, PMap.set. cbn. exists v. apply PTree.gss. Qed.

Local Lemma pmap_set_keeps_cell {T} key changed (m : PMap.t T) v :
  explicitly_stored key m -> explicitly_stored key (PMap.set changed v m).
Proof.
  intros (old & At). destruct (peq key changed) as [-> | Other].
  - exact (inserted_cell changed m v).
  - exists old. unfold PMap.set. cbn. now rewrite PTree.gso.
Qed.

Local Lemma store_present_cell {T} key (m : PMap.t T) :
  explicitly_stored key m -> PMap.set key (PMap.get key m) m = m.
Proof.
  destruct m as [d t]. intros (old & At).
  unfold PMap.set, PMap.get. cbn in At |- *. rewrite At.
  now rewrite PTree.gsident by exact At.
Qed.

Local Lemma setN_keeps_cell xs ofs c key :
  explicitly_stored key c -> explicitly_stored key (Mem.setN xs ofs c).
Proof.
  revert ofs c. induction xs as [|v xs IH]; intros ofs c At; cbn [Mem.setN]; [exact At |].
  apply IH, pmap_set_keeps_cell. exact At.
Qed.

Local Lemma setN_writes_all xs c start ofs :
  start <= ofs < start + Z.of_nat (length xs) ->
  explicitly_stored (ZIndexed.index ofs) (Mem.setN xs start c).
Proof.
  revert c start. induction xs as [|v xs IH]; intros c start Inside; cbn [length] in Inside; [lia |].
  cbn [Mem.setN]. destruct (Z.eq_dec start ofs) as [-> | Other].
  - apply setN_keeps_cell, inserted_cell.
  - apply IH. rewrite Nat2Z.inj_succ in Inside. lia.
Qed.

Local Lemma rewrite_present_bytes n ofs c :
  (forall z, ofs <= z < ofs + Z.of_nat n -> explicitly_stored (ZIndexed.index z) c) ->
  Mem.setN (Mem.getN n ofs c) ofs c = c.
Proof.
  revert ofs. induction n as [|n IH]; intros ofs Marked; [reflexivity |].
  cbn [Mem.getN Mem.setN]. unfold ZMap.get, ZMap.set at 1.
  rewrite store_present_cell by (apply Marked; rewrite Nat2Z.inj_succ; lia).
  apply IH. intros z Bounds. apply Marked. rewrite Nat2Z.inj_succ. lia.
Qed.

(* The incoming import materializes every mapped byte. After a scalar
   store across either address space, exporting the bytes and importing
   them back leaves the resulting CompCert memory exactly unchanged. *)
Theorem scalar_store_synchronizes_view view raw before after ch b ofs v :
  import_shared (Some view) raw = Some before ->
  Mem.store ch before b ofs v = Some after ->
  exists next,
    export_shared (Some view) after = Some (Some next) /\
    import_shared (Some next) after = Some after /\
    shared_block next = shared_block view /\
    length (shared_bytes next) = length (shared_bytes view).
Proof.
  destruct view as [shared previous]. cbn [import_shared shared_block shared_bytes]. intros Import Store.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Import) as W0.
  assert (Mem.range_perm after shared 0 (0 + Z.of_nat (length previous)) Cur Writable) as W.
  { intros z Range. eapply Mem.perm_store_1; [exact Store |].
    eapply Mem.perm_storebytes_1; [exact Import | exact (W0 z Range)]. }
  assert (Mem.range_perm after shared 0 (0 + Z.of_nat (length previous)) Cur Readable) as Readable.
  { intros z Range. eapply Mem.perm_implies; [exact (W z Range) | constructor]. }
  destruct (Mem.range_perm_loadbytes after shared 0 _ Readable) as (bytes & Bytes).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Bytes) as Length. rewrite Nat2Z.id in Length.
  exists (shared_view shared bytes). split.
  - unfold export_shared. cbn [shared_block shared_bytes]. now rewrite Bytes.
  - split; [|now split]. cbn [import_shared shared_block shared_bytes].
    rewrite <- Length in W.
    destruct (Mem.range_perm_storebytes _ _ _ bytes W) as (refreshed & Refresh).
    assert (refreshed = after) as ->; [|exact Refresh].
    apply SharedProjection.memory_fields_extensional.
    + rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Refresh).
      pose proof (loadbytes_D _ _ _ _ _ Bytes) as (_ & Readback).
      rewrite Readback, Nat2Z.id.
      pose proof (Mem.store_mem_contents _ _ _ _ _ _ Store) as Contents.
      pose proof (Mem.storebytes_mem_contents _ _ _ _ _ Import) as Original.
      assert (forall z, 0 <= z < Z.of_nat (length previous) ->
        explicitly_stored (ZIndexed.index z) (PMap.get shared (Mem.mem_contents after))) as Marked.
      { intros z Within. rewrite Contents. destruct (peq shared b) as [-> | Other].
        - rewrite PMap.gss. apply setN_keeps_cell. rewrite Original, PMap.gss. now apply setN_writes_all.
        - rewrite PMap.gso by exact Other. rewrite Original, PMap.gss. now apply setN_writes_all. }
      rewrite rewrite_present_bytes by (intros z Range; apply Marked; lia).
      apply store_present_cell. rewrite Contents, Original.
      apply pmap_set_keeps_cell, inserted_cell.
    + exact (Mem.storebytes_access _ _ _ _ _ Refresh).
    + exact (Mem.nextblock_storebytes _ _ _ _ _ Refresh).
Qed.
