From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionDiagnostics SharedProjection.
From SemFlow Require ConfigLibc ProcessStackView ProductionFormatStore.
Local Open Scope Z_scope.

(* The text lives in a new private block. Retaining an exact shared
   import also needs equality of the underlying CompCert byte maps. *)
Local Lemma drop_sync view m after b lo hi :
  import_shared (Some view) m = Some m -> b <> shared_block view ->
  Mem.drop_perm m b lo hi Readable = Some after ->
  import_shared (Some view) after = Some after.
Proof.
  destruct view as [shared bytes]. cbn [import_shared shared_block shared_bytes]. intros Same Apart Drop.
  pose proof (Mem.storebytes_range_perm _ _ _ _ _ Same) as Before.
  assert (Mem.range_perm after shared 0 (0 + Z.of_nat (length bytes)) Cur Writable) as After.
  { intros i Inside. eapply Mem.perm_drop_3; [exact Drop |left;congruence| exact (Before i Inside)]. }
  destruct (Mem.range_perm_storebytes _ _ _ bytes After) as (refreshed & Refresh).
  assert (refreshed = after) as ->; [|exact Refresh]. apply memory_fields_extensional.
  - assert (Mem.mem_contents after = Mem.mem_contents m) as Contents.
    { unfold Mem.drop_perm in Drop. destruct Mem.range_perm_dec; [now inversion Drop|discriminate]. }
    rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Refresh), Contents.
    symmetry. exact (Mem.storebytes_mem_contents _ _ _ _ _ Same).
  - exact (Mem.storebytes_access _ _ _ _ _ Refresh).
  - exact (Mem.nextblock_storebytes _ _ _ _ _ Refresh).
Qed.

Lemma text_keeps_import view m text ptr after :
  Mem.valid_block m (shared_block view) -> import_shared (Some view) m = Some m ->
  readonly_text m text ptr after ->
  import_shared (Some view) after = Some after.
Proof.
  intros Valid Sync [allocated slot initialized final A Store Drop].
  assert (Apart : slot <> shared_block view) by (intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ A Valid)).
  pose proof (ProcessStackView.allocation_keeps_shared_import _ _ _ _ _ _ A Valid Sync) as Fresh.
  eapply drop_sync; [exact (ProductionFormatStore.private_bytes_sync _ _ _ _ _ _ Fresh Apart Store)|exact Apart|exact Drop].
Qed.

Theorem text_reply_frame m log err ptr after :
  readonly_text m (strerror_text log err) ptr after ->
  ConfigLibc.dry_cstring after ptr (strerror_text log err) /\
  Mem.unchanged_on (fun b _ => Mem.valid_block m b) m after /\
  exists slot, ptr = Vptr slot Ptrofs.zero /\ ~ Mem.valid_block m slot.
Proof.
  intro Reply. destruct (strerror_text_materializes m log err) as (addr & out & Made & Text).
  destruct Reply as [a b i f Alloc Store Drop].
  split.
  - inversion Made; congruence.
  - pose proof (Mem.fresh_block_alloc _ _ _ _ _ Alloc) as New. split; [|now exists b].
    eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on;exact Alloc|].
    eapply Mem.unchanged_on_trans.
    + eapply Mem.storebytes_unchanged_on; [exact Store|intros z Range; exact New].
    + eapply Mem.drop_perm_unchanged_on; [exact Drop|intros z Range;exact New].
Qed.
