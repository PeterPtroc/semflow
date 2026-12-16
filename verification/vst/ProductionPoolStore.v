From Coq Require Import Lia List ZArith.
From compcert Require Import AST Coqlib Maps Memdata Memory Values.
From VST.sepcomp Require Import mem_lemmas.
From SemFlow Require Import ProcessCore ProductionSharedPath SharedProjection.

Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Local Lemma patch_same_cell bytes start a c z :
  ZMap.get z a = ZMap.get z c ->
  ZMap.get z (Mem.setN bytes start a) = ZMap.get z (Mem.setN bytes start c).
Proof.
  revert start a c. induction bytes as [|v bytes IH]; intros start a c Cell; cbn [Mem.setN]; [exact Cell|].
  apply IH. destruct (zeq z start) as [->|Other]; [now rewrite !ZMap.gss|now rewrite !ZMap.gso].
Qed.

(* Equality of the old backing suffices even for stores of pointer fragments.
   No agreement is needed on bytes outside the mapping. *)
Local Lemma same_export b bytes m p ch ofs v after other next next' :
  Mem.loadbytes m b 0 (Z.of_nat (length bytes)) = Some bytes ->
  Mem.loadbytes p b 0 (Z.of_nat (length bytes)) = Some bytes ->
  Mem.store ch m b ofs v = Some after -> Mem.store ch p b ofs v = Some other ->
  export_shared (backing b bytes) after = Some (backing b next) ->
  export_shared (backing b bytes) other = Some (backing b next') -> next = next'.
Proof.
  intros Old Peer Store Write A B. cbn [export_shared shared_block shared_bytes] in A, B.
  destruct (Mem.loadbytes after b 0 (Z.of_nat (length bytes))) as [xs|] eqn:X; [|discriminate].
  destruct (Mem.loadbytes other b 0 (Z.of_nat (length bytes))) as [ys|] eqn:Y; [|discriminate].
  injection A as ->. injection B as ->.
  rewrite (proj2 (loadbytes_D _ _ _ _ _ X)), (proj2 (loadbytes_D _ _ _ _ _ Y)), Nat2Z.id.
  rewrite (Mem.store_mem_contents _ _ _ _ _ _ Store), (Mem.store_mem_contents _ _ _ _ _ _ Write), !PMap.gss.
  apply Mem.getN_exten. intros z Inside. apply patch_same_cell. eapply matching_readback_cells; [exact Old|exact Peer|lia].
Qed.

(* Both private snapshots are refreshed from one physical byte sequence.
   A peer can replay the write on its own snapshot at exactly the same offset. *)
Theorem peer_replays_store b bytes raw m ch ofs v after base peer next :
  import_shared (backing b bytes) raw = Some m -> Mem.store ch m b ofs v = Some after ->
  0 <= ofs -> ofs + size_chunk ch <= Z.of_nat (length bytes) ->
  export_shared (backing b bytes) after = Some (backing b next) ->
  import_shared (backing b bytes) base = Some peer ->
  exists fresh, Mem.store ch peer b ofs v = Some fresh /\ import_shared (backing b next) base = Some fresh.
Proof.
  intros Import Store Start Bound Export Peer.
  assert (Write : Mem.valid_access peer ch b ofs Writable).
  { split; [|exact (proj2 (Mem.store_valid_access_3 _ _ _ _ _ _ Store))].
    cbn [import_shared shared_block shared_bytes] in Peer. intros pos Inside.
    eapply Mem.perm_storebytes_1; [exact Peer|]. apply (Mem.storebytes_range_perm _ _ _ _ _ Peer). lia. }
  destruct (Mem.valid_access_store _ _ _ _ v Write) as (fresh & Edit).
  assert (Patch : mapped_edit b (Z.of_nat (length bytes)) (fun _ => True) peer fresh).
  { right. exists ch, ofs, v. auto. }
  destruct (mapped_edit_backing _ _ _ _ _ _ Peer Patch) as (out & _ & Read & Refresh).
  assert (next = out) as ->.
  { eapply same_export; [| |exact Store|exact Edit|exact Export|exact Read];
      eapply (imported_view_is_current (shared_view b bytes)); eassumption. }
  now exists fresh.
Qed.

(* The family may include different archived memories for one injection.
   Thus the same result applies to peers that refresh their private state
   while this critical section is in progress. *)
Definition projected_pool (family : meminj -> mem -> Prop) b bytes target common :=
  forall f base, family f base -> projected_view f (shared_view b bytes) target common base.

Theorem pool_store family b bytes target common raw m ch ofs v after image :
  projected_pool family b bytes target common -> (exists f, family f raw) ->
  import_shared (backing b bytes) raw = Some m -> Mem.store ch m b ofs v = Some after ->
  0 <= ofs -> ofs + size_chunk ch <= Z.of_nat (length bytes) ->
  (forall f base, family f base -> Val.inject f v image) ->
  exists next updated, length next = length bytes /\ import_shared (backing b next) raw = Some after /\
    Mem.store ch common target ofs image = Some updated /\ projected_pool family b next target updated.
Proof.
  intros Pool (writer & Member) Import Store Start Bound Values.
  destruct (Pool writer raw Member) as (Block & sync & In & Inj).
  assert (sync = m) as -> by congruence.
  destruct (Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ _ Inj Store Block (Values writer raw Member))
    as (updated & Update & _).
  assert (Patch : mapped_edit b (Z.of_nat (length bytes)) (fun _ => True) m after).
  { right. exists ch, ofs, v. auto. }
  destruct (mapped_edit_backing _ _ _ _ _ _ Import Patch) as (next & Size & Export & Direct).
  exists next, updated. rewrite Z.add_0_r in Update. refine (conj Size (conj Direct (conj Update _))).
  intros f base Live. destruct (Pool f base Live) as (Backing & peer & Peer & Rel).
  destruct (peer_replays_store _ _ _ _ _ _ _ _ _ _ _ Import Store Start Bound Export Peer) as (fresh & Write & Read).
  destruct (Mem.store_mapped_inject _ _ _ _ _ _ _ _ _ _ _ Rel Write Backing (Values f base Live))
    as (other & Same & Project). rewrite Z.add_0_r in Same. assert (other = updated) as -> by congruence.
  split; [exact Backing|now exists fresh].
Qed.
