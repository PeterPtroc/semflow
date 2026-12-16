From Coq Require Import List ZArith Lia Strings.String.
From compcert Require Import AST Ctypes Clight Memory Memdata Values Integers Maps.
From SemFlow Require Import ProcessCore.
Import ListNotations.
Local Open Scope Z_scope.

(* The scheduled external call is taken from the process's actual Clight
   continuation. Ordinary steps cannot implement the same call because the
   guard rejects external Callstate. *)
Definition at_release_store w pid b offset value :=
  exists pr sg args ret cc k m,
    PTree.get pid (processes w) = Some pr /\
    life pr = Running (syscall "__atomic_store_4"%string sg args ret cc
      [Vptr b offset; Vint value; int_arg 3] k m).

Lemma reduction_release_store transition ge pid pr w sg args ret cc b offset value k m event l w' :
  reduce transition ge pid pr w (syscall "__atomic_store_4"%string sg args ret cc
     [Vptr b offset; Vint value; int_arg 3] k m) event l w' ->
  event = CStep /\ w' = w /\ exists updated,
    Mem.store Mint32 m b (Ptrofs.unsigned offset) (Vint value) = Some updated /\
    l = Running (Returnstate Vundef k updated).
Proof.
  unfold syscall. intro Reduce. inversion Reduce; subst;
    try solve [discriminate | cbn [local_c_state] in *; contradiction].
  repeat split; eauto.
Qed.

Theorem production_release_transition transition w pid b offset value event w' before :
  production_fragment_step transition w pid event w' ->
  at_release_store w pid b offset value -> mapping w = Some before ->
  event = CStep /\
  exists pr original k synchronized updated after,
    PTree.get pid (processes w) = Some pr /\ life pr = Running original /\
    import_shared (Some before) (state_mem original) = Some synchronized /\
    Mem.store Mint32 synchronized b (Ptrofs.unsigned offset) (Vint value) = Some updated /\
    shared_block after = shared_block before /\
    Mem.loadbytes updated (shared_block before) 0 (Z.of_nat (List.length (shared_bytes before))) =
      Some (shared_bytes after) /\
    w' = update_life (replace_mapping w after) pid pr (Running (Returnstate Vundef k updated)).
Proof.
  intros (prog & _ & S) (pr & sg & args & ret & cc & k & m & Present & AtStore) Before.
  inversion S as [x reduced who current s imported op l region Found RunningS Import Reduce Export]; subst.
  assert (current = pr) as -> by congruence.
  rewrite AtStore in RunningS. injection RunningS as Same. subst s.
  cbn [with_mem] in Reduce.
  destruct (reduction_release_store _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reduce)
    as (-> & -> & updated & Store & ->).
  cbn [reconcile state_mem] in Export. unfold export_shared in Export. rewrite Before in Export.
  destruct (Mem.loadbytes updated (shared_block before) 0 (Z.of_nat (List.length (shared_bytes before))))
    as [bytes |] eqn:Bytes; [|discriminate]. inversion Export; subst region.
  split; [reflexivity |].
  exists pr, (syscall "__atomic_store_4"%string sg args ret cc
    [Vptr b offset; Vint value; int_arg 3] k m), k, imported, updated, (shared_view (shared_block before) bytes).
  rewrite Before in Import. repeat split; assumption || reflexivity.
Qed.

Theorem production_release_exports transition w pid b offset value event w' before :
  production_fragment_step transition w pid event w' ->
  at_release_store w pid b offset value -> mapping w = Some before ->
  event = CStep /\ semaphore_set w' = semaphore_set w /\ adjustments w' = adjustments w /\
  exists old_mem new_mem after,
    Mem.store Mint32 old_mem b (Ptrofs.unsigned offset) (Vint value) = Some new_mem /\
    mapping w' = Some after /\ shared_block after = shared_block before /\
    Mem.loadbytes new_mem (shared_block before) 0 (Z.of_nat (List.length (shared_bytes before))) =
      Some (shared_bytes after).
Proof.
  intros Step AtStore Before.
  destruct (production_release_transition _ _ _ _ _ _ _ _ _ Step AtStore Before)
    as (-> & pr & original & k & old_mem & new_mem & after & _ & _ & _ & Store & Block & Bytes & ->).
  split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
  exists old_mem, new_mem, after. repeat split; assumption || reflexivity.
Qed.

Lemma same_mapped_subrange m m' b n bytes offset size :
  Mem.loadbytes m b 0 n = Some bytes -> Mem.loadbytes m' b 0 n = Some bytes ->
  0 <= offset -> 0 <= size -> offset + size <= n ->
  Mem.loadbytes m b offset size = Mem.loadbytes m' b offset size.
Proof.
  intros Old New Offset Size Bound.
  assert (0 <= n - offset) as Tail by lia.
  assert (forall memory, Mem.loadbytes memory b 0 n = Some bytes ->
      exists data, Mem.loadbytes memory b offset size = Some data /\
        data = firstn (Z.to_nat size) (skipn (Z.to_nat offset) bytes)) as Subrange.
  { intros memory Loaded.
    replace n with (offset + (n - offset)) in Loaded at 1 by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Loaded ltac:(lia) ltac:(lia))
      as (prefix & tail & Prefix & Remainder & ->).
    rewrite Z.add_0_l in Remainder.
    replace (n - offset) with (size + (n - offset - size)) in Remainder by lia.
    destruct (Mem.loadbytes_split _ _ _ _ _ _ Remainder ltac:(lia) ltac:(lia))
      as (data & suffix & Data & _ & ->).
    exists data. split; [exact Data |].
    rewrite <- (Mem.loadbytes_length _ _ _ _ _ Prefix), skipn_app, skipn_all,
      Nat.sub_diag. cbn. rewrite <- (Mem.loadbytes_length _ _ _ _ _ Data), firstn_app,
      firstn_all, Nat.sub_diag. now rewrite app_nil_r. }
  destruct (Subrange _ Old) as (first & -> & ->).
  destruct (Subrange _ New) as (second & -> & ->). reflexivity.
Qed.

(* The store becomes visible to any later importer of this view, assuming
   the word is inside the mapped region. This is a property of the process
   fragment, independent of which actor can reach the store. *)
Theorem production_release_visible transition w pid b offset value event w' before reader synced :
  production_fragment_step transition w pid event w' ->
  at_release_store w pid b offset value -> mapping w = Some before ->
  shared_block before = b -> Ptrofs.unsigned offset + 4 <= Z.of_nat (List.length (shared_bytes before)) ->
  import_shared (mapping w') reader = Some synced ->
  Mem.load Mint32 synced b (Ptrofs.unsigned offset) = Some (Vint value).
Proof.
  intros S AtStore Before Block Bounds Import.
  destruct (production_release_exports _ _ _ _ _ _ _ _ _ S AtStore Before)
    as (_ & _ & _ & old_mem & new_mem & after & Store & Map & Block' & Bytes).
  rewrite Map in Import. pose proof (imported_view_is_current _ _ _ Import) as Imported.
  assert (Z.of_nat (List.length (shared_bytes after)) = Z.of_nat (List.length (shared_bytes before))) as Len.
  { apply Mem.loadbytes_length in Bytes. rewrite Nat2Z.id in Bytes. lia. }
  rewrite Len, Block', Block in Imported. rewrite Block in Bytes.
  pose proof (same_mapped_subrange new_mem synced b _ _ (Ptrofs.unsigned offset) 4 Bytes Imported
    (proj1 (Ptrofs.unsigned_range_2 offset)) ltac:(lia) Bounds) as View.
  assert (Mem.load Mint32 new_mem b (Ptrofs.unsigned offset) = Some (Vint value)) as Current
    by exact (Mem.load_store_same _ _ _ _ _ _ Store).
  destruct (Mem.load_loadbytes _ _ _ _ _ Current) as (word & Word & Decode).
  change (size_chunk Mint32) with 4 in Word.
  rewrite Word in View. rewrite Decode.
  apply Mem.loadbytes_load; [symmetry; exact View |].
  exact (proj2 (Mem.load_valid_access _ _ _ _ _ Current)).
Qed.
