From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
From SemFlow Require Import BufferCheckExecution ProcessCore ProductionBufferAppend ProductionPoolStore ProductionTaskImage.
From SemFlow Require Buffer ProcessKernelControls.

Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition common_block (family : meminj -> mem -> Prop) b target :=
  forall f base, family f base -> f b = Some (target, 0).

(* This transfer also applies to the in-place shift during a dequeue. *)
Theorem pool_task_stores family b bytes target common raw m z id kind value owner after text :
  projected_pool family b bytes target common -> (exists f, family f raw) -> common_block family id text ->
  import_shared (backing b bytes) raw = Some m -> 0 <= z -> z+24 <= Z.of_nat (length bytes) ->
  task_stores m b z id kind value owner after ->
  exists next updated, length next = length bytes /\ import_shared (backing b next) raw = Some after /\
    task_stores common target z text kind value owner updated /\ projected_pool family b next target updated.
Proof.
  intros Pool Member Text Import Start Bound (a & c & d & A & C & D & E).
  assert (Ptr : forall f base, family f base -> Val.inject f (Vptr id Ptrofs.zero) (Vptr text Ptrofs.zero)).
  { intros f base Live. eapply Val.inject_ptr; [exact (Text f base Live)|reflexivity]. }
  destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ Pool Member Import A ltac:(lia) ltac:(cbn [size_chunk]; lia) Ptr)
    as (xs & ma & S1 & I1 & A' & P1).
  destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ P1 Member I1 C ltac:(lia) ltac:(cbn [size_chunk]; lia)
    (fun f _ _ => Val.inject_int f _)) as (ys & mc & S2 & I2 & C' & P2).
  destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ P2 Member I2 D ltac:(lia) ltac:(cbn [size_chunk]; lia)
    (fun f _ _ => Val.inject_int f _)) as (zs & md & S3 & I3 & D' & P3).
  destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ P3 Member I3 E ltac:(lia) ltac:(cbn [size_chunk]; lia)
    (fun f _ _ => Val.inject_long f _)) as (next & updated & S4 & I4 & E' & P4).
  exists next, updated. split; [congruence|]. refine (conj I4 (conj _ P4)). exists ma, mc, md. auto.
Qed.

Theorem pool_append family b bytes target common raw m cap na nb id lane value owner after text next :
  projected_pool family b bytes target common -> (exists f, family f raw) -> common_block family id text ->
  import_shared (backing b bytes) raw = Some m -> 784 <= Z.of_nat (length bytes) ->
  Buffer.legal_counts cap na nb -> buffer_words m b cap na nb -> na+nb < cap -> lane_count lane na nb < cap-1 ->
  appended m b na nb id lane value owner after -> length next = length bytes ->
  import_shared (backing b next) raw = Some after ->
  exists updated, appended common target na nb text lane value owner updated /\
    buffer_words updated target cap (bumped na lane false) (bumped nb lane true) /\
    task_image updated target (slot_pos (na+nb)) text (Buffer.lane_index lane) value owner /\
    projected_pool family b next target updated.
Proof.
  intros Pool Member Text Import Size Counts Words Room Lane (copied & Copy & Store) Length Direct.
  pose proof Counts as (Cap & Na & Nb & Total).
  destruct (pool_task_stores _ _ _ _ _ _ _ (slot_pos (na+nb)) _ _ _ _ _ _ Pool Member Text Import
    ltac:(unfold slot_pos; lia) ltac:(unfold slot_pos; lia) Copy) as (xs & mid & Len & Read & Moved & More).
  assert (Range : 0 <= lane_pos lane /\ lane_pos lane + size_chunk Mint32 <= Z.of_nat (length xs)).
  { destruct lane; [change (0 <= 8 /\ 8+4 <= Z.of_nat (length xs))|change (0 <= 4 /\ 4+4 <= Z.of_nat (length xs))]; lia. }
  destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ More Member Read Store (proj1 Range) (proj2 Range)
    (fun f _ _ => Val.inject_int f _)) as (out & updated & Same & Final & Write & Result).
  assert (out = next) as ->.
  { pose proof (imported_view_is_current _ _ _ Final) as A. pose proof (imported_view_is_current _ _ _ Direct) as B.
    cbn [shared_block shared_bytes] in A, B. rewrite Same, Len, <- Length in A. congruence. }
  assert (Initial : buffer_words common target cap na nb).
  { destruct Member as (f & Live). destruct (Pool f raw Live) as (Block & sync & In & Inj).
    assert (sync = m) as -> by congruence. destruct Words as (K & A & B).
    repeat split; (eapply ProcessKernelControls.load_int_projects; [exact Inj|exact Block|eassumption]). }
  assert (Update : appended common target na nb text lane value owner updated) by now exists mid.
  destruct (append_effect _ _ _ _ _ _ _ _ _ _ Counts Initial Room Lane Update) as (_ & New & Image & _).
  exists updated. auto.
Qed.
