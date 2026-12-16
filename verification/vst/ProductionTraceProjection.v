From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionPoolStore ProductionQueueImage ProductionTraceRecord
  TraceRecordProof TraceRecordWrite.

Local Open Scope Z_scope.
Local Notation slot_offset := TraceRecordWrite.slot_offset.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation loc i delta := (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (slot_offset i)) (Ptrofs.repr delta))).

Lemma record_offset i ch delta : 0 <= i < trace_cap -> 0 <= delta -> delta + size_chunk ch <= 32 ->
  slot_offset i <= loc i delta /\ loc i delta + size_chunk ch <= slot_offset i + 32.
Proof.
  intros Space Start Fit. pose proof (size_chunk_pos ch). unfold slot_offset, trace_cap in *.
  rewrite ptrofs_add_repr, Ptrofs.unsigned_repr by rep_lia. lia.
Qed.

Definition outside_record (b : block) i x z := x <> b \/
  ((z < 788 \/ 792 <= z) /\ (z < slot_offset i \/ slot_offset i+32 <= z)).

Theorem trace_frame b i actor id m final :
  0 <= i < trace_cap -> trace_effect b i actor id m final -> Mem.unchanged_on (outside_record b i) m final.
Proof.
  intros Space (filled & Stores & Count). induction Stores as [m|m mid filled Edit Tail IH].
  - eapply Mem.store_unchanged_on; [exact Count|]. unfold outside_record. cbn [size_chunk]. intros; lia.
  - destruct Edit as (ch & delta & v & Start & Fit & Value & Write).
    pose proof (record_offset _ _ _ Space Start Fit) as Range.
    eapply Mem.unchanged_on_trans; [|exact (IH Count)].
    eapply Mem.store_unchanged_on; [exact Write|]. unfold outside_record. intros; lia.
Qed.

Theorem trace_queue conf tasks b i actor id m final cap na nb live :
  0 <= i < trace_cap -> trace_effect b i actor id m final -> queue_image conf tasks m b cap na nb live ->
  queue_image conf tasks final b cap na nb live.
Proof.
  intros Space Edit Queue. eapply keep_queue_image; [exact Queue|].
  eapply Mem.unchanged_on_implies; [exact (trace_frame _ _ _ _ _ _ Space Edit)|].
  unfold outside_record, slot_offset. intros. right. lia.
Qed.

(* The image is independent of the selected writer. This covers the task
   ID as well as the no-task case where the linked dash literal is stored. *)
Definition common_value (family : meminj -> mem -> Prop) v image :=
  forall f base, family f base -> Val.inject f v image.

Theorem pool_record family b bytes target common raw m i actor id filled who text :
  projected_pool family b bytes target common -> (exists f, family f raw) ->
  common_value family actor who -> common_value family id text ->
  import_shared (backing b bytes) raw = Some m -> 0 <= i < trace_cap ->
  slot_offset i + 32 <= Z.of_nat (length bytes) -> record_stores b i actor id m filled ->
  exists out updated, length out = length bytes /\ import_shared (backing b out) raw = Some filled /\
    record_stores target i who text common updated /\ projected_pool family b out target updated.
Proof.
  intros Pool Member Actor Id Import Space Size Stores. revert bytes common Pool Import Size.
  induction Stores as [m|m mid filled Edit Tail IH]; intros bytes common Pool Import Size.
  - exists bytes, common. refine (conj eq_refl (conj Import (conj _ Pool))). constructor.
  - destruct Edit as (ch & delta & v & Start & Fit & Value & Store).
    destruct (record_offset _ _ _ Space Start Fit) as (L & H).
    assert (Zero : 0 <= slot_offset i) by (unfold slot_offset; lia).
    assert (Image : exists image, record_value who text image /\ common_value family v image).
    { destruct Value as [->|[->|(n & ->)]].
      - exists who. split; [now left|exact Actor].
      - exists text. split; [now right; left|exact Id].
      - exists (Vint n). split; [right; right; now exists n|intros f base Live; constructor]. }
    destruct Image as (image & Permit & Inject).
    destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ Pool Member Import Store ltac:(lia) ltac:(lia) Inject)
      as (next & changed & Len & Direct & Write & More).
    destruct (IH next changed More Direct ltac:(now rewrite Len)) as (out & updated & Out & Read & Rest & Last).
    exists out, updated. refine (conj (eq_trans Out Len) (conj Read (conj _ Last))).
    econstructor 2; [|exact Rest]. exists ch, delta, image. auto.
Qed.

Theorem trace_projects_pool family b bytes target common raw m i actor id final who text next :
  projected_pool family b bytes target common -> (exists f, family f raw) ->
  common_value family actor who -> common_value family id text ->
  import_shared (backing b bytes) raw = Some m -> 0 <= i < trace_cap ->
  slot_offset i + 32 <= Z.of_nat (length bytes) -> trace_effect b i actor id m final ->
  length next = length bytes -> import_shared (backing b next) final = Some final ->
  exists updated, trace_effect target i who text common updated /\ projected_pool family b next target updated /\
    import_shared (backing b next) raw = Some final /\ Mem.unchanged_on (outside_record target i) common updated.
Proof.
  intros Pool Member Actor Id Import Space Size (filled & Stores & Count) Len Current.
  destruct (pool_record _ _ _ _ _ _ _ _ _ _ _ _ _ Pool Member Actor Id Import Space Size Stores)
    as (out & written & Bound & Direct & Edit & More).
  assert (Fit : 788 + size_chunk Mint32 <= Z.of_nat (length out)) by
    (rewrite Bound; cbn [size_chunk]; unfold slot_offset in Size; lia).
  destruct (pool_store _ _ _ _ _ _ _ _ _ _ _ _ More Member Direct Count ltac:(lia) Fit (fun f _ _ => Val.inject_int f _))
    as (published & updated & Same & Sync & Write & Result).
  pose proof (imported_view_is_current _ _ _ Current) as A. pose proof (imported_view_is_current _ _ _ Sync) as B.
  cbn [shared_block shared_bytes] in A, B. rewrite Same, Bound, <- Len in B. assert (published = next) as -> by congruence.
  assert (Effect : trace_effect target i who text common updated) by (exists written; now split).
  exists updated. exact (conj Effect (conj Result (conj Sync (trace_frame _ _ _ _ _ _ Space Effect)))).
Qed.
