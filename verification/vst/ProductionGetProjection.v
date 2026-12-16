From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProductionBufferAppend ProductionBufferGap
  ProductionBufferScan ProductionGetCopy ProductionGetReturn ProductionPoolAppend ProductionPoolPath
  ProductionPoolStore ProductionPutProjection ProductionSharedPath ProductionTaskImage SharedProjection.
From SemFlow Require Buffer BufferPut.

#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* The pointer agreement required by a shift follows directly from the
   bytes of the old queue, even when the reader has no configuration map. *)
Lemma queue_images family b bytes target common raw synced live i :
  projected_pool family b bytes target common -> (exists f, family f raw) ->
  (forall f base, family f base -> blockwise f) -> import_shared (backing b bytes) raw = Some synced ->
  784 <= Z.of_nat (length bytes) -> Zlength live <= 32 -> live_image synced b live ->
  forall v, queue_values (remove_Znth i live) v -> exists image, forall f base, family f base -> Val.inject f v image.
Proof.
  intros Pool Member Blocks Import Size Limit Slots v [(j & In & ->)|[(z & ->)|(z & ->)]].
  - assert (InLive : List.In j live).
    { unfold remove_Znth in In. apply in_app_or in In. destruct In; eapply sublist_In; eassumption. }
    apply In_Znth_iff in InLive as (z & Z & <-).
    destruct (Slots z Z) as (id & Id & Load & _). rewrite Id.
    assert (Shared : common_block family b target) by (intros f base Live; exact (proj1 (Pool f base Live))).
    destruct (common_pointer_field family b bytes target common raw b target (slot_pos z+0) id Pool Member Shared
      ltac:(intros f base Live; split; [exact (Blocks f base Live)|]; intros m Peer;
        eapply peer_load; [exact Import|exact Peer|unfold slot_pos; lia|unfold slot_pos; cbn [size_chunk]; lia|exact Load]))
      as (text & Text & Read).
    exists (Vptr text Ptrofs.zero). intros f base Live. eapply Val.inject_ptr; [exact (Text f base Live)|reflexivity].
  - exists (Vint z). intros. constructor.
  - exists (Vlong z). intros. constructor.
Qed.

Definition include_copy (family : meminj -> mem -> Prop) writer written f base :=
  family f base \/ (f = writer /\ base = written).

Lemma private_copy_pool family writer b bytes target common raw synced x j written :
  projected_pool family b bytes target common -> family writer raw -> writer x = None ->
  import_shared (backing b bytes) raw = Some synced -> copied_item synced x j written ->
  import_shared (backing b bytes) written = Some written ->
  projected_pool (include_copy family writer written) b bytes target common.
Proof.
  intros Pool Member Fresh Import (id & _ & a & c & d & A & C & D & E) Sync f base [Live|[-> ->]];
    [exact (Pool f base Live)|].
  destruct (Pool writer raw Member) as (Block & m & In & Inj). assert (m = synced) as -> by congruence.
  split; [exact Block|]. exists written. split; [exact Sync|].
  eapply Mem.store_unmapped_inject; [|exact E|exact Fresh].
  eapply Mem.store_unmapped_inject; [|exact D|exact Fresh].
  eapply Mem.store_unmapped_inject; [|exact C|exact Fresh].
  eapply Mem.store_unmapped_inject; [exact Inj|exact A|exact Fresh].
Qed.

Theorem get_projects_pool ge family writer b bytes target common raw synced x k written after next cap na nb live lane i :
  projected_pool family b bytes target common -> family writer raw -> writer x = None ->
  (forall f base, family f base -> blockwise f) -> import_shared (backing b bytes) raw = Some synced ->
  784 <= Z.of_nat (length bytes) -> Buffer.buffer_ok cap na nb live -> live_image synced b live ->
  import_shared (backing b bytes) written = Some written -> length next = length bytes ->
  import_shared (backing b next) written = Some after ->
  get_effect ge b (Z.of_nat (length bytes)) k x synced written after cap na nb live lane i ->
  let family' := include_copy family writer written in
  exists updated, projected_pool family' b next target updated /\
    clos_refl_trans_1n mem (mapped_edit target (Z.of_nat (length bytes))
      (pool_image family' (queue_values (remove_Znth i live)))) common updated.
Proof.
  intros Pool Member Fresh Blocks Import Size Ok Slots Sync Len Direct
    (First & Copy & Safe & Counts & Live & Keep & regs & Path) family'.
  pose proof (private_copy_pool _ _ _ _ _ _ _ _ _ _ _ Pool Member Fresh Import Copy Sync) as More.
  assert (Extend : forall f base, family' f base -> blockwise f).
  { intros f base [Old|[-> ->]]; [exact (Blocks f base Old)|exact (Blocks writer raw Member)]. }
  assert (Limit : Zlength live <= 32).
  { pose proof (BufferPut.counts_sum _ _ _ _ Ok). destruct (proj1 Ok) as (Cap & Na & Nb & Sum). lia. }
  eapply pool_path with (raw := written) (bytes := bytes); [exact Path|exact More|exists writer; now right| |reflexivity|exact Len|exact Sync|exact Direct].
  exact (queue_images family' _ _ _ _ raw _ _ i More (ex_intro _ writer (or_introl Member)) Extend Import Size Limit Slots).
Qed.
