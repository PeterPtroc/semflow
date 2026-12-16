From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionParent ProductionTaskImage TraceClight TraceRecordProof.
From SemFlow Require Buffer ScalarFieldStore WorkerSpawnResources WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition local_task x j := data_at Tsh t_task (Buffer.item_id j, (Buffer.lane_value (Buffer.item_b j),
  (Vint (Buffer.item_value j), Vlong (Buffer.item_owner j)))) (ptr x).
Definition logged_item x j := logged_task (ptr x) (Buffer.item_id j) (Buffer.item_b j).
Definition local_payload x j := (field_at Tsh t_task [StructField _value] (Vint (Buffer.item_value j)) (ptr x) *
  field_at Tsh t_task [StructField _producer] (Vlong (Buffer.item_owner j)) (ptr x))%logic.

Lemma local_task_fields x j : local_task x j = (task_fields (Some (logged_item x j)) * local_payload x j)%logic.
Proof.
  unfold local_task, data_at at 1. rewrite (@field_at_Tstruct CompSpecs Tsh t_task [] _Task noattr _ _ (ptr x)
    eq_refl (JMeq_refl _)). simpl co_members.
  cbv [nested_sfieldlist_at struct_pred aggregate_pred.struct_pred list_rect fst snd].
  unfold mapsto_memory_block.withspacer. simpl. unfold local_payload, Buffer.lane_value.
  change (Buffer.lane_index (Buffer.item_b j)) with (kind_code (Buffer.item_b j)).
  apply VST.msl.seplog.pred_ext; cancel.
Qed.

Lemma local_task_private b x j : x <> b -> private_to b (local_task x j).
Proof. intros Apart bytes. apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Apart. Qed.

Local Lemma fits x : field_compatible t_task [] (ptr x).
Proof.
  unfold field_compatible, size_compatible, align_compatible; repeat split; try reflexivity; try exact I;
    try (apply la_env_cs_sound; reflexivity); vm_compute; congruence.
Qed.

Local Transparent mpred Nveric Sveric.
Lemma forget_local_task jm x j F : (local_task x j * F)%logic (m_phi jm) ->
  (memory_block Tsh 24 (ptr x) * F)%logic (m_phi jm).
Proof.
  intro Own. eapply WritevMemory.use_derives; [|exact Own].
  change 24 with (sizeof t_task). unfold local_task.
  apply VST.msl.seplog.sepcon_derives; [apply data_at_memory_block|apply VST.msl.seplog.derives_refl].
Qed.

(* Use the four typed stores in task_copy order. The frame contains the
   complete run, actor table, configuration and private errno resources. *)
Theorem store_local_task jm x id j F : Buffer.item_id j = ptr id ->
  (memory_block Tsh 24 (ptr x) * F)%logic (m_phi jm) -> exists after,
    task_stores (m_dry jm) x 0 id (Buffer.lane_index (Buffer.item_b j)) (Int.signed (Buffer.item_value j))
      (Int64.unsigned (Buffer.item_owner j)) (m_dry after) /\ (local_task x j * F)%logic (m_phi after).
Proof.
  intros Id Own.
  assert (Empty : (data_at_ Tsh t_task (ptr x) * F)%logic (m_phi jm)) by (rewrite <- memory_block_data_at_ by apply fits; exact Own).
  unfold data_at_ in Empty.
  assert (Member : forall field, in_members field (co_members (get_co _Task)) -> field_compatible t_task [StructField field] (ptr x)).
  { intros field In. apply (proj2 (field_compatible_cons _ _ [] _)). exact (conj In (fits x)). }
  pose proof (Member _id ltac:(vm_compute; intuition congruence)) as IdFit.
  pose proof (Member _type ltac:(vm_compute; intuition congruence)) as TypeFit.
  pose proof (Member _value ltac:(vm_compute; intuition congruence)) as ValueFit.
  pose proof (Member _producer ltac:(vm_compute; intuition congruence)) as ProducerFit.
  set (ty := Buffer.lane_value (Buffer.item_b j)). set (v := Vint (Buffer.item_value j)). set (p := Vlong (Buffer.item_owner j)).
  destruct (@ScalarFieldStore.store_owned_scalar_field CompSpecs jm t_task [StructField _id] Mptr _
    (ptr id) (ptr id) (ptr x) F IdFit eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general (ptr id) Mptr Mptr) Empty)
    as (m1 & S1 & _ & O1).
  destruct (@ScalarFieldStore.store_owned_scalar_field CompSpecs m1 t_task [StructField _type] Mint32 _
    ty ty (ptr x) F TypeFit eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general ty Mint32 Mint32) O1)
    as (m2 & S2 & _ & O2).
  destruct (@ScalarFieldStore.store_owned_scalar_field CompSpecs m2 t_task [StructField _value] Mint32 _
    v v (ptr x) F ValueFit eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general v Mint32 Mint32) O2)
    as (m3 & S3 & _ & O3).
  destruct (@ScalarFieldStore.store_owned_scalar_field CompSpecs m3 t_task [StructField _producer] Mint64 _
    p p (ptr x) F ProducerFit eq_refl eq_refl (JMeq_refl _) I (decode_encode_val_general p Mint64 Mint64) O3)
    as (after & S4 & _ & Post).
  rewrite field_compatible_field_address in S1, S2, S3, S4 by assumption.
  exists after. split.
  - exists (m_dry m1), (m_dry m2), (m_dry m3). rewrite Int.repr_signed, Int64.repr_unsigned.
    exact (conj S1 (conj S2 (conj S3 S4))).
  - unfold local_task. rewrite Id. exact Post.
Qed.
