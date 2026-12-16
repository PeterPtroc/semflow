From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ConfigClight MainReapProducer ProcessCore ProductionCollectBack ProductionCollectLoop
  ProductionControl ProductionParent ProductionReap ProductionReapReport ProductionSpawn ProductionTraceFields
  ProductionWaitFrame ProductionWorkerDispatch TraceRecordProof.
From SemFlow Require ConfigActors ConfigWords Input MainChildCounts ProductionConfigStorage WorkerActorResources
  WorkerSpawnResources WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation role := WorkerActorResources.actor_is_producer.

Lemma collect_role_field cfg actors i :
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  exists F, ConfigActors.actor_array actors (Vptr cfg Ptrofs.zero) =
    (role_cell (actor_at cfg i) (role (Znth i actors)) * F)%logic.
Proof.
  intros Index Size. rewrite (ConfigActors.expose_actor _ _ _ Index),
    (ProductionConfigStorage.vacant_actor_address cfg i ltac:(lia)).
  change (Vptr cfg (Ptrofs.repr (40 + 20 * i))) with (actor_at cfg i).
  destruct (WorkerActorResources.split_runtime_fields (Znth i actors) (actor_at cfg i)) as (R & Split).
  rewrite Split. unfold WorkerActorResources.actor_role_cell, role_cell.
  rewrite (@field_at_change_composite ConfigWords.CompSpecs TraceRecordProof.CompSpecs ProductionTraceFields.config_to_trace
    Tsh ConfigActors.t_actor [StructField _produces] (bool2val (role (Znth i actors)))
    (bool2val (role (Znth i actors))) (JMeq_refl _) eq_refl).
  match goal with |- exists _, ((?l * (?w * ?a * ?r)) * ?h)%logic = _ => exists (l * w * r * h)%logic end.
  change t_actor with ConfigActors.t_actor. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Lemma collect_frame_private c slots old R : collector_private c -> private_to (shared_addr c) R ->
  private_to (shared_addr c) (collector_frame c slots old R).
Proof.
  intros (Table & Cfg & Err & Status & _) Private. apply wait_frame_private; [exact Err|exact Status|].
  now apply spawn_frame_outside.
Qed.

Lemma collect_refresh c slots old R jm P : collector_private c -> private_to (shared_addr c) R ->
  (collector_frame c slots old R * TT)%logic (m_phi jm) ->
  VST.msl.seplog.derives (collector_frame c slots old R * TT)%logic P ->
  refresh_guard (shared_addr c) (m_dry jm) (reap_memory P).
Proof.
  intros Private Outside Own Derive bytes m Import.
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import
    (collect_frame_private _ _ _ _ Private Outside bytes) Own) as (fresh & Dry & Frame).
  exists fresh. split; [now symmetry|exact (WritevMemory.use_derives _ _ _ Derive Frame)].
Qed.

Definition updated_count typ xs count := upd_Znth (kind_code typ) xs (vint (count-1)).

Lemma collect_store_contract program ext pid c te jm typ xs count F :
  counts_addr c <> shared_addr c -> private_to (shared_addr c) (MainChildCounts.producers_at (counts_addr c) xs * F)%logic ->
  (MainChildCounts.producers_at (counts_addr c) xs * F * TT)%logic (m_phi jm) ->
  local_step_contract program ext pid
    (at_control pid None (collector_errno c) (shared_addr c) (m_dry jm)
      (MainReapProducer.before_decrement_store (loop_k c) (collector_env c) te typ count))
    (owned_control pid None (collector_errno c) (shared_addr c) (m_dry jm)
      (after_decrement_store (loop_k c) (collector_env c) te typ count)
      (MainChildCounts.producers_at (counts_addr c) (updated_count typ xs count) * F)%logic).
Proof.
  intros Prod Private Own. eapply private_effect_contract;
    [intro; now split|intro; now split|exact Private|exact Own|].
  intros bytes base view Sync Frame. rewrite VST.msl.seplog.sepcon_assoc in Frame.
  destruct (reap_decrement_store program (loop_k c) (collector_env c) te base (shared_view (shared_addr c) bytes)
    typ (counts_addr c) xs count (F * TT)%logic eq_refl Prod Sync Frame) as (after & Store & Import & _ & Post).
  exists after. split; [exact Store|]. split; [exact Import|now rewrite VST.msl.seplog.sepcon_assoc].
Qed.
