From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ConfigOwned ProductionCollectLoop ProductionCollectFinish ProductionMainChildren
  ProductionMainStack ProductionStartupFrame.
From SemFlow Require ConfigActors ConfigInit ConfigTask Input MainClose MainReapFinish MainSharedInit MainWait
  ProductionConfigStorage WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition remaining_stack c le sid := (MainClose.run_args Tsh (ptr (run_addr c)) (ptr (shared_addr c)) sid *
  (MainReapFinish.reaped_flag (flag_addr c) true * (main_aux (shared_addr c) le * TT)))%logic.
Definition config_residue addr tail conf actors tasks :=
  let cfg := ptr addr in
  (ConfigTask.table_unused tasks cfg * (ConfigInit.capacity_field cfg (Vint (Int.repr (Input.capacity conf))) *
    (ConfigInit.counts_field (ConfigInit.configuration_counts conf) cfg * (ConfigActors.actor_table actors cfg *
      (ConfigInit.vacant_actors (Zlength actors) cfg * (ProductionConfigStorage.initial_config_padding addr *
        tail))))))%logic.
Definition config_cells addr tail conf actors tasks :=
  let cfg := ptr addr in let entries := map ConfigTask.slot tasks in
  (task_count Tsh (Zlength entries) cfg * (task_array Tsh entries cfg * config_residue addr tail conf actors tasks))%logic.

Definition destroy_frame c le sid := config_residue (config_addr c) (remaining_stack c le sid).
Definition destroy_cells c le sid := config_cells (config_addr c) (remaining_stack c le sid).

Lemma prepare_config addr tail conf actors tasks jm :
  Forall ConfigTask.entry_extent tasks ->
  (MainSharedInit.capacity_at (Input.capacity conf) (ptr addr) * (workload_resources addr conf actors tasks * tail) * TT)%logic (m_phi jm) ->
  (TT * (owned (map id_storage (map ConfigTask.slot tasks)) * config_cells addr tail conf actors tasks))%logic (m_phi jm).
Proof.
  intros Extent Own. rewrite <- ProductionMainStack.room. unfold config_cells, config_residue. cbn zeta.
  rewrite Zlength_map, parsed_capacity_for_main, parsed_counts_for_main.
  rewrite map_map. fold ConfigTask.entry_location. fold (ConfigTask.known_allocations tasks).
  eapply WritevMemory.use_derives; [|exact Own]. unfold workload_resources, ConfigTask.task_table, ConfigTask.table_used.
  sep_apply (ConfigTask.task_texts_can_be_freed tasks Extent). cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Lemma recover_config addr (tail : mpred) conf actors tasks jm :
  (TT * config_cells addr tail conf actors tasks)%logic (m_phi jm) ->
  (memory_block Tsh 3080 (ptr addr) * (tail * TT))%logic (m_phi jm).
Proof.
  intro Own. unfold config_cells, config_residue in Own. cbn zeta in Own. rewrite Zlength_map in Own.
  eapply WritevMemory.use_derives; [|exact Own].
  eapply VST.msl.seplog.derives_trans; [|exact (ProductionConfigStorage.config_fields_own_stack addr
    (Vint (Int.repr (Input.capacity conf))) (ConfigInit.configuration_counts conf) actors tasks (tail * TT)%logic)].
  unfold ConfigActors.actor_table, ConfigTask.table_used. cancel.
Qed.

Lemma prepare_destroy c le sid conf actors tasks jm :
  main_env (ProductionCollectLoop.caller c) = le -> Forall ConfigTask.entry_extent tasks ->
  (MainReapFinish.reaped_flag (flag_addr c) true * caller_post c sid conf actors tasks * TT)%logic (m_phi jm) ->
  (TT * (owned (map id_storage (map ConfigTask.slot tasks)) * destroy_cells c le sid conf actors tasks))%logic (m_phi jm).
Proof.
  intros <- Extent Own. apply prepare_config; [exact Extent|].
  eapply WritevMemory.use_derives; [|exact Own]. unfold caller_post,remaining_stack.
  cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Lemma recover_main_stack c le sid conf actors tasks jm :
  (TT * destroy_cells c le sid conf actors tasks)%logic (m_phi jm) ->
  main_stack le (shared_addr c) (config_addr c) (run_addr c) (flag_addr c) sid (m_phi jm).
Proof.
  intro Own. change ((memory_block Tsh 3080 (ptr (config_addr c)) * remaining_stack c le sid)%logic (m_phi jm)).
  assert (Room : remaining_stack c le sid = (remaining_stack c le sid * TT)%logic).
  { unfold remaining_stack. rewrite !VST.msl.seplog.sepcon_assoc. do 3 f_equal. symmetry. exact ProductionMainStack.room. }
  rewrite Room. exact (recover_config _ _ _ _ _ _ Own).
Qed.
