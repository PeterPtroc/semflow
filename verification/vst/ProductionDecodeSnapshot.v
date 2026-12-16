From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ProductionDecodeTasks ProductionFormatInputs ProductionParent ProductionPutSource
  ProductionSpawn ProductionTraceFields ProductionPublicRows.
From SemFlow Require ConfigActors ConfigReadPrefix ConfigTask ConfigTaskRefinement ConfigWords Input ProcessFork
  ProductionProducerPlan WritevMemory.
#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.

Theorem snapshot_reads ep b rb cfg actors tasks jm accepted conf records :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  worker_snapshot ep b rb cfg actors tasks jm ->
  (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) ->
  config_reads (m_dry jm) cfg actors tasks conf.
Proof.
  intros (Tokens & Listed & _ & Order & Match & _) (_ & eb & eo & sid & local & producers & status & children & cells &
    _ & _ & _ & _ & _ & _ & Owned) Inputs.
  destruct (ConfigReadPrefix.configuration_bounds _ _ _ Tokens) as [Bounds _].
  destruct (ConfigReadPrefix.ordered_actors_fit _ _ Bounds Listed Order) as [[_ Size] Valid].
  split.
  - intros i Index. apply actor_name_read with (R := (ConfigTask.task_texts tasks * TT)%logic);
      [exact Index|exact Size|now apply Forall_Znth|exact Inputs].
  - intros j J. cbn zeta. assert (Len : Zlength tasks <= 100).
    { rewrite (Forall2_Zlength Match), Zlength_correct. destruct Tokens. lia. }
    assert (Stored : ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) (Znth j (Input.tasks records)))
      by (eapply Forall2_Znth; [exact Match|exact J]).
    split.
    + assert (Texts : (ConfigTask.task_texts tasks * TT)%logic (m_phi jm)).
      { rewrite <- ProductionFormatInputs.room. eapply WritevMemory.use_derives; [|exact Owned]. unfold spawn_frame, table_frame, spawn_private, parent_payload.
        cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
      exact (proj1 (Forall_Znth _ _) (ProcessFork.task_texts_in_memory jm _ _ Texts) j J).
    + destruct (selected_task_storage cfg tasks j J Len) as (R & Split).
      assert (Slot : (data_at Tsh ConfigOwned.t_task (ConfigOwned.task_repr (ConfigTask.slot (Znth j tasks)))
        (ProductionTaskLoads.task_pointer cfg j) * TT)%logic (m_phi jm)).
      { rewrite <- ProductionFormatInputs.room. eapply WritevMemory.use_derives; [|exact Owned]. unfold spawn_frame, table_frame, spawn_private, parent_payload.
        rewrite Split. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
      split; [exact (proj1 (ProductionPutSource.source_image jm cfg j _ _ _ ltac:(lia) Stored Slot))|].
      intros job Matches. eapply ProductionPutSource.source_image; [lia|exact Matches|exact Slot].
Qed.
