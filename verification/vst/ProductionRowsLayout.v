From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ProductionBatchRow ProductionCollectFinish ProductionCollectLoop ProductionCsvRecord
  ProductionFairCollection ProductionFormatInputs ProductionMainHeader ProductionPublicText ProductionReaderImage
  ProductionStartupFrame.
From SemFlow Require ConfigLibc ConfigTask ConfigTaskRefinement IdNormalization Input ProductionProducerPlan
  ProgramLink WritevMemory.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Lemma parsed_id p call run conf records c start finish n sid actors tasks ids addr key :
  launched p call run conf records c start finish n sid actors tasks ids ->
  input_separation p (config_addr c) tasks (collector_errno c) -> id_source p tasks addr key ->
  exists id, addr = ptr id /\ id <> errno_addr c /\ 0 < Zlength key.
Proof.
  intros Launch Apart Source. destruct (Apart _ _ eq_refl) as (_ & Dash & Task).
  destruct Source as [(j & Range & -> & ->)|(d & Found & -> & ->)].
  - exists (text_block (Znth j tasks)). split; [reflexivity|]. split; [apply Task; now apply Znth_In|].
    destruct (parsed _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as (_ & _ & _ & _ & Match & _).
    assert (Stored : ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) (Znth j (Input.tasks records)))
      by (eapply Forall2_Znth; [exact Match|exact Range]).
    destruct Stored as (_ & (src & Integer & Positive & ->) & _).
    pose proof (proj1 (proj2 (IdNormalization.id_normalization_spec _ _) (conj Integer Positive))) as Ne.
    unfold ConfigTask.canonical_bytes, ConfigNumber.token_bytes, ConfigId.canonical. rewrite Zlength_map.
    match type of Ne with ?xs <> nil => destruct xs; [contradiction|rewrite Zlength_cons;list_solve] end.
  - exists d. split; [reflexivity|]. split; [congruence|change (0 < 1);lia].
Qed.

Theorem main_layout_ready p call run conf records c start finish n sid actors tasks ids head text table m :
  ProgramLink.linked = Some p -> launched p call run conf records c start finish n sid actors tasks ids ->
  input_separation p (config_addr c) tasks (collector_errno c) -> row_origin c sid conf actors tasks head text table m ->
  batch_layout p tasks (shared_addr c) text table (errno_addr c) m.
Proof.
  intros Link Launch Apart (jm & Frame & Live & Full & Extend & Distinct & _ & _ & Text & Table & Fresh).
  destruct (private_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as (_ & _ & Err & _ & Align).
  assert (Cell : (errno_bytes (errno_addr c) (errno_offset c) * TT)%logic (m_phi jm)).
  { rewrite <- ProductionFormatInputs.room. eapply WritevMemory.use_derives; [|exact Frame].
    unfold ProductionMainHeader.main_frame,caller_post. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Old : Mem.valid_block (m_dry jm) (errno_addr c)).
  { eapply Mem.perm_valid_block. exact (proj1 (errno_bytes_access jm _ _ _ Align Cell) (Ptrofs.unsigned (errno_offset c)) ltac:(cbn;lia)). }
  destruct (Fresh _ Live) as [X Y]. split; [congruence|]. split; [congruence|]. split; [exact Distinct|].
  split; [exact (not_eq_sym (proj1 (Fresh _ Old)))|]. split; [exact Err|].
  split; [now apply Extend|]. split; [exact Text|]. split; [exact Table|]. split; [exact Full|].
  intros addr key Source. destruct (parsed_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Apart Source) as (id & -> & Ne & Size).
  assert (Ready : (ProductionMainHeader.main_frame c sid conf actors tasks * emp)%logic (m_phi jm))
    by (eapply WritevMemory.use_derives; [|exact Frame];cancel).
  destruct (proj2 (main_format_inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Launch Ready) _ _ Source) as (_ & _ & Load).
  assert (Valid : Mem.valid_block (m_dry jm) id).
  { eapply Mem.perm_valid_block. exact (Mem.loadbytes_range_perm _ _ _ _ _ Load 0 ltac:(unfold ConfigLibc.cstring_size;rewrite Ptrofs.unsigned_zero;lia)). }
  destruct (Fresh _ Valid) as [U V]. exists id. exact (conj eq_refl (conj U (conj V (conj Ne (conj (Extend _ Valid) Size))))).
Qed.
