From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps res_predicates.
From compcert Require Import Clight Memory Values.
From SemFlow Require Import InitialMemoryFrame ProcessCore ProductionTraceStorage WorkerSpawnResources.
From SemFlow Require ProgramLink SharedImportJuicy.
Local Transparent mpred Nveric Sveric.

Lemma reserve_trace program ep jm F b : ProgramLink.linked = Some program ->
  ~ Mem.valid_block (m_dry jm) b -> (trace_storage ep * F)%logic (m_phi jm) ->
  (reserved_trace b ep * F)%logic (m_phi jm).
Proof.
  intros Linked Fresh Own. pose proof (storage_image _ _ _ _ Linked Own) as [_ Image].
  destruct Own as (cell & frame & Join & Cells & Rest). exists cell,frame. split; [exact Join|]. split; [|exact Rest].
  split; [|exact Cells]. intros p Link id Listed Eq. assert (p = program) as -> by congruence.
  apply Fresh. rewrite <- Eq. exact (proj1 (proj2 (Image _ Listed))).
Qed.

Lemma reserved_private b ep bytes : private_assertion (Some (shared_view b bytes)) (reserved_trace b ep).
Proof.
  intros w (Apart & program & globals & m & cell & (Link & _) & Cells).
  specialize (Apart _ Link). cut (private_assertion (Some (shared_view b bytes)) (trace_cells program m)); [intros H; now apply H|].
  clear - Apart. unfold trace_apart in Apart. unfold trace_cells,trace_slices. revert Apart.
  generalize trace_ids as ids. induction ids as [|id tail IH]; intros Apart.
  - intros w Own loc _. change (emp w) in Own. rewrite emp_no in Own. apply Own.
  - cbn [map fold_right_sepcon]. apply sepcon_private.
    + intros w Own loc Inside. unfold slice_predicate, dry_slice in Own. specialize (Own loc).
      rewrite jam_false in Own; [exact Own|]. destruct loc as [a z]. intros [First _]. apply Inside. intros [Second _].
      apply (Apart id (or_introl eq_refl)). cbn [trace_slice slice_start shared_block fst] in First,Second. congruence.
    + apply IH. intros i Listed. apply Apart. now right.
Qed.
