From Coq Require Import Arith Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionRootKernel IpcRemoveReturn
  ProductionStartupFrame ProductionAttachedErrno ProductionCreateReturn.
From SemFlow Require ConfigNumberEntry ConfigOwned IpcCreateReturn IpcCreateScheduled IpcFailureReturn
  ProcessLinuxFile ProcessPrivateStore ProductionDiagnostics ProductionSoloPath ProductionWaitFrame ProgramLink WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation slots v a := (ConfigOwned.owned (IpcCreateReturn.stack_slots v a)).

(* The saved register, rather than the possibly modified errno cell, supplies
   the SETALL error after both successful and failed cleanup. *)
Theorem fair_restore_and_release points program call run eb eo n w st k values arg cap sid err r jm view F :
  let te := removed_temps cap sid (Vptr eb eo) err r in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> attached_root call w (at_state run n) ->
  root_alone call (Vptr eb eo) st w -> mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  eb <> shared_block view -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  values <> shared_block view -> arg <> shared_block view ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) st
    (Callstate ConfigNumberEntry.number_errno_external nil (restore_cont k values arg te) (m_dry jm)) ->
  (errno_bytes eb eo * (slots values arg * F))%logic (m_phi jm) ->
  error_return call run (Vptr eb eo) n k view (semaphore_set w) (errno_bytes eb eo * F)%logic.
Proof.
  intros te Link Exec Fair At Alone Map Sync Private Align V A Path Frame.
  destruct (fair_attached_errno _ _ _ _ _ _ _ _ _ _ Link Exec Fair At Alone ltac:(rewrite Map; exact Sync) Path)
    as (i & mid & Pre & Later & Here & Only & R1 & M1 & S1 & _).
  destruct (Mem.valid_access_store _ _ _ _ (Vint err) (errno_bytes_access _ _ _ _ Align Frame)) as [out Store].
  destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Frame Store) as (ready & Dry & Kept). subst out.
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Private Store) as Fresh.
  pose proof (restore_saved_errno (globalenv program) k values arg cap sid eb eo err r _ _ _ Sync Fresh Store) as Steps.
  rewrite <- Map, <- M1 in Steps.
  destruct (ProductionSoloPath.fair_solo_path _ _ _ _ _ _ _ _ _ Link Exec Fair Here Only Steps)
    as (j & after & Post & Le & End & Final & R2 & M2 & S2 & _).
  assert (Stack : (slots values arg * (errno_bytes eb eo * F))%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact Kept]. cancel. }
  assert (Load : Mem.load Mint32 (m_dry ready) eb (Ptrofs.unsigned eo) = Some (Vint err)).
  { rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity. }
  destruct (fair_create_stack_release points program call run eb eo j after _ (Kseq IpcCreateScheduled.return_semid k)
    (restored_temps te (Vptr eb eo)) ready values arg view err F Link Exec Fair End Final ltac:(now rewrite M2,M1)
    Fresh V A (Relation_Operators.rt1n_refl _ _ _) Load Stack)
    as (t & last & returned & T & Done & Last & M & Sem & Refreshed & Owned & Read & R3 & Tail).
  exists t,last,returned. split; [lia|]. refine (conj Done (conj Last (conj M (conj _ (conj Refreshed (conj Owned (conj Read (conj _ _)))))))).
  - now rewrite Sem,S2,S1.
  - exact (ProductionRootKernel.attached_trans _ _ _ R1 (ProductionRootKernel.attached_trans _ _ _ R2 R3)).
  - intros l Bounds. destruct (lt_dec l i); [apply Pre; lia|]. destruct (lt_dec l j); [apply Post|apply Tail]; lia.
Qed.
