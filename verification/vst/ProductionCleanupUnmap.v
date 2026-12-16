From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainUnusedCleanup ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionCleanupRoot ProductionCleanupReport ProductionUnmapChoice
  ProductionMapClose ProductionUnmapPath ProductionUnmap ProductionCleanupWarning ProductionCleanupTail.
From SemFlow Require ProductionDiagnostics ProgramLink SharedInit.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Theorem fair_cleanup_unmap points program call run view eb eo le te fd jm freed F n :
  let b := shared_block view in let ep := Vptr eb eo in let s := at_state run n in
  let st := munmap_request view unmap_size (unmap_reply le te b) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le ->
  PTree.get _output_fd te = Some (Vint fd) -> fd <> Int.mone -> failed_result te ->
  output_handle s = Some (output_descriptor (root_pid call) fd) ->
  eb <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> mapped_length view = SharedInit.shared_size ->
  cleanup_owned b eb eo F (m_phi jm) -> Mem.free (m_dry jm) b 0 SharedInit.shared_size = Some (m_dry freed) ->
  cleanup_owned b eb eo F (m_phi freed) -> attached_root call (host_of s) s ->
  root_alone call ep st (host_of s) -> mapping (host_of s) = Some view ->
  exists j region ready regs, (n < j)%nat /\ (region = None \/ region = Some view) /\ (cleanup_available run -> region = None) /\
    cleanup_root call ep region (ready_destroy le regs (m_dry ready)) (at_state run j) /\
    import_shared region (m_dry ready) = Some (m_dry ready) /\ cleanup_owned b eb eo F (m_phi ready) /\
    failed_result regs /\ closed_frame s (at_state run j).
Proof.
  intros b ep s st Link Exec Fair Layout Fd Valid Result Handle Private Align Sync Length Own Free Kept Root Alone Map.
  assert (Size : Int64.unsigned unmap_size = mapped_length view) by (rewrite Length;vm_compute;reflexivity).
  assert (Pos : (0 < mapped_length view)%Z) by (rewrite Length;vm_compute;reflexivity).
  rewrite <- Length in Free.
  destruct (fair_unmap_choice _ _ _ _ _ _ _ _ _ n _ Exec Fair Size Pos Free Root Alone Map)
    as (t & T & First & Choice).
  set (u := at_state run (S t)) in *.
  assert (Reply : exists region mid v, (region = None \/ region = Some view) /\ (cleanup_available run -> region = None) /\
    cleanup_root call ep region (Returnstate (Vint v) (unmap_reply le te b) (m_dry mid)) u /\
    import_shared region (m_dry mid) = Some (m_dry mid) /\ cleanup_owned b eb eo F (m_phi mid) /\ cleanup_reply v mid eb eo).
  { destruct Choice as [Ok|(Bad & [_ Call Idle Mode Closed] & View & err & out & Store & Only)].
    - exists None,freed,Int.zero. exact (conj (or_introl eq_refl) (conj (fun _ => eq_refl) (conj Ok
        (conj eq_refl (conj Kept (or_introl eq_refl)))))).
    - set (p := process None ep (Running st)).
      assert (Priv : region_private (Some view) eb) by (intros v Eq;injection Eq as <-;exact Private).
      pose proof (region_errno_sync p eb eo _ (Some err) _ _ eq_refl Priv Sync Store) as Import.
      destruct (region_errno_frame p eb eo jm (Some err) out _ eq_refl Own Store) as (mid & Eq & After). subst out.
      exists (Some view),mid,Int.mone. split; [right;reflexivity|]. split; [intro Good;contradiction|].
      split; [exact (conj Call (conj Only (conj View (conj Idle (conj Mode Closed)))))|].
      split; [exact Import|]. split; [exact After|]. right. split; [reflexivity|]. exists (Int.repr err).
      change (Mem.store Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) (int_arg err) = Some (m_dry mid)) in Store.
      rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity. }
  destruct Reply as (region & mid & v & Regions & Detached & Here & Import & After & Response).
  assert (Priv : region_private region eb).
  { intros r Eq. destruct Regions as [->| ->]; [discriminate Eq|injection Eq as <-;exact Private]. }
  destruct (fair_finish_unmap _ _ _ _ _ _ _ _ _ _ _ _ mid F (S t) Link Exec Fair Layout Fd Valid Priv Align Import After Here
    Response (fun _ => Result)) as (i & next & ts & I & Site & View & Frame & Status & Second).
  destruct (cleanup_join _ _ _ (cleanup_control _ _ First) Second) as ((_ & _ & _ & _ & Ids & Ledger & H & _) & Sem).
  destruct (fair_finish_close _ _ _ _ _ _ _ _ _ _ _ next F i Link Exec Fair Layout (eq_trans H Handle) Priv Align View Frame Site Status)
    as (j & ready & regs & J & End & Final & Keep & Error & Active & Closed & D & L & S).
  exists j,region,ready,regs. split; [lia|]. refine (conj Regions (conj Detached (conj End (conj Final (conj Keep (conj Error _)))))).
  exact (conj Active (conj Closed (conj (eq_trans D Ids) (conj (eq_trans L Ledger) (eq_trans S Sem))))).
Qed.
