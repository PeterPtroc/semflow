From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCleanupTrace ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionCleanupUnmap ProductionCleanupWarning ProductionAbortTrace
  ProductionFirstAbort ProductionInitializeClosed ProductionEmptyHeader ProductionTraceWarning ProductionFailureChildren
  ProductionFailureInput ProductionFailureFork ProductionFirstFork.
From SemFlow Require ConfigHeap ConfigOwned Input MainClose MainMapOwnership MainSharedInit MainWait ProductionComposition
  ProductionDescriptor ProductionDiagnostics ProductionMainRead ProductionMainStack ProgramLink SharedInit WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).

Lemma release_initial_pool jm b eb eo cap F :
  cleanup_owned b eb eo (MainSharedInit.initialized_shared cap (ptr b) * F)%logic (m_phi jm) ->
  exists freed, Mem.free (m_dry jm) b 0 SharedInit.shared_size = Some (m_dry freed) /\
    cleanup_owned b eb eo F (m_phi freed).
Proof.
  intro Own. set (a := ConfigOwned.id_allocation b SharedInit.shared_size).
  assert (Release : (ConfigOwned.allocation_at a * cleanup_owned b eb eo F)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold cleanup_owned,MainSharedInit.initialized_shared.
    sep_apply (data_at_memory_block Tsh MainSharedInit.shared_type (MainSharedInit.initialized_shared_value cap) (ptr b)).
    change (sizeof MainSharedInit.shared_type) with SharedInit.shared_size.
    unfold a,ConfigOwned.allocation_at,ConfigOwned.id_pointer. cbn [ConfigOwned.id_size ConfigOwned.id_block]. cancel. }
  destruct (ConfigHeap.free_call_preserves_frame jm a [] _ Kstop ltac:(vm_compute;reflexivity) Release) as (out & Free & _ & Keep).
  exists (free_juicy_mem jm out _ _ _ Free). exact (conj Free Keep).
Qed.

Theorem empty_trace_safe points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> empty_trace call conf records run ->
  failure_result program (linux points) call run.
Proof.
  intros Link Exec Allowed (n & view & jm & le & te & rb & cfg & flag & eb & eo & sid & fd & actors & tasks & Site & Sync & Length &
    NoChild & Distinct & Removed & Handle & Ids & Prefix & Unique & PrivateIds & Layout & Run & Config & Flag & Fd & Status &
    Rb & Cfg & Reaped & Private & Align & Frame).
  pose proof (proj1 Allowed) as Fair. set (b := shared_block view) in *.
  set (F := failure_cells b le rb cfg flag sid true conf actors tasks).
  pose proof (ProductionDescriptor.open_descriptor_not_minus_one _ _ _ _ _ _ _ Exec Handle) as Valid.
  destruct (empty_write points program call run _ view eb eo fd (cleanup_trace_cont outer le te b) jm (Input.capacity conf) F n
    Link Exec Allowed Distinct I Private Align Sync Frame Site) as (i & after & out & v & Return & Imported & Cells & Reply).
  assert (Read : forall j, abort_cells b le rb cfg flag eb eo sid conf actors tasks true (m_phi j) ->
    Mem.load Mptr (m_dry j) rb 0 = Some (ptr b)).
  { intros j Own. eapply (MainMapOwnership.load_mapped_reply j rb b sid TT).
    rewrite <- ProductionMainStack.room. eapply WritevMemory.use_derives; [|exact Own].
    unfold abort_cells,cleanup_owned,failure_cells. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (fair_failed_trace _ _ _ _ _ view eb eo le te rb fd out after _ v i Link Exec Fair Layout Status Run Fd Private
    Align Length Imported Cells Read Return Reply)
    as (h & ready & regs & Root & Alone & View & Import & Kept & Result & Descriptor & Alloc & Ledger & H & Sem).
  destruct (release_initial_pool ready b eb eo (Input.capacity conf) F Kept) as (freed & Free & Preserved).
  assert (Own : cleanup_owned b eb eo F (m_phi ready)).
  { unfold F, failure_cells. rewrite <- ProductionMainStack.room. eapply WritevMemory.use_derives; [|exact Kept].
    fold b. unfold cleanup_owned,F,failure_cells. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (fair_cleanup_unmap _ _ _ _ view eb eo le regs fd ready freed F h Link Exec Fair Layout Descriptor Valid Result
    (eq_trans H Handle) Private Align Import Length Own Free Preserved Root Alone View)
    as (j & region & final & ts & _ & Region & Detached & End & Final & Keep & Error & Closed & NoFd & D & L & S).
  apply (childless_destroy_safe points program call conf records run j Link Exec Fair); [|rewrite L,Ledger; exact NoChild|exact Distinct].
  exists region,final,le,ts,(Vptr eb eo),b,rb,cfg,flag,sid,true,actors,tasks. cbn zeta.
  split; [exact End|]. split; [exact Final|]. split.
  - intros z Eq. destruct Region as [->| ->]; [discriminate Eq|injection Eq as <-;reflexivity].
  - split; [intro Good; rewrite S,Sem; exact (conj (Detached Good) (Removed Good))|].
    rewrite D,Alloc. refine (conj Closed (conj NoFd (conj Ids (conj Prefix (conj Unique (conj PrivateIds
      (conj Layout (conj Run (conj Config (conj Flag (conj Error (conj Rb (conj Cfg (conj Reaped _)))))))))))))).
    fold F. unfold F,failure_cells in *. rewrite <- ProductionMainStack.room.
    eapply WritevMemory.use_derives; [|exact Keep]. unfold cleanup_owned. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Theorem failures_after_first_spawn points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    first_spawn program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intro Concurrent. apply failures_after_first_fork; [exact Concurrent|].
  intros p call conf records run Link Exec Allowed Return.
  exact (empty_trace_safe _ _ _ _ _ _ Link Exec Allowed (empty_return_trace _ _ _ _ _ _ Link Exec (proj1 Allowed) Return)).
Qed.
