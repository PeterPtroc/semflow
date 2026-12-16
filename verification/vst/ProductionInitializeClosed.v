From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainUnusedCleanup ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionCleanupRoot ProductionCleanupReport ProductionCleanupUnmap
  ProductionMapClose ProductionCleanupWarning ProductionCleanupTail ProductionStartupLedger ProductionUnusedUnmap
  ProductionWriteSite ProductionFailureInitialize ProductionCreateWarning.
From SemFlow Require ConfigReadPrefix ConfigReadState ConfigOwned Input MainClose MainCreateFailure MainMmap MainReapFinish
  MainSharedInit MainWait ProductionDiagnostics ProductionMainStack ProductionSoloIO ProgramLink WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition failure_cells b le rb cfg flag sid yes conf actors tasks :=
  (MainClose.run_args Tsh (ptr rb) (ptr b) sid *
    (MainSharedInit.capacity_at (Input.capacity conf) (ptr cfg) *
      (MainReapFinish.reaped_flag flag yes * (main_aux b le * workload_resources cfg conf actors tasks * TT))))%logic.

Definition destroy_entry call conf records run n :=
  exists region jm le te ep b rb cfg flag sid yes actors tasks,
    let s := at_state run n in let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    cleanup_root call ep region (ready_destroy le te (m_dry jm)) s /\
    import_shared region (m_dry jm) = Some (m_dry jm) /\ (forall v, region = Some v -> shared_block v = b) /\
    (cleanup_available run -> region = None /\ semaphore_set (host_of s) = None) /\
    active_output s = None /\ output_handle s = None /\ allocations (libc s) = ConfigReadState.phase_ids phase /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    main_layout le /\ PTree.get _run le = Some (rb,MainClose.t_run) /\ PTree.get _config le = Some (cfg,MainClose.t_config) /\
    PTree.get _all_reaped le = Some (flag,tbool) /\ failed_result te /\ rb <> b /\ cfg <> b /\ flag <> b /\
    failure_cells b le rb cfg flag sid yes conf actors tasks (m_phi jm).

Theorem initialization_closed points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> initialization_cleanup call conf records run ->
  exists n, destroy_entry call conf records run n /\ no_children (acquired_resources (at_state run n)) /\ aliased_paths call = false.
Proof.
  intros Link Exec Fair (j & w & view & jm & le & ts & rb & cfg & flag & eb & eo & fd & actors & tasks & At & Only & Map &
    Removed & Sync & Length & NoChild & Distinct & Active & Disk & Handle & Valid & Ids & Prefix & Unique & PrivateIds &
    Layout & Run & Config & Flag & Fd & Result & Rb & Cfg & Reaped & Private & Align & Frame).
  pose proof (attached_host _ _ _ At) as Host. subst w. set (b := shared_block view) in *.
  set (ep := Vptr eb eo) in *. set (s := at_state run j) in *.
  assert (Site : write_site call s view ep fd [] (State MainMmap.linked_main (Sgoto _cleanup) MainCreateFailure.denied_tail le ts (m_dry jm)) s).
  { constructor; [exact At|exact Only|exact Map|]. unfold ProductionSoloIO.written_frame. split; [exact Active|]. split; [exact Disk|]. repeat split. }
  destruct (unused_cells jm view rb eb eo le cfg flag conf actors tasks Frame) as (Semid & Load & Shared & freed & Free & Kept).
  destruct (fair_unused_unmap_request _ _ _ _ _ _ _ _ _ _ _ _ _ j Link Exec Fair Layout Run Flag Semid Load Shared Length Sync Site)
    as (i & I & [Root Alone View (_ & _ & _ & Lib & Ledger & H & _ & Sem & _)]).
  set (F := failure_cells b le rb cfg flag Int.mone false conf actors tasks).
  assert (Own : cleanup_owned b eb eo F (m_phi jm)).
  { unfold F, failure_cells. rewrite <- ProductionMainStack.room. eapply WritevMemory.use_derives; [|exact Frame].
    unfold warning_frame,cleanup_owned,unused_pool,b. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Out : PTree.get _output_fd (unused_regs ts b) = Some (Vint fd)).
  { unfold unused_regs. repeat rewrite PTree.gso by discriminate. exact Fd. }
  assert (Status : failed_result (unused_regs ts b)).
  { unfold failed_result,unused_regs. repeat rewrite PTree.gso by discriminate. exact Result. }
  destruct (fair_cleanup_unmap _ _ _ _ view eb eo le _ fd jm freed F i Link Exec Fair Layout Out Valid Status
    (eq_trans H Handle) Private Align Sync Length Own Free Kept Root Alone View)
    as (n & region & ready & regs & N & Region & Detached & End & Import & Keep & Error & Closed & NoFd & D & L & S).
  exists n. split; [|rewrite L,Ledger;exact (conj NoChild Distinct)].
  exists region,ready,le,regs,ep,b,rb,cfg,flag,Int.mone,false,actors,tasks. cbn zeta.
  split; [exact End|]. split; [exact Import|]. split.
  - intros v Eq. destruct Region as [->| ->]; [discriminate Eq|injection Eq as <-;reflexivity].
  - split; [intro Good; rewrite S,Sem; exact (conj (Detached Good) (Removed Good))|].
    rewrite D,Lib. refine (conj Closed (conj NoFd (conj Ids (conj Prefix (conj Unique (conj PrivateIds
      (conj Layout (conj Run (conj Config (conj Flag (conj Error (conj Rb (conj Cfg (conj Reaped _)))))))))))))).
    fold F. unfold F,failure_cells in *. rewrite <- ProductionMainStack.room.
    eapply WritevMemory.use_derives; [|exact Keep]. unfold cleanup_owned. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.
