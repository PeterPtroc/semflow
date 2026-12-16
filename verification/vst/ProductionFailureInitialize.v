From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCreateFailure ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionTraceStorage ProductionCreateWarning ProductionStartupLedger
  ProductionDeniedStartup ProductionUnmap ProductionFailureInput ProductionFailureCreate.
From SemFlow Require ConfigReadPrefix ConfigReadState ConfigOwned Input MainBufferEntry MainClose MainIpcEntry
  MainIpcReturn MainMmap MainReapFinish MainSharedInit MainTraceInit ProcessWritev ProductionComposition
  ProductionDescriptor ProductionDiagnostics ProductionMainRead ProgramLink SharedInit.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainMmap.linked_main.
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition unused_pool b le cfg reaped conf actors tasks :=
  (MainSharedInit.initialized_shared (Input.capacity conf) (ptr b) *
    (MainSharedInit.capacity_at (Input.capacity conf) (ptr cfg) *
      (MainReapFinish.reaped_flag reaped false * (main_aux b le * workload_resources cfg conf actors tasks * TT))))%logic.

Definition initialization_cleanup call conf records run :=
  exists j w view jm le ts rb cfg reaped eb eo fd actors tasks,
    let b := shared_block view in let ep := Vptr eb eo in let s := at_state run j in
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    attached_root call w s /\ root_alone call ep (State code (Sgoto _cleanup) denied_tail le ts (m_dry jm)) w /\
    mapping w = Some view /\ (cleanup_available run -> semaphore_set w = None) /\
    import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\ mapped_length view = SharedInit.shared_size /\
    no_children (acquired_resources s) /\ aliased_paths call = false /\
    active_output s = Some (ProcessWritev.output_file (root_pid call) fd []) /\ disk_output s = Some [] /\
    output_handle s = Some (output_descriptor (root_pid call) fd) /\ fd <> Int.mone /\
    allocations (libc s) = ConfigReadState.phase_ids phase /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    main_layout le /\ PTree.get _run le = Some (rb,MainClose.t_run) /\ PTree.get _config le = Some (cfg,MainClose.t_config) /\
    PTree.get _all_reaped le = Some (reaped,tbool) /\ PTree.get _output_fd ts = Some (Vint fd) /\
    PTree.get _result ts = Some (Vint Int.one) /\ rb <> b /\ cfg <> b /\ reaped <> b /\ eb <> b /\
    (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    warning_frame view rb eb eo (unused_pool b le cfg reaped conf actors tasks) (m_phi jm).

Theorem initialization_reaches_cleanup points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> initialization_failure points program call conf records run ->
  initialization_cleanup call conf records run.
Proof.
  intros Link Exec Fair (mapped & waiting & ep & le & regs & fd & rb & cfg & reaped & b & view & actors & tasks & eb & eo & values & arg &
    Ledger & Event & Init & Le & Block & V & A & RunPrivate & Run & Config & Flag & Fd & (Result & Layout) & Distinct & Signal &
    Input & Output & Writer & Handle & Ids & Prefix & Cfg & PrivateIds & Unique & Err & Private & Align & Reaped & Denied).
  subst ep b. set (b := shared_block view) in *. set (cap := Input.capacity conf) in *.
  set (F := unused_pool b le cfg reaped conf actors tasks).
  assert (FrameOrder : VST.msl.seplog.derives
    (MainSharedInit.initialized_shared cap (ptr b) * (MainClose.run_args Tsh (ptr rb) (ptr b) Int.mone *
      (MainSharedInit.capacity_at cap (ptr cfg) * protected_caller b le cfg reaped conf actors tasks eb eo)))%logic
    (warning_frame view rb eb eo F)).
  { unfold warning_frame,F,unused_pool,protected_caller,b,cap. cancel. }
  destruct (denied_startup_returns points program call run mapped waiting eb eo (MainIpcEntry.create_cont outer le regs b cap)
    values arg cap view b _ (MainClose.run_args Tsh (ptr rb) (ptr b) Int.mone * F)%logic
    Link Exec Fair Ledger Event Init Le Private Align V A FrameOrder Denied)
    as (n & before & raw & Later & At & Alone & Map & Clear & Sync & Frame & (old & Load) & Empty & Len & _ & Out & W & H & I).
  destruct (fair_creation_warning points program call run n before view rb eb eo le regs cap raw old F Link Exec Fair
    At Alone Map Sync RunPrivate Private Run Layout Load Align Frame)
    as (j & after & ready & End & Here & Goto & View & Sem & Import & Owned & (Active & _ & Out2 & _ & Heap & Log & Desc & _)).
  exists j,after,view,ready,le,(denied_regs le regs b cap),rb,cfg,reaped,eb,eo,fd,actors,tasks. cbn zeta.
  rewrite Log, Out2, Out, Active, W, Desc, H, Heap, I.
  refine (conj Here (conj Goto (conj View (conj (fun Available => eq_trans Sem (Clear Available))
    (conj Import (conj Len (conj Empty (conj Distinct (conj Writer (conj Output (conj Handle (conj _ (conj Ids (conj Prefix
      (conj Unique (conj PrivateIds (conj Layout (conj Run (conj Config (conj Flag (conj _ (conj _ (conj RunPrivate
        (conj Cfg (conj Reaped (conj Private (conj Align Owned))))))))))))))))))))))))))).
  - exact (ProductionDescriptor.open_descriptor_not_minus_one _ _ _ _ _ _ _ Exec Handle).
  - cbv beta iota delta [denied_regs MainIpcReturn.returned_temps MainIpcEntry.create_cont MainTraceInit.trace_init_temps MainBufferEntry.captured_init_temps MainMmap.tested_temp MainMmap.saved_temp]. rewrite !PTree.gso by discriminate. exact Fd.
  - cbv beta iota delta [denied_regs MainIpcReturn.returned_temps MainIpcEntry.create_cont MainTraceInit.trace_init_temps MainBufferEntry.captured_init_temps MainMmap.tested_temp MainMmap.saved_temp]. rewrite !PTree.gso by discriminate. exact Result.
Qed.

Theorem failures_after_initialization points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    ProductionComposition.valid_invocation call conf records ->
    initialization_cleanup call conf records run -> failure_result program (linux points) call run) ->
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    children_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intros Cleanup Children. apply failures_after_ipc_choice; [|exact Children].
  intros p call conf records run Link Exec Allowed Valid Denied.
  exact (Cleanup _ _ _ _ _ Link Exec Allowed Valid
    (initialization_reaches_cleanup _ _ _ _ _ _ Link Exec (proj1 Allowed) Denied)).
Qed.
