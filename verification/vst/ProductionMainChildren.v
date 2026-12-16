From SemFlow Require Import StartupWrites.
From SemFlow Require Import ProductionReportImage.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProcessSleep ProductionExecution ProductionRootKernel
  ProductionSingleRoot ProductionMainInitialize ProductionStartupFrame ProductionTraceStorage ProductionStaticReserve.
From SemFlow Require ClightStackInit MainInput ProductionSignalSetup ConfigActors ConfigHeapCalls ConfigLibc ConfigNumber ConfigOwned ConfigTask InitialMemoryFrame
  ProcessProjectionLifecycle ProductionBackingFrame ProductionBackingStep ProductionConfigStorage ProductionProjection SharedProjection.
From SemFlow Require ConfigInit ConfigReadPrefix ConfigReadState ConfigWords Input MainClose MainIpcReturn
  MainMapRequest MainReapFinish MainSharedInit ProcessMutex ProcessWritev ProductionComposition ProductionDiagnostics
  ProductionMainMap ProductionMainOutput ProductionMainRead ProductionMainSignal ProductionReaderClose
  ProductionReaderLine ProductionReaderStart ProgramLink Protocol SharedInit WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Capture the caller before mmap. Later stores may point at the shared
   block. The pointer stored in the fresh SETALL union stays private. *)
Definition mapped_inputs program b cfg tasks ep m := exists before,
  ProductionPublicText.public_inputs program cfg tasks ep before /\ MainMapOwnership.mapped_frame b before m /\
  (forall a ofs, ep = Vptr a ofs -> a <> b).

Definition initial_mapping_image b s :=
  let region := ProductionProjection.zero_view b SharedInit.shared_size in
  exists g ready, g b = Some (b, 0) /\ (forall x, x <> b -> g x = None) /\
    mapping (host_of s) = Some region /\
    SharedProjection.running_views_project (fun _ => g) (host_of s) region b ready /\
    ProductionBackingFrame.running_backing (host_of s) b SharedInit.shared_size.

Definition children_resources rb cfg b cap sid (R : mpred) :=
  (MainClose.run_args Tsh (Vptr rb Ptrofs.zero) (Vptr b Ptrofs.zero) sid *
    (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) *
      (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) * R)))%logic.

Definition workload_resources cfg conf actors tasks :=
  let p := Vptr cfg Ptrofs.zero in
  (MainClose.counts_at Tsh p (Input.pa_count conf) (Input.pb_count conf) (Input.ca_count conf) (Input.cb_count conf) *
    (ConfigActors.actor_table actors p * (ConfigInit.vacant_actors (Zlength actors) p *
      (ConfigTask.task_table tasks p * (ConfigTask.task_texts tasks *
        (ProductionConfigStorage.initial_config_padding cfg * ConfigOwned.heap_ids (ConfigTask.known_allocations tasks)))))))%logic.

(* The two remaining stack slots are dormant after startup. Their addresses
   stay tied to the caller environment throughout the worker phase. *)
Definition main_aux b le := (EX action : block, EX info : block,
  !! (PTree.get _action le = Some (action, ProductionSignalSetup.action_type) /\
      PTree.get _input_info le = Some (info, MainInput.t_stat) /\
      ClightStackInit.stack_blocks_disjoint le /\ action <> b /\ info <> b) &&
    (memory_block Tsh 152 (Vptr action Ptrofs.zero) * memory_block Tsh 128 (Vptr info Ptrofs.zero)))%logic.
Definition main_env k := match call_cont k with Kcall _ _ le _ _ => le | _ => empty_env end.

Local Lemma aux_fresh jm b a n (R : mpred) : 0 < n -> ~ Mem.valid_block (m_dry jm) b ->
  (memory_block Tsh n (Vptr a Ptrofs.zero) * R)%logic (m_phi jm) -> a <> b.
Proof.
  intros Pos Fresh (cell & rest & J & Data & _) ->. apply Fresh. eapply Mem.perm_valid_block.
  exact (InitialMemoryFrame.full_memory_block_range_perm jm cell b Ptrofs.zero n (ex_intro _ rest J)
    ltac:(lia) Data 0 ltac:(rewrite Ptrofs.unsigned_zero; lia)).
Qed.

(* Bind the kernel events to this execution and to the initial permits of
   the parsed workload. The identifier is chosen by the observed semget. *)
Definition main_layout (le : env) := forall id,
  option_map (@snd block type) (PTree.get id le) = PTree.get id ProductionMainRead.main_types.

Definition startup call run finish := exists mapped created configured b sid sems,
  (mapped < created < configured)%nat /\ (configured < finish)%nat /\
  ProductionMainOutput.output_phase_ledger (acquired_resources (at_state run mapped)) /\
  action_at run mapped = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) /\
  action_at run created = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
  action_at run configured = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreConfigured sems))) /\
  root_moves call run (S mapped) created /\ root_moves call run (S created) configured /\
  root_moves call run (S configured) finish.

(* The same mapping reply feeds both normal execution and error handling. *)
Definition mapped_operands points program call conf records run :=
  exists (finish : nat) (ep : val) (le : env) (te regs : temp_env) (fd : int)
    (cfg action : block) (before original : mem) (parsed : juicy_mem) (ready : mem)
    (errno : int)
    (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (b : block) (local : Host),
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let ids := ConfigReadState.phase_ids phase in
    let gv := ProductionReaderBindings.parser_globals program in
    single_root_with_writer ProductionMainOutput.output_phase_ledger (Some (ProcessWritev.output_file (root_pid call) fd []))
      call ep (MainMapRequest.waiting_for_mmap (Kseq ProductionMainRead.main_tail Kstop) le regs ready) (at_state run finish) /\
    PTree.get MainClight._config le = Some (cfg, MainInput.t_config) /\
    PTree.get MainClight._action le = Some (action, ProductionSignalSetup.action_type) /\
    ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original /\
    ClightStackInit.stack_blocks_disjoint le /\
    ProductionMainRead.main_cleanup_initialized le te original /\
    (forall b ofs, ep = Vptr b ofs -> Mem.valid_block before b) /\
    PTree.get MainClight._output_fd regs = Some (Vint fd) /\ PTree.get MainClight._result regs = Some (Vint Int.one) /\
    aliased_paths call = false /\ sigchld_configured (at_state run finish) = true /\
    disk_input (at_state run finish) = input_image call /\ disk_output (at_state run finish) = Some [] /\
    input_stream (libc (at_state run finish)) = None /\ semaphore_set (host_of (at_state run finish)) = None /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd) /\
    allocations (libc (at_state run finish)) = ids /\ ConfigHeapCalls.heap_matches ids parsed /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    Mem.unchanged_on (ProductionMainMap.startup_untouched action ep) (m_dry parsed) ready /\
    (forall b ofs k, PMap.get b (Mem.mem_access ready) ofs k = PMap.get b (Mem.mem_access (m_dry parsed)) ofs k) /\
    ProductionPublicText.public_inputs program cfg tasks ep ready /\
    mapping_report program call run ep le ready /\
    (ConfigOwned.heap_ids ids * (fold_right_sepcon (ProductionReaderLine.reader_result_cells (Vptr cfg Ptrofs.zero) gv phase None) *
      (ConfigNumber.errno_at ep errno * (ProductionTraceStorage.trace_storage ep * (ProductionConfigStorage.initial_config_padding cfg *
        (ProductionReaderStart.main_caller_storage (globalenv program) le original * TT))))))%logic (m_phi parsed) /\
    let op := ProcessAction (root_pid call) (Mapped b SharedInit.shared_size) in
    action_at run finish = Some (KernelEvent op) /\
    clight_production_fragment (host_of (at_state run finish)) (root_pid call) (Mapped b SharedInit.shared_size) local /\
    at_state run (S finish) = project_kernel (linux points) (at_state run finish) op
      (timed_host local (monotonic_now (runtime (at_state run finish))) (pending_sleeps (runtime (at_state run finish)))).

Definition protected_caller b le cfg reaped conf actors tasks eb eo :=
  (MainReapFinish.reaped_flag reaped false * (main_aux b le * workload_resources cfg conf actors tasks *
    (reserved_trace b (Vptr eb eo) * (errno_bytes eb eo * TT))))%logic.

Definition semget_entry program call conf records run :=
  let cap := Input.capacity conf in
  let k := Kseq ProductionMainRead.main_tail Kstop in
  exists mapped waiting ep le regs fd rb cfg reaped b view mid at_call actors tasks eb eo values arg before,
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let cont := MainIpcEntry.create_cont k le regs b cap in
    let protected := protected_caller b le cfg reaped conf actors tasks eb eo in
    ProductionMainOutput.output_phase_ledger (acquired_resources (at_state run mapped)) /\
    action_at run mapped = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) /\
    initial_mapping_image b (at_state run (S mapped)) /\
    root_moves call run (S mapped) waiting /\ (S mapped <= waiting)%nat /\
    attached_root call mid (at_state run waiting) /\
    root_alone call ep (IpcCreateEntry.waiting_for_semget cont values arg cap (m_dry at_call)) mid /\
    mapping mid = Some view /\ shared_block view = b /\ semaphore_set mid = None /\
    import_shared (Some view) (m_dry at_call) = Some (m_dry at_call) /\
    values <> shared_block view /\ arg <> shared_block view /\
    rb <> shared_block view /\ PTree.get _run le = Some (rb, MainClose.t_run) /\
    PTree.get _config le = Some (cfg, MainClose.t_config) /\ PTree.get _all_reaped le = Some (reaped, tbool) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ main_layout le) /\
    aliased_paths call = false /\ sigchld_configured (at_state run waiting) = true /\
    disk_input (at_state run waiting) = input_image call /\ disk_output (at_state run waiting) = Some [] /\
    active_output (at_state run waiting) = Some (ProcessWritev.output_file (root_pid call) fd []) /\
    output_handle (at_state run waiting) = Some (output_descriptor (root_pid call) fd) /\
    allocations (libc (at_state run waiting)) = ConfigReadState.phase_ids phase /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    cfg <> b /\ (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    ProductionBackingStep.mapped_pool mid b SharedInit.shared_size /\ ScalarImage.scalar_image (m_dry at_call) b /\
    ProductionPublicText.public_inputs program cfg tasks ep before /\ MainMapOwnership.mapped_frame b before (m_dry at_call) /\
    report_frame program call run ep b before [rb;b] /\
    writes_only [rb;b] before (m_dry at_call) /\
    ~ Mem.valid_block before values /\ ~ Mem.valid_block before arg /\ reaped <> b /\
    (IpcCreateEntry.stack_cells values arg * (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) *
      (MainClose.run_args Tsh (Vptr rb Ptrofs.zero) (Vptr b Ptrofs.zero) Int.mone *
        (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * protected))))%logic (m_phi at_call).

Theorem mapped_operands_reach_semget points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  mapped_operands points program call conf records run -> semget_entry program call conf records run.
Proof.
  intros Linked Exec Fair Valid (mapped & ep & le & te & regs & fd & cfg & action & before & original & parsed & memory &
    errno & actors & tasks & b & local & AtMap & Config & Action & Stack & Disjoint & Cleanup & ErrOld & Fd & Result &
    Different & Signal & In & Out & Closed & NoSet & Handle & Ids & Heap & Prefix & Kept & Access & Inputs & Report & Owned & Event & Move & Project).
  set (cap := Input.capacity conf) in *.
  set (k := Kseq ProductionMainRead.main_tail Kstop) in *.
  assert (Frame : (ConfigInit.capacity_field (Vptr cfg Ptrofs.zero) (Vint (Int.repr cap)) *
    (ProductionReaderStart.main_caller_storage (globalenv program) le original * TT))%logic (m_phi parsed)).
  { assert (Room : (TT * TT)%logic = (TT : mpred))
      by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned].
    cbn [ProductionReaderLine.reader_result_cells ConfigReadState.phase_cells ConfigReadState.config_cells
      ConfigReadState.phase_capacity app fold_right_sepcon].
    unfold cap, ConfigTask.vord. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (ProductionMainInitialize.initializer_operands_from_parser program le te before original parsed memory cfg
    action ep cap TT Linked Disjoint Stack Cleanup Config Action ErrOld
    ltac:(eapply Mem.unchanged_on_implies; [exact Kept|]; intros peer pos [Other Outside] _;
      split; [congruence|intros ofs Eq; contradiction (Outside ofs Eq)]) Frame)
    as (rb & reaped & Run & Reaped & Separate & RunBytes & CfgBytes & Semid & Capacity).
  destruct (Stack _input_info MainInput.t_stat eq_refl) as (info & Info & _).
  assert (SeparateAction : forall ofs, ep <> Vptr action ofs).
  { destruct (Stack _action ProductionSignalSetup.action_type eq_refl) as (a & At & FreshAction & _).
    rewrite Action in At. injection At as <-. intros ofs Ptr. exact (FreshAction (ErrOld _ _ Ptr)). }
  destruct (caller_startup_slices program le original action rb reaped info Linked Action Run Reaped Info) as (tail & Slices).
  assert (FlagLoad : Mem.load Mbool original reaped 0 = Some (Vint Int.zero)).
  { eapply (ProductionMainRead.main_cleanup_initial_load _ _ _ Cleanup (_all_reaped, 0, Mbool));
      [simpl; auto|exact Reaped]. }
  set (flag := MainReapFinish.reaped_flag reaped false).
  set (work := (workload_resources cfg conf actors tasks * trace_storage ep)%logic).
  set (args := MainClose.run_args Tsh (Vptr rb Ptrofs.zero) Vundef Int.mone).
  set (capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero)).
  assert (Preserve : ((ConfigNumber.errno_at ep errno * InitialMemoryFrame.dry_slice original Tsh (action, 0) 152) *
    (InitialMemoryFrame.dry_slice original Tsh (rb, 0) 16 * (InitialMemoryFrame.dry_slice original Tsh (reaped, 0) 1 *
      (capacity * (work * (InitialMemoryFrame.dry_slice original Tsh (info,0) 128 * TT))))))%logic (m_phi parsed)).
  {
    assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned].
    unfold ConfigReadState.phase_ids.
    cbn [ProductionReaderLine.reader_result_cells ConfigReadState.phase_cells ConfigReadState.config_cells
      ConfigReadState.phase_capacity ConfigReadState.phase_counts ConfigReadState.phase_actors ConfigReadState.phase_tasks
      ConfigReadState.phase_ids app fold_right_sepcon].
    unfold work, workload_resources, capacity, cap, ConfigTask.vord. rewrite Slices, parsed_capacity_for_main, parsed_counts_for_main.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (startup_preserves_resources _ _ _ _ _ _ _ SeparateAction Kept Access Preserve)
    as (jm & eb & eo & Dry & Level & Ghost & ErrPtr & Align & Saved). subst memory.
  assert (FlagValid : Mem.valid_block (m_dry jm) reaped).
  { destruct Saved as (part & rest & J & (piece & back & K & _ & (cell & extra & L & Slice & _)) & _).
    destruct (sepalg.join_assoc (sepalg.join_comm K) J) as (r & _ & Whole).
    destruct (sepalg.join_assoc L Whole) as (other & _ & Join).
    eapply Mem.perm_valid_block. exact (proj1 (InitialMemoryFrame.full_dry_slice_agrees original jm cell reaped 0 1
      (ex_intro _ other Join) Slice) 0 ltac:(lia)). }
  set (aux := (memory_block Tsh 152 (Vptr action Ptrofs.zero) * memory_block Tsh 128 (Vptr info Ptrofs.zero))%logic).
  set (keep := (flag * (work * (aux * (errno_bytes eb eo * TT))))%logic).
  assert (Init : (args * (capacity * keep))%logic (m_phi jm)).
  { assert (SemidBefore : Mem.load Mint32 original rb 8 = Some (Vint Int.mone)).
    { eapply (ProductionMainRead.main_cleanup_initial_load _ _ _ Cleanup (_run, 8, Mint32));
        [simpl; auto|exact Run]. }
    destruct Saved as (part & rest & J & (piece & other & Join & Slice & Rest) & Top).
    assert (Both : ((args * (flag * (capacity * (work * (memory_block Tsh 128 (Vptr info Ptrofs.zero) * TT))))) *
      (errno_bytes eb eo * (memory_block Tsh 152 (Vptr action Ptrofs.zero) * TT)))%logic (m_phi jm)).
    { exists part, rest. split; [exact J|]. split; [|exact Top]. exists piece, other.
      split; [exact Join|]. split; [exact (ProductionMainInitialize.uninitialized_run_from_memory _ _ _ SemidBefore Slice)|].
      destruct Rest as (cell & back & JF & Bytes & Own). exists cell, back.
      split; [exact JF|]. split; [exact (caller_flag_cell _ _ _ FlagLoad Bytes)|].
      destruct Own as (x & y & J1 & Cap & z & w & J2 & Work & h & t & J3 & InfoCell & Top').
      exists x,y. split; [exact J1|]. split; [exact Cap|]. exists z,w. split; [exact J2|]. split; [exact Work|].
      exists h,t. split; [exact J3|]. split; [|exact Top'].
      eapply InitialMemoryFrame.dry_slice_memory_block; [apply readable_share_top|lia|vm_compute; reflexivity|exact InfoCell]. }
    assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    unfold keep, aux. rewrite <- Room.
    eapply WritevMemory.use_derives; [|exact Both]. cancel. }
  pose proof (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup) as Layout.
  assert (Buffer : PTree.get _buffer_init le = None) by (eapply ProductionMainSignal.main_global_slot; [exact Layout|reflexivity]).
  assert (Create : PTree.get _ipc_create le = None) by (eapply ProductionMainSignal.main_global_slot; [exact Layout|reflexivity]).
  assert (Children : PTree.get MainIpcReturn.children_sym le = None)
    by (eapply ProductionMainSignal.main_global_slot; [exact Layout|reflexivity]).
  pose proof (proj1 (Input.valid_input_bounds _ _ _ Valid)) as Bounds.
  assert (Image : initial_mapping_image b (at_state run (S mapped)) /\
    ProductionBackingStep.mapped_pool local b SharedInit.shared_size).
  { assert (Host : host_of (at_state run (S mapped)) = local).
    { rewrite Project. unfold host_of. cbn [project_kernel runtime merge_runtime timed_process_host].
      rewrite (root_not_detached _ _ _ _ AtMap). now destruct local. }
    assert (Alone : forall who p st, PTree.get who (processes (host_of (at_state run mapped))) = Some p ->
      life p = Running st -> who = root_pid call).
    { intros who p st Found Live. rewrite (root_processes _ _ _ _ AtMap), PTree.gsspec in Found.
      destruct (peq who (root_pid call)); [assumption|now rewrite PTree.gempty in Found]. }
    unfold initial_mapping_image. rewrite Host.
    destruct (ProductionProjection.mapping_starts_at_source _ _ _ _ _ Move Alone) as (g & ready & Base & Rest & Map & Pool).
    pose proof (ProductionBackingFrame.mapped_backing _ _ _ _ _ Move Alone) as Full.
    split; [exists g, ready; exact (conj Base (conj Rest (conj Map (conj Pool Full))))|].
    split; [|exact Full]. exists (shared_bytes (ProductionProjection.zero_view b SharedInit.shared_size)).
    split; [exact Map|]. cbn [ProductionProjection.zero_view shared_bytes].
    rewrite repeat_length, Z2Nat.id; [reflexivity|change (0 <= 18328); lia]. }
  destruct Image as (Image & Initial).
  assert (Fresh : ~ Mem.valid_block (m_dry jm) b).
  { destruct (ProcessProjectionLifecycle.production_mapping_transition _ _ _ _ _ Move)
      as (_ & who & st & alloc & after & cont & Found & Live & Alloc & _).
    rewrite (root_processes _ _ _ _ AtMap), PTree.gss in Found. injection Found as <-.
    cbn [life] in Live. injection Live as <-. exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc). }
  assert (PrivateCfg : cfg <> b).
  { intros ->. apply Fresh. eapply Mem.perm_valid_block. exact (CfgBytes 0 ltac:(lia)). }
  destruct Heap as (_ & Live & Unique).
  assert (PrivateIds : forall a, List.In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b).
  { intros a Member Eq. apply Fresh. rewrite <- Eq. eapply Mem.valid_block_unchanged_on; [exact Kept|].
    exact (proj1 (Forall_forall _ _) Live a Member). }
  assert (PrivateErr : eb <> b).
  { intros ->. apply Fresh. eapply Mem.perm_valid_block.
    assert (Bytes : (errno_bytes b eo * (args * (capacity * (flag * (work * (aux * TT))))))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Init]. unfold keep. cancel. }
    exact (proj1 (errno_bytes_access _ _ _ _ Align Bytes) (Ptrofs.unsigned eo) ltac:(cbn; lia)). }
  assert (WithAux : (main_aux b le * (args * (capacity * (flag * (work * (errno_bytes eb eo * TT))))))%logic (m_phi jm)).
  { set (R := (args * (capacity * (flag * (work * (errno_bytes eb eo * TT)))))%logic).
    assert (Both : (aux * R)%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Init]. unfold R,keep. cancel. }
    assert (ActionFresh : action <> b).
    { apply (aux_fresh jm b action 152 (memory_block Tsh 128 (Vptr info Ptrofs.zero) * R)%logic ltac:(lia) Fresh).
      eapply WritevMemory.use_derives; [|exact Both]. unfold aux. cancel. }
    assert (InfoFresh : info <> b).
    { apply (aux_fresh jm b info 128 (memory_block Tsh 152 (Vptr action Ptrofs.zero) * R)%logic ltac:(lia) Fresh).
      eapply WritevMemory.use_derives; [|exact Both]. unfold aux. cancel. }
    destruct Both as (x & y & J & Slots & Rest). exists x,y. split; [exact J|]. split; [|exact Rest].
    exists action,info. exact (conj (conj Action (conj Info (conj Disjoint (conj ActionFresh InfoFresh)))) Slots). }
  set (protected := (flag * (main_aux b le * workload_resources cfg conf actors tasks *
    (reserved_trace b (Vptr eb eo) * (errno_bytes eb eo * TT))))%logic).
  assert (Safe : (args * (capacity * protected))%logic (m_phi jm)).
  { assert (Stored : (trace_storage ep * (args * (capacity * (flag * (main_aux b le * workload_resources cfg conf actors tasks *
      (errno_bytes eb eo * TT))))))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact WithAux]. unfold work. cancel. }
    rewrite ErrPtr in Stored. pose proof (reserve_trace _ _ _ _ _ Linked Fresh Stored) as Framed.
    eapply WritevMemory.use_derives; [|exact Framed]. unfold protected. cancel. }
  destruct (fair_mapped_reaches_semget _ _ points program call run mapped ep k le regs rb cfg b cap jm protected local
    Linked Exec Fair AtMap Closed Event Move Project Run Config Buffer Create Bounds
    NoSet Safe) as (waiting & mid & at_call & values & arg & view & InitSteps & Later & Attached & Alone &
      Resources & ToGet & Map & Block & Empty & Sync & RunPrivate & ValuesPrivate & ArgPrivate & Scalar & Publish & Writes & FreshValues & FreshArg & Setup).
  exists mapped, waiting, ep, le, regs, fd, rb, cfg, reaped, b, view, mid, at_call, actors, tasks, eb, eo, values, arg, (m_dry jm).
  cbn zeta. refine (conj (root_input_ledger _ _ _ _ AtMap) (conj Event (conj Image (conj InitSteps (conj Later
    (conj Attached (conj Alone (conj Map (conj Block (conj Empty (conj Sync (conj ValuesPrivate (conj ArgPrivate
    (conj RunPrivate (conj Run (conj Config (conj Reaped (conj Fd (conj (conj Result Layout) (conj Different _)))))))))))))))))))).
  destruct Resources as (Writer2 & In2 & Out2 & Lib2 & _ & Handle2 & Signal2 & _).
  rewrite Writer2, In2, Out2, Lib2, Handle2, Signal2, Project.
  refine (conj Signal (conj In (conj Out (conj (ProductionSingleRoot.root_active_output _ _ _ _ AtMap)
    (conj Handle (conj Ids (conj Prefix (conj PrivateCfg (conj PrivateIds (conj Unique (conj ErrPtr (conj PrivateErr
      (conj Align (conj (ToGet Initial) (conj Scalar (conj Inputs (conj Publish (conj (Report _ _ Run Fresh) (conj Writes (conj FreshValues (conj FreshArg (conj _ Setup)))))))))))))))))))))).
  intro Same. apply Fresh. now rewrite <- Same.
Qed.

Definition children_entry program call conf records run :=
  let cap := Input.capacity conf in
  let sems := Protocol.permits (Input.input_initial conf records) in
  let k := Kseq ProductionMainRead.main_tail Kstop in
  exists mapped created configured finish ep le regs fd rb cfg reaped b sid view w ready actors tasks eb eo,
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    startup call run finish /\ (mapped < created < configured)%nat /\ (configured < finish)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) /\
    initial_mapping_image b (at_state run (S mapped)) /\
    action_at run created = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreConfigured sems))) /\
    attached_root call w (at_state run finish) /\
    root_alone call ep (MainIpcReturn.main_waits_for_children k le regs rb cfg reaped b cap sid (m_dry ready)) w /\
    mapping w = Some view /\ shared_block view = b /\ semaphore_set w = Some (sid, sems) /\
    ProcessMutex.mutex_refines w sid None /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    rb <> shared_block view /\ PTree.get _run le = Some (rb, MainClose.t_run) /\
    PTree.get _config le = Some (cfg, MainClose.t_config) /\ PTree.get _all_reaped le = Some (reaped, tbool) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ main_layout le) /\
    aliased_paths call = false /\ sigchld_configured (at_state run finish) = true /\
    disk_input (at_state run finish) = input_image call /\ disk_output (at_state run finish) = Some [] /\
    active_output (at_state run finish) = Some (ProcessWritev.output_file (root_pid call) fd []) /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd) /\
    allocations (libc (at_state run finish)) = ConfigReadState.phase_ids phase /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    cfg <> b /\ (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    ProductionBackingStep.mapped_pool w b SharedInit.shared_size /\ ScalarImage.scalar_image (m_dry ready) b /\
    mapped_inputs program b cfg tasks ep (m_dry ready) /\ report_frame program call run ep b (m_dry ready) [] /\
    reaped <> b /\ children_resources rb cfg b cap sid
      (MainReapFinish.reaped_flag reaped false * (main_aux b le * workload_resources cfg conf actors tasks * (reserved_trace b (Vptr eb eo) * (errno_bytes eb eo * TT))))%logic (m_phi ready).

Definition initialization_failure points program call conf records run :=
  let cap := Input.capacity conf in
  let k := Kseq ProductionMainRead.main_tail Kstop in
  exists mapped waiting ep le regs fd rb cfg reaped b view actors tasks eb eo values arg,
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let cont := MainIpcEntry.create_cont k le regs b cap in
    let protected := protected_caller b le cfg reaped conf actors tasks eb eo in
    ProductionMainOutput.output_phase_ledger (acquired_resources (at_state run mapped)) /\
    action_at run mapped = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) /\
    root_moves call run (S mapped) waiting /\ (S mapped <= waiting)%nat /\
    shared_block view = b /\ values <> shared_block view /\ arg <> shared_block view /\
    rb <> shared_block view /\ PTree.get _run le = Some (rb, MainClose.t_run) /\
    PTree.get _config le = Some (cfg, MainClose.t_config) /\ PTree.get _all_reaped le = Some (reaped, tbool) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ main_layout le) /\
    aliased_paths call = false /\ sigchld_configured (at_state run waiting) = true /\
    disk_input (at_state run waiting) = input_image call /\ disk_output (at_state run waiting) = Some [] /\
    active_output (at_state run waiting) = Some (ProcessWritev.output_file (root_pid call) fd []) /\
    output_handle (at_state run waiting) = Some (output_descriptor (root_pid call) fd) /\
    allocations (libc (at_state run waiting)) = ConfigReadState.phase_ids phase /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    cfg <> b /\ (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    reaped <> b /\
    creation_denied points program call run waiting ep cont values arg cap view
      (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) *
        (MainClose.run_args Tsh (Vptr rb Ptrofs.zero) (Vptr b Ptrofs.zero) Int.mone *
          (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * protected)))%logic.

Theorem semget_entry_outcome points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  semget_entry program call conf records run ->
  initialization_failure points program call conf records run \/ children_entry program call conf records run.
Proof.
  intros Linked Exec Fair Valid Start. destruct Start
    as (mapped & waiting & ep & le & regs & fd & rb & cfg & reaped & b & view & mid & at_call & actors & tasks & eb & eo & values & arg & before &
      Ledger & Event & Image & InitSteps & Later & Attached & Alone & Map & Block & Empty & Sync & ValuesPrivate & ArgPrivate & RunPrivate &
      Run & Config & Reaped & Fd & (Result & Layout) & Different & Signal & In & Out & Writer & Handle & Ids & Prefix & PrivateCfg & PrivateIds &
      Unique & ErrPtr & PrivateErr & Align & Pool & Scalar & Inputs & Publish & Report & Writes & FreshValues & FreshArg & FlagPrivate & Setup).
  set (cap := Input.capacity conf) in *.
  set (k := Kseq ProductionMainRead.main_tail Kstop) in *.
  set (protected := protected_caller b le cfg reaped conf actors tasks eb eo) in *.
  assert (Children : PTree.get MainIpcReturn.children_sym le = None)
    by (eapply ProductionMainSignal.main_global_slot; [exact Layout|reflexivity]).
  pose proof (proj1 (Input.valid_input_bounds _ _ _ Valid)) as Bounds.
  destruct (fair_ipc_create_outcome points program call run waiting ep k le regs rb cfg reaped b cap mid
    values arg view at_call protected (Input.plans_for conf Protocol.A records) (Input.plans_for conf Protocol.B records)
    (Z.to_nat (Input.ca_count conf)) (Z.to_nat (Input.cb_count conf)) Linked Exec Fair Attached
    Alone Run Config Reaped Children Bounds Map Block Empty Sync RunPrivate ValuesPrivate ArgPrivate Setup)
    as [Denied|(created & configured & finish & sid & w & ready & GetSteps & SetSteps & TailSteps & GetLater & End & Get & SetEvent & Here & AtChildren &
      FinalMap & Sem & Lock & Refresh & ToChildren & KeepImage & SetImage & IpcWrites & Ready & In3 & Out3 & Lib3 & Handle3 & Writer3 & Signal3)].
  { left. exists mapped, waiting, ep, le, regs, fd, rb, cfg, reaped, b, view, actors, tasks, eb, eo, values, arg.
    cbn zeta. refine (conj Ledger (conj Event (conj InitSteps (conj Later (conj Block (conj ValuesPrivate (conj ArgPrivate
      (conj RunPrivate (conj Run (conj Config (conj Reaped (conj Fd (conj (conj Result Layout) (conj Different _)))))))))))))).
    exact (conj Signal (conj In (conj Out (conj Writer (conj Handle (conj Ids (conj Prefix (conj PrivateCfg (conj PrivateIds
      (conj Unique (conj ErrPtr (conj PrivateErr (conj Align (conj FlagPrivate Denied)))))))))))))). }
  right.
  exists mapped, created, configured, finish, ep, le, regs, fd, rb, cfg, reaped, b, sid, view, w, ready, actors, tasks, eb, eo.
  cbn zeta. split.
  { unfold startup. do 6 eexists. split; [|split; [|refine (conj Ledger (conj Event (conj Get (conj SetEvent (conj _ (conj SetSteps TailSteps))))))]].
    - lia.
    - lia.
    - intros i Time. destruct (Nat.lt_ge_cases i waiting); [apply InitSteps|apply GetSteps]; lia. }
  split; [lia|]. split; [lia|].
  split; [exact Event|]. split; [exact Image|]. refine (conj Get (conj SetEvent (conj Here (conj AtChildren (conj FinalMap (conj Block
    (conj Sem (conj Lock (conj Refresh (conj RunPrivate (conj Run (conj Config (conj Reaped
    (conj Fd (conj (conj Result Layout) (conj Different _)))))))))))))))).
  rewrite Writer3, In3, Out3, Lib3, Handle3, Signal3.
  refine (conj Signal (conj In (conj Out (conj Writer (conj Handle (conj Ids
    (conj Prefix (conj PrivateCfg (conj PrivateIds (conj Unique (conj ErrPtr (conj PrivateErr
      (conj Align (conj (ToChildren Pool) (conj (KeepImage Scalar) (conj _ (conj _ (conj FlagPrivate Ready)))))))))))))))))).
  2: { eapply forward_report; [exact Report| |intros a V N; split; [exact N|simpl;tauto]].
       eapply writes_fresh; [exact Writes|exact IpcWrites|].
       intros a V N [E|[E|[E|[]]]].
       - apply N. now left.
       - subst a. contradiction.
       - subst a. contradiction. }
  exists before. split; [exact Inputs|]. split; [|intros a ofs Eq; congruence]. intros d Selected a Before.
  apply SetImage; [intros ->; exact (FreshArg (proj1 Before))|now apply Publish].
Qed.

Theorem fair_valid_input_calls_run_children points program call conf records run :
  let ext := linux points in
  let cap := Input.capacity conf in
  let sems := Protocol.permits (Input.input_initial conf records) in
  let k := Kseq ProductionMainRead.main_tail Kstop in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  exists mapped created configured finish ep le regs fd rb cfg reaped b sid view w ready actors tasks eb eo,
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    startup call run finish /\ (mapped < created < configured)%nat /\ (configured < finish)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) /\
    initial_mapping_image b (at_state run (S mapped)) /\
    action_at run created = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreConfigured sems))) /\
    attached_root call w (at_state run finish) /\
    root_alone call ep (MainIpcReturn.main_waits_for_children k le regs rb cfg reaped b cap sid (m_dry ready)) w /\
    mapping w = Some view /\ shared_block view = b /\ semaphore_set w = Some (sid, sems) /\
    ProcessMutex.mutex_refines w sid None /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    rb <> shared_block view /\ PTree.get _run le = Some (rb, MainClose.t_run) /\
    PTree.get _config le = Some (cfg, MainClose.t_config) /\ PTree.get _all_reaped le = Some (reaped, tbool) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ main_layout le) /\
    aliased_paths call = false /\ sigchld_configured (at_state run finish) = true /\
    disk_input (at_state run finish) = input_image call /\ disk_output (at_state run finish) = Some [] /\
    active_output (at_state run finish) = Some (ProcessWritev.output_file (root_pid call) fd []) /\
    output_handle (at_state run finish) = Some (output_descriptor (root_pid call) fd) /\
    allocations (libc (at_state run finish)) = ConfigReadState.phase_ids phase /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    cfg <> b /\ (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    ProductionBackingStep.mapped_pool w b SharedInit.shared_size /\ ScalarImage.scalar_image (m_dry ready) b /\
    mapped_inputs program b cfg tasks ep (m_dry ready) /\ report_frame program call run ep b (m_dry ready) [] /\
    reaped <> b /\ children_resources rb cfg b cap sid
      (MainReapFinish.reaped_flag reaped false * (main_aux b le * workload_resources cfg conf actors tasks * (reserved_trace b (Vptr eb eo) * (errno_bytes eb eo * TT))))%logic (m_phi ready).
Proof.
  cbn zeta. intros Linked Exec Allowed Valid Healthy.
  destruct (ProductionMainMap.fair_valid_input_requests_mmap points program call conf records run Exec Allowed Valid Healthy)
    as (request & ep & le & te & regs & fd & cfg & action & before & original & parsed & memory & file & log & errno &
      actors & tasks & wb & label & fmt & close_label & Root & Config & Action & Stack & Disjoint & Cleanup & ErrOld &
      Fd & Result & Different & Signal & In & Out & Closed & NoSet & Handle & Ids & Heap & Prefix & Kept & Access & Inputs & Owned).
  destruct (ProductionMainMap.fair_mmap_reply_maps_shared _ _ points program call run ep (Kseq ProductionMainRead.main_tail Kstop) le regs memory request
    Linked Exec Allowed Healthy Root Closed) as (mapped & b & local & _ & AtMap & Resources & Event & Move & Project).
  destruct Resources as (In1 & Out1 & Lib1 & _ & Handle1 & Signal1 & Set1 & _).
  assert (Operands : mapped_operands points program call conf records run).
  { exists mapped, ep, le, te, regs, fd, cfg, action, before, original, parsed, memory, errno, actors, tasks, b, local.
    cbn zeta. rewrite Signal1, In1, Out1, Lib1, Set1, Handle1.
    refine (conj AtMap (conj Config (conj Action (conj Stack (conj Disjoint (conj Cleanup (conj ErrOld (conj Fd
      (conj Result (conj Different (conj Signal (conj In (conj Out (conj Closed (conj NoSet (conj Handle (conj Ids
        (conj Heap (conj Prefix (conj Kept (conj Access (conj Inputs (conj _ (conj _ (conj Event (conj Move Project)))))))))))))))))))))))))).
    { intros rb base Run Fresh Failed. exact (False_rect _ (Healthy Failed)). }
    assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _). rewrite <- Room.
    eapply WritevMemory.use_derives; [|exact Owned].
    unfold ProductionReaderClose.caller_after_close_resources, ProductionReaderClose.caller_config_frame.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  clear - Linked Exec Allowed Valid Healthy Operands.
  destruct (semget_entry_outcome _ _ _ _ _ _ Linked Exec (proj1 Allowed) Valid
    (mapped_operands_reach_semget _ _ _ _ _ _ Linked Exec (proj1 Allowed) Valid Operands)) as [Failed|Done]; [|exact Done].
  destruct Failed as (mapped & waiting & ep & le & regs & fd & rb & cfg & reaped & b & view & actors & tasks & eb & eo & values & arg & Rest).
  cbn zeta in Rest. repeat match type of Rest with _ /\ _ => destruct Rest as [_ Rest] end.
  exact (False_rect _ (Healthy (creation_denied_fault _ _ _ _ _ _ _ _ _ _ _ _ Rest))).
Qed.
