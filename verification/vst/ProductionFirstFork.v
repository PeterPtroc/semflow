From SemFlow Require Import ProductionReportImage.
From Coq Require Import Lia List ZArith Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainForkSchedule ProcessCore ProcessSequential ProcessSleep
  ProductionExecution ProductionMainChildren ProductionRootKernel ProductionStartupFrame.
From SemFlow Require ProductionBackingStep ProductionTimedFrame.
From SemFlow Require ConfigActors ConfigInit ConfigOwned ConfigReadPrefix ConfigReadState ConfigTask ConfigWords InitialMemoryFrame Input
  MainChildCounts MainChildEntry MainClose MainIpcReturn MainReapFinish MainSharedInit MainWait MmapGuard ProcessLinuxFile
  ProcessMutex ProductionComposition ProductionDiagnostics ProductionMainInitialize ProductionSingleRoot
  ProductionMainRead ProgramLink Protocol SharedInit WritevMemory.

Import ListNotations.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma parsed_actor_extent call conf records actors tasks :
  ProductionComposition.valid_invocation call conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call))
    (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  Zlength actors = Input.pa_count conf + Input.pb_count conf + Input.ca_count conf + Input.cb_count conf /\
  4 <= Zlength actors <= 32.
Proof.
  intros Valid (_ & _ & _ & Order & _).
  destruct (Input.valid_input_bounds _ _ _ Valid) as (_ & Pa & Pb & Ca & Cb & _).
  apply (f_equal (@Zlength Input.ActorKey)) in Order. rewrite !Zlength_map in Order.
  cbn [ConfigInit.configuration_counts ConfigInit.init_actors] in Order.
  rewrite !Zlength_app, Zlength_nil, !ConfigInit.group_actors_length in Order by lia. lia.
Qed.

Lemma initialized_shared_valid jm b cap R :
  (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) * R)%logic (m_phi jm) ->
  Mem.valid_block (m_dry jm) b.
Proof.
  intros (piece & frame & Joined & Pool & _).
  pose proof (@data_at_memory_block MainWait.CompSpecs Tsh MainClose.t_shared
    (MainSharedInit.initialized_shared_value cap) (Vptr b Ptrofs.zero)) as Storage.
  rewrite SeparationLogic.derives_eq in Storage. specialize (Storage piece Pool).
  pose proof (InitialMemoryFrame.full_memory_block_range_perm jm piece b Ptrofs.zero SharedInit.shared_size
    (ex_intro _ frame Joined) ltac:(vm_compute; discriminate) Storage) as Bytes.
  eapply Mem.perm_valid_block. apply (Bytes 0). vm_compute. now split.
Qed.

Definition spawn_args cfg conf := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero)
  (Input.pa_count conf) (Input.pb_count conf) (Input.ca_count conf) (Input.cb_count conf).
Definition first_test rb cfg reaped conf count := tested_temps
  (initialized_temps rb cfg reaped (Input.pa_count conf) (Input.pb_count conf)) count.
Definition first_fork_state k rb cfg reaped conf count children producers status m :=
  fork_callstate (Kseq reap_tail k) (MainChildEntry.child_env children producers status)
    (first_test rb cfg reaped conf count) m.
Definition spawn_stack children producers status conf :=
  (MainChildEntry.pid_table children MainChildEntry.empty_pids *
    (MainChildCounts.producers_at producers [MainClose.vint (Input.pa_count conf); MainClose.vint (Input.pb_count conf)] *
      MainChildEntry.child_status_uninit status))%logic.

Definition spawn_separation program cfg tasks children producers status := forall a,
  a = cfg \/ ProductionPublicText.dash_symbol program = Some a \/
  (exists e, In e tasks /\ a = ProductionReaderImage.text_block e) ->
  a <> children /\ a <> producers /\ a <> status.

Definition first_fork_images m b children producers status :=
  ScalarImage.scalar_image m b /\ ScalarImage.scalar_image m children /\
  ScalarImage.scalar_image m producers /\ ScalarImage.scalar_image m status.

Theorem fair_children_reach_first_fork points program call run n w ep k rb cfg reaped conf count jm view F :
  let source := Callstate (Ctypes.Internal MainIpcReturn.linked_run_children)
    (MainChildEntry.child_args rb cfg reaped) k (m_dry jm) in
  let actor := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> attached_root call w (at_state run n) ->
  root_alone call ep source w -> mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> 0 < count <= 32 ->
  (spawn_args cfg conf * (actor * F))%logic (m_phi jm) ->
  exists j waiting ready children producers status,
    root_moves call run n j /\ (n <= j)%nat /\ attached_root call waiting (at_state run j) /\
    root_alone call ep (first_fork_state k rb cfg reaped conf count children producers status (m_dry ready)) waiting /\
    attached_resources (at_state run n) (at_state run j) /\
    mapping waiting = Some view /\ semaphore_set waiting = semaphore_set w /\ adjustments waiting = adjustments w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\ children <> shared_block view /\
    producers <> shared_block view /\ status <> shared_block view /\
    (forall b n, ProductionBackingStep.mapped_pool w b n -> ProductionBackingStep.mapped_pool waiting b n) /\
    MainChildEntry.spawn_images (m_dry jm) (m_dry ready) children producers status /\
    (spawn_stack children producers status conf * (spawn_args cfg conf * (actor * F)))%logic (m_phi ready).
Proof.
  intros source actor Linked Exec Fair Here Alone Map Valid Sync Bounds Owned.
  set (pid := root_pid call). set (root := process None ep (Running source)).
  assert (Present : PTree.get pid (processes w) = Some root).
  { unfold root_alone in Alone. unfold pid. now rewrite Alone, PTree.gss. }
  destruct (run_children_initializes_spawn_loop program w pid root k jm rb cfg reaped view count
    (Input.pa_count conf) (Input.pb_count conf) (Input.ca_count conf) (Input.cb_count conf) F
    Linked Present eq_refl Map Valid Sync Owned) as (middle & ready & children & producers & status & Path & Found &
      Peers & M & Sem & Adj & Import & C & P & S & Images & Stack).
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (te := initialized_temps rb cfg reaped (Input.pa_count conf) (Input.pb_count conf)) in *.
  set (extra := (spawn_stack children producers status conf * (spawn_args cfg conf * F))%logic).
  assert (Frame : (actor * extra)%logic (m_phi ready)).
  { unfold extra, spawn_stack, spawn_args, actor. eapply WritevMemory.use_derives; [|exact Stack]. cancel. }
  pose proof (run_children_tests_spawn_loop program (Kseq reap_tail k) ve te ready cfg count 0 extra Linked
    ltac:(lia) (proj2 Bounds) eq_refl eq_refl eq_refl Frame) as Test.
  rewrite (proj2 (Z.ltb_lt 0 count) (proj1 Bounds)) in Test.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Test Import) as Guard.
  pose proof (ordinary_view_path_schedules _ pid _ _ Guard middle _ Found eq_refl M) as ToCall.
  set (waiting := install_view middle pid _ _) in ToCall.
  assert (Both : scheduled_c_steps (globalenv program) pid w waiting).
  { apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Path|exact ToCall]. }
  destruct (fair_attached_root_follows_c_steps points program call run ep source w waiting n Linked Exec Fair
    (stock_c_steps_are_linux_c_steps _ _ _ _ Both) Here Alone) as (j & st & Later & At & Only & Resources & Moves).
  exists j, waiting, ready, children, producers, status. split; [exact Moves|].
  refine (conj Later (conj At (conj (root_alone_at _ _ _ _ _ Only _) (conj Resources
    (conj eq_refl (conj Sem (conj Adj (conj Import (conj C (conj P (conj S _))))))))))).
  - apply PTree.gss.
  - split; [intros b len; exact (ProductionBackingStep.initialization_backing _ _ _ _ b len
      (stock_c_steps_are_linux_c_steps _ _ _ _ Both))|].
    split; [exact Images|]. unfold extra in Frame. eapply WritevMemory.use_derives; [|exact Frame]. cancel.
Qed.

(* The candidate below is only a witness of enabledness. The actual PID
   comes from inverting the schedule chosen in the observed execution. *)
Theorem fork_schedule_outcomes program w pid p k ve te archived m view event after :
  PTree.get pid (processes w) = Some p -> life p = Running (fork_callstate k ve te archived) ->
  mapping w = Some view -> import_shared (Some view) archived = Some m ->
  schedule MmapGuard.linux_step (globalenv program) w pid event after ->
  (exists err, event = ForkFailed err) \/ exists child, event = Forked child /\
    PTree.get child (processes w) = None /\ Z.pos child <= Int.max_signed /\
    after = successful_fork w pid p child k ve te m.
Proof.
  intros Present At Map Sync Move.
  assert (Stock : schedule clight_internal_step (globalenv program) w pid event after).
  { eapply linux_external_schedule_is_stock; [exact Present|rewrite At; reflexivity|exact Move]. }
  inversion Stock as [before changed who pr st imported op next region Found Live Imported Reduced Export]; subst.
  assert (pr = p) as -> by congruence. rewrite At in Live. injection Live as <-.
  rewrite Map in Imported. change (import_shared (Some view) archived = Some imported) in Imported.
  rewrite Sync in Imported. injection Imported as <-.
  unfold fork_callstate, fork_external in Reduced. cbn [with_mem] in Reduced.
  inversion Reduced; subst; cbn [local_c_state] in *; try contradiction.
  - cbn [reconcile after_fork mapping state_mem] in Export. rewrite Map in Export.
    rewrite (shared_snapshot_round_trip _ _ _ Sync) in Export. injection Export as <-.
    right. eexists. split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
    unfold successful_fork, update_life, replace_processes, after_fork. cbn [processes mapping semaphore_set adjustments].
    now rewrite Map.
  - left. eexists. reflexivity.
Qed.

Theorem fair_root_fork_choice points program call run n w ep k ve te m view :
  let source := fork_callstate k ve te m in
  let root := process None ep (Running source) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) -> root_alone call ep source w ->
  mapping w = Some view -> import_shared (Some view) m = Some m ->
  exists j op after,
    root_moves call run n j /\ (n <= j)%nat /\ attached_root call w (at_state run j) /\
    attached_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (KernelEvent (ProcessAction (root_pid call) op)) /\
    schedule MmapGuard.linux_step (globalenv program) w (root_pid call) op after /\
    attached_root call after (at_state run (S j)) /\
    at_state run (S j) = project_kernel (linux points) (at_state run j) (ProcessAction (root_pid call) op)
      (timed_host after (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))).
Proof.
  intros source root Linked Exec Fair Here Alone Map Sync.
  assert (Present : PTree.get (root_pid call) (processes w) = Some root).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  assert (Available : exists pid, PTree.get pid (processes w) = None /\ Z.pos pid <= Int.max_signed).
  { unfold root_alone in Alone. rewrite Alone. destruct (Pos.eq_dec 1 (root_pid call)) as [Equal|Other].
    - exists 2%positive. rewrite PTree.gso by congruence. rewrite PTree.gempty. split; [reflexivity|vm_compute; discriminate].
    - exists 1%positive. rewrite PTree.gso by exact Other. rewrite PTree.gempty. split; [reflexivity|vm_compute; discriminate]. }
  destruct Available as (pid & Unused & Fits).
  pose proof (spawn_fork_success_enabled (globalenv program) w (root_pid call) root pid k ve te m view
    Present eq_refl Map Sync Unused Fits) as Enabled.
  destruct (fair_attached_root_kernel_step points program call run w ep source _ _ n Linked Exec Fair Here Alone
    (MmapGuard.stock_schedule_is_linux_schedule _ _ _ _ _ Enabled))
    as (j & op & local & Later & At & Kept & Event & Actual & Project & Next & Moves).
  exists j,op,local. exact (conj Moves (conj Later (conj At (conj Kept (conj Event (conj Actual (conj Next Project))))))).
Qed.

Theorem fair_root_forks points program call run n w ep k ve te m view :
  let source := fork_callstate k ve te m in
  let root := process None ep (Running source) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  attached_root call w (at_state run n) -> root_alone call ep source w ->
  mapping w = Some view -> import_shared (Some view) m = Some m ->
  exists j child,
    let after := successful_fork w (root_pid call) root child k ve te m in
    root_moves call run n j /\ (n <= j)%nat /\ attached_root call w (at_state run j) /\
    attached_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))) /\
    child <> root_pid call /\ Z.pos child <= Int.max_signed /\
    schedule MmapGuard.linux_step (globalenv program) w (root_pid call) (Forked child) after /\
    attached_root call after (at_state run (S j)) /\
    at_state run (S j) = project_kernel (linux points) (at_state run j) (ProcessAction (root_pid call) (Forked child))
      (timed_host after (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))).
Proof.
  intros source root Linked Exec Fair Healthy Here Alone Map Sync.
  assert (Present : PTree.get (root_pid call) (processes w) = Some root).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  destruct (fair_root_fork_choice _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Here Alone Map Sync)
    as (j & op & local & Moves & Later & At & Kept & Event & Actual & Next & Project).
  destruct (fork_schedule_outcomes program w (root_pid call) root k ve te m m view op local Present eq_refl Map Sync Actual)
    as [(err & ->)|(child & -> & Fresh & Bound & ->)].
  - exfalso. apply Healthy. eexists _, _. exact (conj Event I).
  - assert (Other : child <> root_pid call) by (intro Eq; rewrite Eq in Fresh; congruence).
    exists j, child. cbn zeta. split; [exact Moves|]. exact (conj Later (conj At (conj Kept (conj Event
      (conj Other (conj Bound (conj Actual (conj Next Project)))))))).
Qed.

Definition first_fork_frame le rb cfg b conf sid actors tasks eb eo reaped :=
  children_resources rb cfg b (Input.capacity conf) sid (MainReapFinish.reaped_flag reaped false *
    (main_aux b le * workload_resources cfg conf actors tasks * (ProductionTraceStorage.reserved_trace b (Vptr eb eo) * (errno_bytes eb eo * TT))))%logic.

Definition first_spawn program call conf records run :=
  let cap := Input.capacity conf in
  let sems := Protocol.permits (Input.input_initial conf records) in
  let k := Kseq ProductionMainRead.main_tail Kstop in
  exists mapped created configured j child ep le regs fd rb cfg reaped b sid view w ready actors tasks children producers status eb eo,
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let count := Zlength actors in
    let cont := Kseq reap_tail (MainIpcReturn.children_cont k le regs b cap sid) in
    let ve := MainChildEntry.child_env children producers status in
    let te := first_test rb cfg reaped conf count in
    let source := fork_callstate cont ve te (m_dry ready) in
    let root := process None ep (Running source) in
    let after := successful_fork w (root_pid call) root child cont ve te (m_dry ready) in
    startup call run j /\ (mapped < created < configured)%nat /\ (configured < j)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) /\
    action_at run created = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreConfigured sems))) /\
    action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))) /\
    attached_root call w (at_state run j) /\ root_alone call ep source w /\ child <> root_pid call /\
    Z.pos child <= Int.max_signed /\ schedule MmapGuard.linux_step (globalenv program) w (root_pid call) (Forked child) after /\
    attached_root call after (at_state run (S j)) /\
    mapping w = Some view /\ shared_block view = b /\ semaphore_set w = Some (sid, sems) /\
    ProcessMutex.mutex_refines w sid None /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    rb <> shared_block view /\ cfg <> b /\ children <> shared_block view /\ status <> shared_block view /\
    (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    4 <= count <= 32 /\ ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      spawn_separation program cfg tasks children producers status) /\
    sigchld_configured (at_state run j) = true /\ disk_input (at_state run j) = input_image call /\
    disk_output (at_state run j) = Some [] /\ output_handle (at_state run j) = Some (output_descriptor (root_pid call) fd) /\
    allocations (libc (at_state run j)) = ConfigReadState.phase_ids phase /\
    (active_output (at_state run j) = Some (ProcessWritev.output_file (root_pid call) fd []) /\
      aliased_paths call = false /\ PTree.get _run le = Some (rb, MainClose.t_run) /\
      PTree.get _config le = Some (cfg, MainClose.t_config) /\ PTree.get _all_reaped le = Some (reaped, tbool)) /\
    producers <> shared_block view /\ ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    ProductionTimedFrame.attached_backing (at_state run j) b SharedInit.shared_size /\
    initial_mapping_image b (at_state run (S mapped)) /\ first_fork_images (m_dry ready) b children producers status /\
    mapped_inputs program b cfg tasks ep (m_dry ready) /\
    report_frame program call run ep b (m_dry ready) [children;producers;status] /\ reaped <> b /\
    (spawn_stack children producers status conf * first_fork_frame le rb cfg b conf sid actors tasks eb eo reaped)%logic (m_phi ready).

Definition first_fork_taken points program call conf records run op :=
  let cap := Input.capacity conf in
  let sems := Protocol.permits (Input.input_initial conf records) in
  let k := Kseq ProductionMainRead.main_tail Kstop in
  exists mapped created configured j after ep le regs fd rb cfg reaped b sid view w ready actors tasks children producers status eb eo,
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let count := Zlength actors in
    let cont := Kseq reap_tail (MainIpcReturn.children_cont k le regs b cap sid) in
    let ve := MainChildEntry.child_env children producers status in
    let te := first_test rb cfg reaped conf count in
    let source := fork_callstate cont ve te (m_dry ready) in
    let root := process None ep (Running source) in
    startup call run j /\ (mapped < created < configured)%nat /\ (configured < j)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction (root_pid call) (Mapped b SharedInit.shared_size))) /\
    action_at run created = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction (root_pid call) (SemaphoreConfigured sems))) /\
    action_at run j = Some (KernelEvent (ProcessAction (root_pid call) op)) /\
    attached_root call w (at_state run j) /\ root_alone call ep source w /\
    schedule MmapGuard.linux_step (globalenv program) w (root_pid call) op after /\
    attached_root call after (at_state run (S j)) /\
    at_state run (S j) = project_kernel (linux points) (at_state run j) (ProcessAction (root_pid call) op)
      (timed_host after (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))) /\
    mapping w = Some view /\ shared_block view = b /\ semaphore_set w = Some (sid, sems) /\
    ProcessMutex.mutex_refines w sid None /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    rb <> shared_block view /\ cfg <> b /\ children <> shared_block view /\ status <> shared_block view /\
    (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    4 <= count <= 32 /\ ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      spawn_separation program cfg tasks children producers status) /\
    sigchld_configured (at_state run j) = true /\ disk_input (at_state run j) = input_image call /\
    disk_output (at_state run j) = Some [] /\ output_handle (at_state run j) = Some (output_descriptor (root_pid call) fd) /\
    allocations (libc (at_state run j)) = ConfigReadState.phase_ids phase /\
    (active_output (at_state run j) = Some (ProcessWritev.output_file (root_pid call) fd []) /\
      aliased_paths call = false /\ PTree.get _run le = Some (rb, MainClose.t_run) /\
      PTree.get _config le = Some (cfg, MainClose.t_config) /\ PTree.get _all_reaped le = Some (reaped, tbool)) /\
    producers <> shared_block view /\ ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    ProductionTimedFrame.attached_backing (at_state run j) b SharedInit.shared_size /\
    initial_mapping_image b (at_state run (S mapped)) /\ first_fork_images (m_dry ready) b children producers status /\
    mapped_inputs program b cfg tasks ep (m_dry ready) /\
    report_frame program call run ep b (m_dry ready) [children;producers;status] /\ reaped <> b /\
    (spawn_stack children producers status conf * first_fork_frame le rb cfg b conf sid actors tasks eb eo reaped)%logic (m_phi ready).

Theorem children_first_fork points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  children_entry program call conf records run -> exists op, first_fork_taken points program call conf records run op.
Proof.
  cbn zeta. intros Linked Exec Allowed Valid Entry.
  destruct Entry
    as (mapped & created & configured & start & ep & le & regs & fd & rb & cfg & reaped & b & sid & view & initial & jm &
      actors & tasks & eb & eo & Startup & Order & Later & Mapped & Image & Created & Configured & At & Alone & Map & Block & Sem & Lock & Sync & Run &
      RunSlot & ConfigSlot & Reaped & Fd & Result & Different & Signal & Disk & Out & Writer & Handle & Ids & Prefix & Cfg & Private & Unique &
      ErrPtr & ErrPrivate & Align & Full & Scalar & Inputs & Report & Flag & Owned).
  set (count := Zlength actors).
  set (k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid).
  destruct (parsed_actor_extent _ _ _ _ _ Valid Prefix) as (Extent & Bounds).
  assert (Allocated : Mem.valid_block (m_dry jm) (shared_block view)).
  { rewrite Block. unfold children_resources in Owned.
    destruct Owned as (a & rest & J & Args & (c & r & K & Capacity & Pool)).
    destruct (sepalg.join_assoc (sepalg.join_comm K) (sepalg.join_comm J)) as (other & _ & Whole).
    destruct Pool as (pool & remaining & P & Init & More).
    destruct (sepalg.join_assoc P Whole) as (extra & _ & Join).
    apply (initialized_shared_valid jm b (Input.capacity conf) TT). exists pool, extra. exact (conj Join (conj Init I)). }
  set (F := (main_aux b le * MainReapFinish.reaped_flag reaped false * (MainClose.run_args Tsh (Vptr rb Ptrofs.zero) (Vptr b Ptrofs.zero) sid *
    (MainSharedInit.capacity_at (Input.capacity conf) (Vptr cfg Ptrofs.zero) *
      (MainSharedInit.initialized_shared (Input.capacity conf) (Vptr b Ptrofs.zero) *
        (ConfigActors.actor_array actors (Vptr cfg Ptrofs.zero) *
          (ConfigInit.vacant_actors count (Vptr cfg Ptrofs.zero) *
            (ConfigTask.task_table tasks (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks *
              (ProductionConfigStorage.initial_config_padding cfg * (ConfigOwned.heap_ids (ConfigTask.known_allocations tasks) * (ProductionTraceStorage.reserved_trace b (Vptr eb eo) * (errno_bytes eb eo * TT))))))))))))%logic).
  assert (ForLoop : (spawn_args cfg conf * (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold children_resources, workload_resources, ConfigActors.actor_table,
      spawn_args, F, count. cancel. }
  destruct (fair_children_reach_first_fork points program call run start initial ep k rb cfg reaped conf count jm view F
    Linked Exec (proj1 Allowed) At Alone Map Allocated Sync ltac:(unfold count; lia) ForLoop)
    as (n & w & ready & children & producers & status & ToFork & N & Here & Only & Resources & M & Same & Adj & Import & C & P & S & Backing & (Keep & SpawnImage & Writes & FreshSlots & IC & IP & IS) & Stack).
  destruct (fair_root_fork_choice points program call run n w ep (Kseq reap_tail k) (MainChildEntry.child_env children producers status)
    (first_test rb cfg reaped conf count) (m_dry ready) view Linked Exec (proj1 Allowed) Here Only M Import)
    as (j & op & after & Ticks & J & AtFork & Kept & Event & Move & Next & Project).
  exists op, mapped, created, configured, j, after, ep, le, regs, fd, rb, cfg, reaped, b, sid, view, w, ready, actors, tasks,
    children, producers, status, eb, eo. cbn zeta.
  split.
  { destruct Startup as (a & d & e & base & setid & sem & Times & T & Led & A & D & E & AD & DE & Tail).
    exists a,d,e,base,setid,sem. split; [exact Times|]. split; [lia|].
    refine (conj Led (conj A (conj D (conj E (conj AD (conj DE _)))))).
    intros i Time. destruct (Nat.lt_ge_cases i start); [apply Tail; lia|].
    destruct (Nat.lt_ge_cases i n); [apply ToFork|apply Ticks]; lia. }
  split; [exact Order|]. split; [lia|].
  refine (conj Mapped (conj Created (conj Configured (conj Event (conj AtFork (conj Only
    (conj Move (conj Next (conj Project (conj M (conj Block (conj (eq_trans Same Sem) _)))))))))))).
  split.
  - destruct Lock as (values & SemAt & Range & Free & Undo). exists values.
    refine (conj (eq_trans Same SemAt) (conj Range (conj Free _))). unfold adjustment in *. now rewrite Adj.
  - assert (Slots : spawn_separation program cfg tasks children producers status).
    { destruct Inputs as (before & (_ & Config & Dash & Text) & Publish & _).
      intros a Read. apply FreshSlots. refine (proj1 (Publish (fun _ => true) eq_refl a _)).
      destruct Read as [->|[D|(e & Member & ->)]]; [|now apply Dash|now apply Text].
      destruct Config as [V Cells]. split; [exact V|]. intros. reflexivity. }
    refine (conj Import (conj Run (conj Cfg (conj C (conj S (conj Private (conj Unique (conj Bounds
      (conj Prefix (conj Fd (conj (conj (proj1 Result) (conj (proj2 Result) Slots)) _))))))))))).
    destruct (ProductionRootKernel.attached_trans _ _ _ Resources Kept)
      as (Writer' & In' & Out' & Lib' & _ & Handle' & Signal' & _).
    rewrite In', Out', Lib', Handle', Signal'. refine (conj Signal (conj Disk (conj Out (conj Handle (conj Ids _))))).
    split; [rewrite Writer'; exact (conj Writer (conj Different (conj RunSlot (conj ConfigSlot Reaped))))|].
    refine (conj P (conj ErrPtr (conj ErrPrivate (conj Align _)))).
    split; [split; [exact (attached_view _ _ _ AtFork)|rewrite (attached_host _ _ _ AtFork); exact (Backing _ _ Full)]|].
    split; [exact Image|]. split; [exact (conj (Keep _ Scalar) (conj IC (conj IP IS)))|].
    split.
    { destruct Inputs as (before & Parsed & Published & Apart). exists before. split; [exact Parsed|]. split; [|exact Apart].
      intros d Selected a Read. now apply SpawnImage, Published. }
    split.
    { eapply forward_report; [exact Report|exact Writes|]. intros a V Away. split; [exact Away|].
      destruct (FreshSlots a V) as (NC & NP & NS). simpl. intuition congruence. }
    split; [exact Flag|]. eapply WritevMemory.use_derives; [|exact Stack]. unfold first_fork_frame, children_resources, workload_resources,
      ConfigActors.actor_table, spawn_args, F, count. cancel.
Qed.

Theorem first_fork_split points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  children_entry program call conf records run ->
  first_spawn program call conf records run \/
  exists err, first_fork_taken points program call conf records run (ForkFailed err).
Proof.
  intros Link Exec Allowed Valid Entry.
  destruct (children_first_fork _ _ _ _ _ _ Link Exec Allowed Valid Entry) as (op & Taken).
  pose proof Taken as Site.
  destruct Site as (mapped & created & configured & j & after & ep & le & regs & fd & rb & cfg & reaped & b & sid & view & w & ready & actors & tasks &
    children & producers & status & eb & eo & Start & Order & Later & Mapped & Created & Configured & Event & At & Alone & Move & Next & Project & Map & Block & SetAt & Lock & Sync & Rest).
  unfold root_alone in Alone. pose proof (f_equal (PTree.get (root_pid call)) Alone) as Present. rewrite PTree.gss in Present.
  destruct (fork_schedule_outcomes program w (root_pid call) _ _ _ _ _ _ view op after Present eq_refl Map Sync Move)
    as [(err & ->)|(child & -> & Fresh & Bound & ->)].
  - right. exists err. exact Taken.
  - left. exists mapped, created, configured, j, child, ep, le, regs, fd, rb, cfg, reaped, b, sid, view, w, ready, actors, tasks,
      children, producers, status, eb, eo. cbn zeta.
    assert (Other : child <> root_pid call) by (intro Eq; rewrite Eq in Fresh; congruence).
    exact (conj Start (conj Order (conj Later (conj Mapped (conj Created (conj Configured (conj Event (conj At (conj Alone
      (conj Other (conj Bound (conj Move (conj Next (conj Map (conj Block (conj SetAt (conj Lock (conj Sync Rest)))))))))))))))))).
Qed.

Theorem fair_valid_input_first_fork points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  first_spawn program call conf records run.
Proof.
  intros Link Exec Allowed Valid Healthy.
  destruct (first_fork_split _ _ _ _ _ _ Link Exec Allowed Valid
    (fair_valid_input_calls_run_children _ _ _ _ _ _ Link Exec Allowed Valid Healthy)) as [Spawn|(err & Denied)]; [exact Spawn|].
  destruct Denied as (_ & _ & _ & j & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & Event & _). exfalso. apply Healthy. eexists j, _. exact (conj Event I).
Qed.
