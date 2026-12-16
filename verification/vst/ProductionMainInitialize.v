From SemFlow Require Import StartupWrites.
From Coq Require Import Lia List Relation_Operators Operators_Properties ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProcessSleep ProductionExecution ProductionRootKernel ProductionSingleRoot.
From SemFlow Require ProductionBackingStep.
From SemFlow Require ClightStackInit ConfigClight ConfigInit ConfigOwned ConfigReadPrefix ConfigReadState ConfigTask ConfigWords InitialMemoryFrame
  Input IpcCreateEntry IpcCreateInit IpcCreateReturn IpcCreateScheduled MainClose MainInitialization MainInput
  MainIpcEntry MainIpcReturn MainMapOwnership MainMapRequest MainMmap MainSharedInit MainWait MmapGuard ProcessMutex
  ProcessProjectionLifecycle ProcessWritev ProductionComposition ProductionDiagnostics Protocol
  ProductionFileOpen ProductionMainMap ProductionMainRead ProductionMainReject ProductionMainSignal ProductionReaderClose
  ProductionReaderLine ProductionReaderStart ProgramLink ScalarStore SharedInit WritevMemory.

Import ListNotations.
#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Local Ltac stack_field_compatible :=
  unfold field_compatible, align_compatible, size_compatible;
  repeat split; try exact I; try reflexivity;
  try (apply la_env_cs_sound; reflexivity);
  vm_compute; auto.

Local Lemma uninitialized_run_from_memory m run w :
  Mem.load Mint32 m run 8 = Some (Vint Int.mone) ->
  InitialMemoryFrame.dry_slice m Tsh (run, 0) 16 w ->
  MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef Int.mone w.
Proof.
  intros Semid Owned. rewrite MainMapOwnership.split_run_args.
  set (p := Vptr run Ptrofs.zero).
  assert (SharedFit : field_compatible MainClose.t_run [StructField _shared] p) by stack_field_compatible.
  assert (SemidFit : field_compatible MainClose.t_run [StructField _semid] p) by stack_field_compatible.
  change (InitialMemoryFrame.dry_slice m Tsh (run, 0) (8 + 8) w) in Owned.
  rewrite (InitialMemoryFrame.dry_slice_split m Tsh run 0 8 8) in Owned by lia.
  destruct Owned as (shared & rest & Join & Shared & Rest).
  exists shared, rest. split; [exact Join|]. split.
  - change (field_at_ Tsh MainClose.t_run [StructField _shared] p shared).
    rewrite field_at__memory_block, field_compatible_field_address by exact SharedFit.
    change (memory_block Tsh 8 p shared). unfold p.
    eapply InitialMemoryFrame.dry_slice_memory_block; [apply readable_share_top|lia|vm_compute; reflexivity|exact Shared].
  - change (InitialMemoryFrame.dry_slice m Tsh (run, 8) (4 + 4) rest) in Rest.
    rewrite (InitialMemoryFrame.dry_slice_split m Tsh run 8 4 4) in Rest by lia.
    destruct Rest as (sem & pad & Split & Word & Pad). exists sem, pad. split; [exact Split|]. split.
    + change (field_at Tsh MainClose.t_run [StructField _semid] (Vint Int.mone) p sem).
      pose proof (field_compatible_nested_field _ _ _ SemidFit) as Fit.
      change (field_compatible tint [] (Vptr run (Ptrofs.repr 8))) in Fit.
      rewrite field_at_data_at, field_compatible_field_address by exact SemidFit.
      change (data_at Tsh tint (Vint Int.mone) (Vptr run (Ptrofs.repr 8)) sem).
      rewrite <- (mapsto_data_at' Tsh tint (Vint Int.mone) (Vint Int.mone) _
        eq_refl eq_refl Fit (JMeq_refl _)).
      eapply InitialMemoryFrame.dry_slice_scalar; [reflexivity|reflexivity|apply readable_share_top|exact I|exact Semid|exact Word].
    + change (memory_block Tsh 4 (Vptr run (Ptrofs.repr 12)) pad).
      eapply InitialMemoryFrame.dry_slice_memory_block; [apply readable_share_top|lia|vm_compute; reflexivity|exact Pad].
Qed.

Local Lemma root_running_update call ep original w next changed region :
  root_alone call ep original w -> processes changed = processes w ->
  root_alone call ep next
    (update_life (host (processes changed) region (semaphore_set changed) (adjustments changed))
      (root_pid call) (process None ep (Running original)) (Running next)).
Proof.
  intros Alone Unchanged. unfold root_alone, update_life, replace_processes in *.
  cbn [processes parent_pid errno_cell]. now rewrite Unchanged, Alone, PTree.set2.
Qed.

Local Lemma semget_schedule_outcomes program w call ep cont values arg cap m view event after :
  root_alone call ep (IpcCreateEntry.waiting_for_semget cont values arg cap m) w ->
  mapping w = Some view -> import_shared (Some view) m = Some m ->
  schedule MmapGuard.linux_step (globalenv program) w (root_pid call) event after ->
  event = SemaphoreCallFailed \/ exists sid next,
    event = SemaphoreCreated sid /\ root_alone call ep next after /\
    schedule clight_internal_step (globalenv program) w (root_pid call) (SemaphoreCreated sid) after.
Proof.
  intros Alone Map Sync Move.
  set (source := IpcCreateEntry.waiting_for_semget cont values arg cap m) in *.
  set (root := process None ep (Running source)).
  assert (Present : PTree.get (root_pid call) (processes w) = Some root).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  assert (Stock : schedule clight_internal_step (globalenv program) w (root_pid call) event after).
  { eapply linux_external_schedule_is_stock; [exact Present| |exact Move]. reflexivity. }
  inversion Stock as [before changed pid p st imported op next region Found Live Imported Reduced Export]; subst.
  assert (p = root) as -> by congruence.
  change (Running source = Running st) in Live. injection Live as <-.
  rewrite Map in Imported. change (import_shared (Some view) m = Some imported) in Imported.
  rewrite Sync in Imported. injection Imported as <-.
  unfold source, IpcCreateEntry.waiting_for_semget, IpcCreateEntry.semget_external in Reduced.
  cbn [with_mem] in Reduced. inversion Reduced; subst;
    cbn [local_c_state] in *; try contradiction.
  - right. do 2 eexists. split; [reflexivity|]. split; [|exact Stock].
    eapply root_running_update; [exact Alone|reflexivity].
  - now left.
Qed.

Local Lemma setall_success_is_fixed program w call ep cont values arg cap sid view jm F
    (pa pb : list (list Input.Task)) ca cb event actual candidate :
  let semaphore_values := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  let source := IpcCreateInit.setall_request sid (Vptr arg Ptrofs.zero)
    (IpcCreateScheduled.setall_reply cont values arg cap sid) (m_dry jm) in
  root_alone call ep source w -> mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  semaphore_set w = Some (sid, zero_adj) -> 2 <= cap <= 32 ->
  (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) * F)%logic (m_phi jm) ->
  schedule clight_internal_step (globalenv program) w (root_pid call) (SemaphoreConfigured semaphore_values) candidate ->
  schedule MmapGuard.linux_step (globalenv program) w (root_pid call) event actual ->
  event = SemaphoreCallFailed \/
  (event = SemaphoreConfigured semaphore_values /\ actual = candidate /\
    exists next, root_alone call ep next actual).
Proof.
  cbn zeta. intros Alone Map Sync Semaphores Bounds Owned Candidate Move.
  set (reply := IpcCreateScheduled.setall_reply cont values arg cap sid) in *.
  set (pointer := Vptr arg Ptrofs.zero) in *.
  set (source := IpcCreateInit.setall_request sid pointer reply (m_dry jm)) in *.
  set (root := process None ep (Running source)).
  assert (Present : PTree.get (root_pid call) (processes w) = Some root).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  assert (Stock : schedule clight_internal_step (globalenv program) w (root_pid call) event actual).
  { eapply linux_external_schedule_is_stock; [exact Present| |exact Move]. reflexivity. }
  assert (Classify : forall code after,
    schedule clight_internal_step (globalenv program) w (root_pid call) code after ->
    code = SemaphoreCallFailed \/
    code = SemaphoreConfigured (Protocol.permits (Protocol.initial cap pa pb ca cb)) /\
    after = update_life
      (IpcCreateInit.configured_set w sid (Protocol.permits (Protocol.initial cap pa pb ca cb)))
      (root_pid call) root (Running (Returnstate (Vint Int.zero) reply (m_dry jm)))).
  { intros code after Step.
    inversion Step as [before changed pid p st imported op next region Found Live Imported Reduced Export]; subst.
    assert (p = root) as -> by congruence.
    change (Running source = Running st) in Live. injection Live as <-.
    rewrite Map in Imported. change (import_shared (Some view) (m_dry jm) = Some imported) in Imported.
    rewrite Sync in Imported. injection Imported as <-.
    change (reduce clight_internal_step (globalenv program) (root_pid call) root w source code next changed) in Reduced.
    destruct (IpcCreateInit.ipc_create_setall_outcomes _ _ _ _ jm reply cap sid zero_adj values Ptrofs.zero pointer F
      _ _ _ pa pb ca cb Bounds Semaphores Owned Reduced) as [(-> & -> & ->) | (-> & _)]; [|now left].
    right. split; [reflexivity|].
    cbn [reconcile state_mem IpcCreateInit.configured_set replace_set mapping] in Export.
    rewrite Map, (shared_snapshot_round_trip _ _ _ Sync) in Export.
    change (Some (Some view) = Some region) in Export.
    pose proof (f_equal (fun result => match result with Some shared => shared | None => None end) Export) as SameView.
    change (Some view = region) in SameView.
    unfold IpcCreateInit.configured_set, replace_set. rewrite <- SameView, Map. reflexivity. }
  destruct (Classify _ _ Stock) as [Failure | (-> & Canonical)]; [now left|].
  destruct (Classify _ _ Candidate) as [Impossible | (_ & Same)]; [discriminate|].
  right. split; [reflexivity|]. split; [congruence|].
  rewrite Canonical. eexists. eapply root_running_update with
    (changed := IpcCreateInit.configured_set w sid (Protocol.permits (Protocol.initial cap pa pb ca cb)))
    (region := mapping w); [exact Alone|reflexivity].
Qed.

Local Lemma capacity_from_memory m cfg cap w :
  Mem.load Mint32 m cfg 0 = Some (Vint (Int.repr cap)) ->
  InitialMemoryFrame.dry_slice m Tsh (cfg, 0) 4 w ->
  MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) w.
Proof.
  intros Load Owned.
  set (p := Vptr cfg Ptrofs.zero).
  assert (Fit : field_compatible MainClose.t_config [StructField _capacity] p) by stack_field_compatible.
  pose proof (field_compatible_nested_field _ _ _ Fit) as Field.
  change (field_compatible tuint [] p) in Field.
  unfold MainSharedInit.capacity_at.
  rewrite field_at_data_at, field_compatible_field_address by exact Fit.
  change (data_at Tsh tuint (Vint (Int.repr cap)) p w).
  rewrite <- (mapsto_data_at' Tsh tuint (Vint (Int.repr cap)) (Vint (Int.repr cap)) _
    eq_refl eq_refl Field (JMeq_refl _)).
  eapply InitialMemoryFrame.dry_slice_scalar; [reflexivity|reflexivity|apply readable_share_top|exact I|exact Load|exact Owned].
Qed.

Theorem mmap_initializer_ownership m run cfg cap ghosts level_number :
  run <> cfg -> Mem.range_perm m run 0 16 Cur Freeable -> Mem.range_perm m cfg 0 4 Cur Freeable ->
  Mem.load Mint32 m run 8 = Some (Vint Int.mone) ->
  Mem.load Mint32 m cfg 0 = Some (Vint (Int.repr cap)) ->
  ghost_fmap (approx level_number) (approx level_number) ghosts = ghosts ->
  exists jm, m_dry jm = m /\ ghost_of (m_phi jm) = ghosts /\
    (MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef Int.mone *
      (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * TT))%logic (m_phi jm).
Proof.
  intros Different RunBytes ConfigBytes Semid Capacity Ghosts.
  destruct (InitialMemoryFrame.initial_memory_with_ghost m level_number ghosts Ghosts) as (jm & Dry & Level & Ghost & Owns).
  set (slices := [{| InitialMemoryFrame.slice_share := Tsh; InitialMemoryFrame.slice_start := (run, 0);
                     InitialMemoryFrame.slice_size := 16 |};
                  {| InitialMemoryFrame.slice_share := Tsh; InitialMemoryFrame.slice_start := (cfg, 0);
                     InitialMemoryFrame.slice_size := 4 |}]).
  destruct (InitialMemoryFrame.split_dry_slices m (m_phi jm) slices) as (part & rest & Split & Owned & _).
  - unfold slices. repeat constructor; try apply readable_share_top.
    + exact (Owns Tsh Freeable run 0 16 (InitialMemoryFrame.SliceFreeable) RunBytes).
    + exact (Owns Tsh Freeable cfg 0 4 (InitialMemoryFrame.SliceFreeable) ConfigBytes).
  - unfold slices. constructor; [constructor|repeat constructor]. 2: constructor.
    intros [b ofs] [Run _] [Cfg _]. cbn in Run, Cfg. congruence.
  - exists jm. refine (conj Dry (conj Ghost _)).
    destruct Owned as (run_part & tail & First & Run & Rest).
    destruct Rest as (cfg_part & empty & Second & Cfg & _).
    destruct (join_assoc First Split) as (remaining & Join & Whole).
    destruct (join_assoc Second Join) as (frame & Frame & Tail).
    exists run_part, remaining. split; [exact Whole|]. split.
    + now apply (uninitialized_run_from_memory m run run_part).
    + exists cfg_part, frame. split; [exact Tail|]. split.
      * now apply capacity_from_memory with (m := m).
      * exact I.
Qed.

Local Lemma parsed_capacity_load_and_permission jm cfg cap (R : mpred) :
  (ConfigInit.capacity_field (Vptr cfg Ptrofs.zero) (Vint (Int.repr cap)) * R)%logic (m_phi jm) ->
  Mem.load Mint32 (m_dry jm) cfg 0 = Some (Vint (Int.repr cap)) /\
  Mem.range_perm (m_dry jm) cfg 0 4 Cur Freeable.
Proof.
  intro Owned.
  assert (Fit : @field_compatible ConfigWords.CompSpecs ConfigOwned.t_config [StructField ConfigClight._capacity]
    (Vptr cfg Ptrofs.zero)) by stack_field_compatible.
  unfold ConfigInit.capacity_field in Owned.
  rewrite field_at_data_at, field_compatible_field_address in Owned by exact Fit.
  change ((@data_at ConfigWords.CompSpecs Tsh tuint (Vint (Int.repr cap)) (Vptr cfg Ptrofs.zero) * R)%logic (m_phi jm)) in Owned.
  split.
  - exact (@ScalarStore.load_owned_scalar ConfigWords.CompSpecs jm tuint Mint32 (Vptr cfg Ptrofs.zero)
      (Vint (Int.repr cap)) R (Vint (Int.repr cap)) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned).
  - destruct Owned as (part & rest & Join & Owned & _).
    pose proof (@data_at_memory_block ConfigWords.CompSpecs Tsh tuint (Vint (Int.repr cap)) (Vptr cfg Ptrofs.zero))
      as Block.
    rewrite SeparationLogic.derives_eq in Block. specialize (Block _ Owned).
    exact (InitialMemoryFrame.full_memory_block_range_perm jm part cfg Ptrofs.zero 4
      (ex_intro _ rest Join) ltac:(lia) Block).
Qed.

Local Lemma initializer_operands_from_parser program le te before original parsed ready cfg action ep cap (R : mpred) :
  ProgramLink.linked = Some program -> ClightStackInit.stack_blocks_disjoint le ->
  ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original ->
  ProductionMainRead.main_cleanup_initialized le te original ->
  PTree.get _config le = Some (cfg, MainInput.t_config) ->
  PTree.get _action le = Some (action, ProductionSignalSetup.action_type) ->
  (forall b ofs, ep = Vptr b ofs -> Mem.valid_block before b) ->
  Mem.unchanged_on (fun b _ => b <> action /\ ProductionFileOpen.outside_errno ep b) (m_dry parsed) ready ->
  (ConfigInit.capacity_field (Vptr cfg Ptrofs.zero) (Vint (Int.repr cap)) *
    (ProductionReaderStart.main_caller_storage (globalenv program) le original * R))%logic (m_phi parsed) ->
  exists run_block reaped,
    PTree.get _run le = Some (run_block, MainClose.t_run) /\ PTree.get _all_reaped le = Some (reaped, tbool) /\
    run_block <> cfg /\ Mem.range_perm ready run_block 0 16 Cur Freeable /\ Mem.range_perm ready cfg 0 4 Cur Freeable /\
    Mem.load Mint32 ready run_block 8 = Some (Vint Int.mone) /\ Mem.load Mint32 ready cfg 0 = Some (Vint (Int.repr cap)).
Proof.
  intros Linked Disjoint Stack Cleanup Config Action ErrOld Kept Owned.
  destruct ProductionMainReject.main_cleanup_layout as (RunType & ReapedType & _).
  destruct (Stack _ _ RunType) as (run_block & Run & FreshRun & _).
  destruct (Stack _ _ ReapedType) as (reaped & Reaped & _).
  assert (CfgType : PTree.get _config ProductionMainRead.main_types = Some MainInput.t_config).
  { rewrite <- (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup _), Config. reflexivity. }
  destruct (Stack _ _ CfgType) as (other & Other & FreshCfg & _).
  rewrite Config in Other. injection Other as SameBlock. subst other.
  assert (RunCfg : run_block <> cfg) by (eapply Disjoint; [exact Run|exact Config|discriminate]).
  assert (KeepRun : forall ofs : Z, run_block <> action /\ ProductionFileOpen.outside_errno ep run_block).
  { intro ofs. split.
    - eapply Disjoint; [exact Run|exact Action|discriminate].
    - intros pos At. exact (FreshRun (ErrOld _ _ At)). }
  assert (KeepCfg : forall ofs : Z, cfg <> action /\ ProductionFileOpen.outside_errno ep cfg).
  { intro ofs. split.
    - eapply Disjoint; [exact Config|exact Action|discriminate].
    - intros pos At. exact (FreshCfg (ErrOld _ _ At)). }
  destruct (parsed_capacity_load_and_permission parsed cfg cap _ Owned) as (Capacity & CapBytes).
  assert (Storage : (ProductionReaderStart.main_caller_storage (globalenv program) le original *
    (ConfigInit.capacity_field (Vptr cfg Ptrofs.zero) (Vint (Int.repr cap)) * R))%logic (m_phi parsed)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  destruct (ProductionReaderStart.main_caller_slice_owned _ _ _ _ _ _ _ _ Run ltac:(discriminate) Storage)
    as (piece & Sub & Slice).
  destruct (ProductionMainReject.linked_main_cleanup_sizes _ Linked) as (_ & RunSize & _).
  rewrite RunSize in Slice.
  assert (SemidBefore : Mem.load Mint32 original run_block 8 = Some (Vint Int.mone)).
  { eapply (ProductionMainRead.main_cleanup_initial_load _ _ _ Cleanup (_run, 8, Mint32));
      [simpl; auto|exact Run]. }
  pose proof (InitialMemoryFrame.full_dry_slice_load _ _ _ _ _ _ Mint32 8 _ Sub Slice ltac:(lia)
    ltac:(cbn; lia) SemidBefore) as Semid.
  pose proof (proj1 (InitialMemoryFrame.full_dry_slice_agrees _ _ _ _ _ _ Sub Slice)) as RunBytes.
  exists run_block, reaped. refine (conj Run (conj Reaped (conj RunCfg _))).
  repeat split.
  - intros i At. eapply Mem.perm_unchanged_on; [exact Kept|exact (KeepRun i)|apply RunBytes; exact At].
  - intros i At. eapply Mem.perm_unchanged_on; [exact Kept|exact (KeepCfg i)|apply CapBytes; exact At].
  - eapply Mem.load_unchanged_on; [exact Kept|intros i _; exact (KeepRun i)|exact Semid].
  - eapply Mem.load_unchanged_on; [exact Kept|intros i _; exact (KeepCfg i)|exact Capacity].
Qed.

Theorem fair_mapped_reaches_semget ledger writer points program call run n ep k le te run_block cfg b cap jm R mapped :
  let source := MainMapRequest.waiting_for_mmap k le te (m_dry jm) in
  let action := ProcessAction (root_pid call) (Mapped b SharedInit.shared_size) in
  let before := at_state run n in
  let run_args := MainClose.run_args Tsh (Vptr run_block Ptrofs.zero) in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  let pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  single_root_with_writer ledger (Some writer) call ep source before -> input_stream (libc before) = None ->
  action_at run n = Some (ProductionExecution.KernelEvent action) ->
  clight_production_fragment (host_of before) (root_pid call) (Mapped b SharedInit.shared_size) mapped ->
  at_state run (S n) = project_kernel (linux points) before action
    (timed_host mapped (monotonic_now (runtime before)) (pending_sleeps (runtime before))) ->
  PTree.get _run le = Some (run_block, MainClose.t_run) -> PTree.get _config le = Some (cfg, MainClose.t_config) ->
  PTree.get _buffer_init le = None -> PTree.get _ipc_create le = None -> 2 <= cap <= 32 ->
  semaphore_set (host_of before) = None ->
  (run_args Vundef Int.mone * (capacity * R))%logic (m_phi jm) ->
  exists j w at_call values arg view,
    let st := IpcCreateEntry.waiting_for_semget (MainIpcEntry.create_cont k le te b cap) values arg cap (m_dry at_call) in
    root_moves call run (S n) j /\ (S n <= j)%nat /\ attached_root call w (at_state run j) /\ root_alone call ep st w /\
    attached_resources (at_state run (S n)) (at_state run j) /\
    (ProductionBackingStep.mapped_pool mapped b SharedInit.shared_size -> ProductionBackingStep.mapped_pool w b SharedInit.shared_size) /\
    mapping w = Some view /\ shared_block view = b /\ semaphore_set w = None /\
    import_shared (Some view) (m_dry at_call) = Some (m_dry at_call) /\ run_block <> shared_block view /\
    values <> shared_block view /\ arg <> shared_block view /\
    ScalarImage.scalar_image (m_dry at_call) b /\
    MainMapOwnership.mapped_frame b (m_dry jm) (m_dry at_call) /\
    writes_only [run_block;b] (m_dry jm) (m_dry at_call) /\
    ~ Mem.valid_block (m_dry jm) values /\ ~ Mem.valid_block (m_dry jm) arg /\
    (IpcCreateEntry.stack_cells values arg *
      (pool * (run_args (Vptr b Ptrofs.zero) Int.mone * (capacity * R))))%logic (m_phi at_call).
Proof.
  cbn zeta. intros Linked Exec Fair Root Closed Event Mapped Project Run Config Buffer Create Bounds NoSet Owned.
  set (before := at_state run n) in *.
  set (source := MainMapRequest.waiting_for_mmap k le te (m_dry jm)) in *.
  set (p := process None ep (Running source)).
  assert (Alone : root_alone call ep source (host_of before)) by exact (root_processes _ _ _ _ Root).
  assert (Present : PTree.get (root_pid call) (processes (host_of before)) = Some p).
  { unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  assert (Idle : PTree.get (root_pid call) (pending_sleeps (runtime before)) = None)
    by (rewrite (root_no_timer _ _ _ _ Root); apply PTree.gempty).
  assert (Attached : attached_root call mapped (at_state run (S n))).
  { rewrite Project. apply (ProductionRootKernel.attached_root_after_kernel points call (host_of before) before
      (ProcessAction (root_pid call) (ProcessCore.Mapped b SharedInit.shared_size))
      (timed_host mapped (monotonic_now (runtime before)) (pending_sleeps (runtime before)))); [|reflexivity].
    constructor; [reflexivity|exact (root_invocation _ _ _ _ Root)|exact (root_no_timer _ _ _ _ Root)|
      exact (root_not_detached _ _ _ _ Root)|exact Closed]. }
  assert (MappedAlone : exists replied, root_alone call ep replied mapped).
  { destruct (ProcessProjectionLifecycle.production_mapping_transition _ _ _ _ _ Mapped)
      as (_ & who & original & allocated & ready & cont & Found & Live & _ & _ & Effect).
    assert (who = p) as -> by congruence. rewrite Effect. eexists.
    eapply root_running_update; [exact Alone|reflexivity]. }
  destruct (MainInitialization.main_mapped_reaches_semget program (host_of before) mapped (root_pid call) p
    k le te run_block cfg b cap Int.mone jm R (monotonic_now (runtime before))
    (pending_sleeps (runtime before)) writer Linked Mapped Present eq_refl Run Config Buffer Create Idle Bounds NoSet Owned)
    as (w & at_call & values & arg & view & Path & Found & Facts).
  apply (file_c_steps_are_host_c_steps program _ _ _ Linked) in Path.
  destruct MappedAlone as (replied & Replied).
  destruct (fair_attached_root_follows_c_steps points program call run ep replied mapped w (S n)
    Linked Exec Fair Path Attached Replied) as (j & observed & Later & Here & Final & Frame & Moves).
  exists j, w, at_call, values, arg, view. cbn zeta. split; [exact Moves|].
  exact (conj Later (conj Here (conj (root_alone_at _ _ _ _ _ Final Found)
    (conj Frame (conj (ProductionBackingStep.initialization_backing _ _ _ _ _ _ Path) Facts))))).
Qed.

(* The failed reply carries the stack at the actual failing call. Only a
   successful semget followed by SETALL can leave a set to be removed. *)
Definition denied_request points program call run ep j w st :=
  exists after,
    attached_root call w (at_state run j) /\ root_alone call ep st w /\
    action_at run j = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) SemaphoreCallFailed)) /\
    schedule MmapGuard.linux_step (globalenv program) w (root_pid call) SemaphoreCallFailed after /\
    at_state run (S j) = project_kernel (linux points) (at_state run j)
      (ProcessAction (root_pid call) SemaphoreCallFailed)
      (timed_host after (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))) /\
    attached_root call after (at_state run (S j)).

Definition creation_denied points program call run n ep cont values arg cap view (F : mpred) :=
  exists j w jm,
    (n <= j)%nat /\ mapping w = Some view /\ import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\
    active_output (at_state run j) = active_output (at_state run n) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    libc (at_state run j) = libc (at_state run n) /\ output_handle (at_state run j) = output_handle (at_state run n) /\
    ( (root_moves call run n j /\ semaphore_set w = None /\ (IpcCreateEntry.stack_cells values arg * F)%logic (m_phi jm) /\
       denied_request points program call run ep j w (IpcCreateEntry.waiting_for_semget cont values arg cap (m_dry jm))) \/
      (exists i sid, (n <= i < j)%nat /\ root_moves call run n i /\ root_moves call run (S i) j /\
       action_at run i = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
       0 <= Int.signed sid /\ semaphore_set w = Some (sid, zero_adj) /\
       (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) * F)%logic (m_phi jm) /\
       denied_request points program call run ep j w (IpcCreateInit.setall_request sid (Vptr arg Ptrofs.zero)
         (IpcCreateScheduled.setall_reply cont values arg cap sid) (m_dry jm)))).

Theorem fair_ipc_create_outcome points program call run n ep k le te run_block cfg reaped b cap
    w values arg view jm R (pa pb : list (list Input.Task)) ca cb :
  let cont := MainIpcEntry.create_cont k le te b cap in
  let source := IpcCreateEntry.waiting_for_semget cont values arg cap (m_dry jm) in
  let run_args := MainClose.run_args Tsh (Vptr run_block Ptrofs.zero) (Vptr b Ptrofs.zero) in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  let pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) in
  let sems := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) -> root_alone call ep source w ->
  PTree.get _run le = Some (run_block, MainClose.t_run) -> PTree.get _config le = Some (cfg, MainClose.t_config) ->
  PTree.get _all_reaped le = Some (reaped, tbool) -> PTree.get MainIpcReturn.children_sym le = None ->
  2 <= cap <= 32 -> mapping w = Some view -> shared_block view = b -> semaphore_set w = None ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> run_block <> shared_block view ->
  values <> shared_block view -> arg <> shared_block view ->
  (IpcCreateEntry.stack_cells values arg * (pool * (run_args Int.mone * (capacity * R))))%logic (m_phi jm) ->
  creation_denied points program call run n ep cont values arg cap view (pool * (run_args Int.mone * (capacity * R)))%logic \/
  exists get_index set_index finish sid final ready,
    root_moves call run n get_index /\ root_moves call run (S get_index) set_index /\
    root_moves call run (S set_index) finish /\ (n <= get_index)%nat /\ (get_index < set_index < finish)%nat /\
    action_at run get_index = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
    action_at run set_index = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (SemaphoreConfigured sems))) /\
    attached_root call final (at_state run finish) /\
    root_alone call ep (MainIpcReturn.main_waits_for_children k le te run_block cfg reaped b cap sid (m_dry ready)) final /\
    mapping final = Some view /\ semaphore_set final = Some (sid, sems) /\ ProcessMutex.mutex_refines final sid None /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    (ProductionBackingStep.mapped_pool w b SharedInit.shared_size -> ProductionBackingStep.mapped_pool final b SharedInit.shared_size) /\
    (ScalarImage.scalar_image (m_dry jm) b -> ScalarImage.scalar_image (m_dry ready) b) /\
    IpcCreateValues.outside_arg arg (m_dry jm) (m_dry ready) /\
    writes_only [run_block;values;arg] (m_dry jm) (m_dry ready) /\
    (run_args sid * (capacity * (pool * R)))%logic (m_phi ready) /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\
    disk_output (at_state run finish) = disk_output (at_state run n) /\
    libc (at_state run finish) = libc (at_state run n) /\
    output_handle (at_state run finish) = output_handle (at_state run n) /\
    active_output (at_state run finish) = active_output (at_state run n) /\
    sigchld_configured (at_state run finish) = sigchld_configured (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Fair Attached Alone Run Config Reaped Children Bounds Map Block Empty Sync
    RunPrivate ValuesPrivate ArgPrivate Owned.
  set (pid := root_pid call) in *.
  set (cont := MainIpcEntry.create_cont k le te b cap) in *.
  set (source := IpcCreateEntry.waiting_for_semget cont values arg cap (m_dry jm)) in *.
  set (root := process None ep (Running source)).
  set (run_args := MainClose.run_args Tsh (Vptr run_block Ptrofs.zero) (Vptr b Ptrofs.zero)) in *.
  set (capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero)) in *.
  set (pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero)) in *.
  set (keep := (run_args Int.mone * (capacity * R))%logic) in *.
  assert (Present : PTree.get pid (processes w) = Some root).
  { unfold pid. unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  destruct (MainInitialization.semget_success_enabled program w pid root cont values arg cap Int.zero (m_dry jm) view
    Linked Present eq_refl Map Sync Empty ltac:(rewrite Int.signed_zero; lia)) as (candidate & linked & Link & Candidate).
  assert (linked = program) as -> by congruence.
  destruct (fair_attached_root_kernel_step points program call run w ep source (SemaphoreCreated Int.zero) candidate n
    Linked Exec Fair Attached Alone (MmapGuard.stock_schedule_is_linux_schedule _ _ _ _ _ Candidate))
    as (get_index & get_event & created & GetLater & GetAt & GetFrame & GetEvent & GetMove & GetProject & AtCreated & BeforeGet).
  destruct (semget_schedule_outcomes program w call ep cont values arg cap (m_dry jm) view get_event created
    Alone Map Sync GetMove) as [-> | (sid & reply & -> & CreatedAlone & Stock)].
  { left. exists get_index,w,jm. destruct GetFrame as (Writer & In & Out & Lib & _ & Handle & _).
    refine (conj GetLater (conj Map (conj Sync (conj Writer (conj In (conj Out (conj Lib (conj Handle _)))))))).
    left. refine (conj BeforeGet (conj Empty (conj Owned _))). exists created.
    exact (conj GetAt (conj Alone (conj GetEvent (conj GetMove (conj GetProject AtCreated))))). }
  assert (Created : clight_production_fragment w pid (SemaphoreCreated sid) created) by (exists program; now split).
  destruct (IpcCreateEntry.semget_success_reaches_setup program w created pid root cont values arg cap sid (m_dry jm) view
    Linked Created Present eq_refl Map Sync) as (setup & SetupPath & AtSetup & SetupMap & SetupSet & Sid).
  destruct (IpcCreateScheduled.setup_reaches_setall program setup pid _ cont jm values arg cap sid view (pool * keep)%logic
    Linked Bounds ValuesPrivate ArgPrivate AtSetup eq_refl SetupMap Sync Owned)
    as (wait_set & at_call & SetPath & AtSet & SetMap & SetSem & SetSync & KeepSet & SetImage & SetWrites & SetOwned).
  assert (ToSet : MainMmap.linux_c_steps (globalenv program) pid created wait_set).
  { apply stock_c_steps_are_linux_c_steps, clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption. }
  destruct (fair_attached_root_follows_c_steps points program call run ep reply created wait_set (S get_index)
    Linked Exec Fair ToSet AtCreated CreatedAlone) as (at_set & observed & ToSetLater & AtSetPhase & SetAlone & ToSetFrame & ToSetup).
  pose proof (root_alone_at _ _ _ _ _ SetAlone AtSet) as WaitingSet.
  rewrite SetupSet in SetSem.
  set (set_reply := IpcCreateScheduled.setall_reply cont values arg cap sid) in *.
  set (set_call := IpcCreateInit.setall_request sid (Vptr arg Ptrofs.zero) set_reply (m_dry at_call)) in *.
  assert (Import : import_shared (mapping wait_set) (m_dry at_call) = Some (m_dry at_call)) by now rewrite SetMap.
  destruct (MainSharedInit.setall_preserves_initialized_pool program wait_set pid _ set_call at_call set_reply cap sid
    zero_adj values Ptrofs.zero (Vptr arg Ptrofs.zero) (Vptr b Ptrofs.zero) keep pa pb ca cb
    Linked AtSet eq_refl eq_refl Import Bounds SetSem SetOwned)
    as (configured & Proposed & ConfiguredSet & Mutex & AtReply & ConfiguredOwned & ConfiguredMap).
  destruct Proposed as (linked & SetLink & Proposed). assert (linked = program) as -> by congruence.
  destruct (fair_attached_root_kernel_step points program call run wait_set ep set_call _ configured at_set
    Linked Exec Fair AtSetPhase WaitingSet (MmapGuard.stock_schedule_is_linux_schedule _ _ _ _ _ Proposed))
    as (set_index & set_event & actual & SetLater & SetAt & SetFrame & SetEvent & SetMove & SetProject & AtConfigured & BeforeSet).
  destruct (setall_success_is_fixed program wait_set call ep cont values arg cap sid view at_call (pool * keep)%logic
    pa pb ca cb set_event actual configured WaitingSet SetMap SetSync SetSem Bounds SetOwned Proposed SetMove)
    as [-> | (-> & -> & observed_reply & ConfiguredAlone)].
  { left. exists set_index, wait_set, at_call. split; [lia|]. split; [exact SetMap|]. split; [exact SetSync|].
    destruct GetFrame as (Writer & In & Out & Lib & _ & Handle & _).
    destruct (ProductionRootKernel.attached_trans _ _ _ ToSetFrame SetFrame) as (Wr & I & O & L & _ & H & _).
    rewrite Wr, I, O, L, H, GetProject. refine (conj Writer (conj In (conj Out (conj Lib (conj Handle _))))).
    right. exists get_index,sid. split; [lia|]. split; [exact BeforeGet|]. split.
    - intros i Time. destruct (Nat.lt_ge_cases i at_set); [apply ToSetup|apply BeforeSet]; lia.
    - refine (conj GetEvent (conj Sid (conj SetSem (conj SetOwned _)))). exists actual.
      exact (conj SetAt (conj WaitingSet (conj SetEvent (conj SetMove (conj SetProject AtConfigured))))). }
  right.
  rewrite SetMap in ConfiguredMap.
  assert (FreeFrame : (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) *
    (run_args Int.mone * (capacity * (pool * R))))%logic (m_phi at_call)).
  { unfold keep in ConfiguredOwned. eapply WritevMemory.use_derives; [|exact ConfiguredOwned]. unfold pool. cancel. }
  destruct (IpcCreateReturn.ipc_create_returns_semid program configured pid _ cont at_call values arg cap sid view _
    Linked AtReply eq_refl ConfiguredMap SetSync ValuesPrivate ArgPrivate FreeFrame)
    as (returned & ret & ToReturn & AtReturn & RetMap & RetSet & RetUndo & RetSync & _ & _ & KeepReturn & ReturnImage & ReturnWrites & RetFrame).
  destruct (MainIpcReturn.main_stores_semid_and_calls_children program returned pid _ k le te run_block cfg reaped b cap sid
    Int.mone ret view _ Linked Run Config Reaped Children Sid RunPrivate AtReturn eq_refl RetMap RetSync RetFrame)
    as (final & ready & ToChildren & AtChildren & FinalMap & FinalSet & FinalUndo & FinalSync & KeepFinal & FinalImage & FinalWrites & FinalFrame).
  assert (Tail : MainMmap.linux_c_steps (globalenv program) pid configured final).
  { apply stock_c_steps_are_linux_c_steps, clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption. }
  destruct (fair_attached_root_follows_c_steps points program call run ep observed_reply configured final (S set_index)
    Linked Exec Fair Tail AtConfigured ConfiguredAlone) as (finish & last & FinishLater & FinalAt & FinalAlone & FinishFrame & AfterSet).
  exists get_index, set_index, finish, sid, final, ready.
  split; [exact BeforeGet|]. split.
  { intros i Time. destruct (Nat.lt_ge_cases i at_set); [apply ToSetup|apply BeforeSet]; lia. }
  split; [exact AfterSet|]. split; [exact GetLater|]. split; [lia|].
  refine (conj GetEvent (conj SetEvent (conj FinalAt (conj (root_alone_at _ _ _ _ _ FinalAlone AtChildren)
    (conj FinalMap (conj _ (conj _ (conj FinalSync (conj _ (conj _ (conj _ (conj _ (conj FinalFrame _))))))))))))).
  - congruence.
  - unfold ProcessMutex.mutex_refines, adjustment in *. now rewrite FinalSet, RetSet, FinalUndo, RetUndo.
  - intro Full. apply (ProductionBackingStep.initialization_backing _ _ _ _ _ _ Tail).
    eapply ProductionBackingStep.scheduled_backing; [apply MmapGuard.stock_schedule_is_linux_schedule; exact Proposed|].
    apply (ProductionBackingStep.initialization_backing _ _ _ _ _ _ ToSet).
    eapply ProductionBackingStep.scheduled_backing; [apply MmapGuard.stock_schedule_is_linux_schedule; exact Stock|exact Full].
  - rewrite <- Block. intro Image. apply KeepFinal, KeepReturn, KeepSet, Image.
  - intros d a Apart Before. apply FinalImage, ReturnImage. exact (SetImage d a Apart Before).
  - eapply writes_join with (mid := m_dry ret).
    + intros a V N. eapply (writes_join _ _ _ _ SetWrites ReturnWrites a V). intro H. apply N. now right.
    + eapply writes_one; [exact FinalWrites|now left].
  - destruct GetFrame as (Writer & Input & Output & Libc & _ & Handle & Signal & _).
    destruct ToSetFrame as (Writer1 & Input1 & Output1 & Libc1 & _ & Handle1 & Signal1 & _).
    destruct SetFrame as (Writer2 & Input2 & Output2 & Libc2 & _ & Handle2 & Signal2 & _).
    destruct FinishFrame as (Writer3 & Input3 & Output3 & Libc3 & _ & Handle3 & Signal3 & _).
    rewrite GetProject in Writer1, Input1, Output1, Libc1, Handle1, Signal1.
    rewrite SetProject in Writer3, Input3, Output3, Libc3, Handle3, Signal3.
    cbn [project_kernel active_output disk_input disk_output libc output_handle sigchld_configured] in *.
    repeat split; congruence.
Qed.

Lemma creation_denied_fault points program call run n ep cont values arg cap view F :
  creation_denied points program call run n ep cont values arg cap view F -> failure_seen run.
Proof.
  intro Denied.
  destruct Denied as (j & world & mem & _ & _ & _ & _ & _ & _ & _ & _ &
    [(_ & _ & _ & after & _ & _ & Event & _)| (i & sid & _ & _ & _ & _ & _ & _ & _ & after & _ & _ & Event & _)]);
    eexists _, _; exact (conj Event I).
Qed.

Theorem fair_ipc_create_calls_run_children points program call run n ep k le te run_block cfg reaped b cap
    w values arg view jm R (pa pb : list (list Input.Task)) ca cb :
  let cont := MainIpcEntry.create_cont k le te b cap in
  let source := IpcCreateEntry.waiting_for_semget cont values arg cap (m_dry jm) in
  let run_args := MainClose.run_args Tsh (Vptr run_block Ptrofs.zero) (Vptr b Ptrofs.zero) in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  let pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) in
  let sems := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  attached_root call w (at_state run n) -> root_alone call ep source w ->
  PTree.get _run le = Some (run_block, MainClose.t_run) -> PTree.get _config le = Some (cfg, MainClose.t_config) ->
  PTree.get _all_reaped le = Some (reaped, tbool) -> PTree.get MainIpcReturn.children_sym le = None ->
  2 <= cap <= 32 -> mapping w = Some view -> shared_block view = b -> semaphore_set w = None ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> run_block <> shared_block view ->
  values <> shared_block view -> arg <> shared_block view ->
  (IpcCreateEntry.stack_cells values arg * (pool * (run_args Int.mone * (capacity * R))))%logic (m_phi jm) ->
  exists get_index set_index finish sid final ready,
    root_moves call run n get_index /\ root_moves call run (S get_index) set_index /\
    root_moves call run (S set_index) finish /\ (n <= get_index)%nat /\ (get_index < set_index < finish)%nat /\
    action_at run get_index = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (SemaphoreCreated sid))) /\
    action_at run set_index = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (SemaphoreConfigured sems))) /\
    attached_root call final (at_state run finish) /\
    root_alone call ep (MainIpcReturn.main_waits_for_children k le te run_block cfg reaped b cap sid (m_dry ready)) final /\
    mapping final = Some view /\ semaphore_set final = Some (sid, sems) /\ ProcessMutex.mutex_refines final sid None /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    (ProductionBackingStep.mapped_pool w b SharedInit.shared_size -> ProductionBackingStep.mapped_pool final b SharedInit.shared_size) /\
    (ScalarImage.scalar_image (m_dry jm) b -> ScalarImage.scalar_image (m_dry ready) b) /\
    IpcCreateValues.outside_arg arg (m_dry jm) (m_dry ready) /\
    writes_only [run_block;values;arg] (m_dry jm) (m_dry ready) /\
    (run_args sid * (capacity * (pool * R)))%logic (m_phi ready) /\
    disk_input (at_state run finish) = disk_input (at_state run n) /\
    disk_output (at_state run finish) = disk_output (at_state run n) /\
    libc (at_state run finish) = libc (at_state run n) /\
    output_handle (at_state run finish) = output_handle (at_state run n) /\
    active_output (at_state run finish) = active_output (at_state run n) /\
    sigchld_configured (at_state run finish) = sigchld_configured (at_state run n).
Proof.
  cbn zeta. intros Linked Exec Fair Healthy Attached Alone Run Config Reaped Children Bounds Map Block Empty Sync
    RunPrivate ValuesPrivate ArgPrivate Owned.
  destruct (fair_ipc_create_outcome points program call run n ep k le te run_block cfg reaped b cap
    w values arg view jm R pa pb ca cb Linked Exec Fair Attached Alone Run Config Reaped Children Bounds Map Block Empty
    Sync RunPrivate ValuesPrivate ArgPrivate Owned) as [Denied|Done]; [|exact Done].
  exact (False_rect _ (Healthy (creation_denied_fault _ _ _ _ _ _ _ _ _ _ _ _ Denied))).
Qed.
