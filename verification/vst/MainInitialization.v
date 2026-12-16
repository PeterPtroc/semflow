From SemFlow Require Import StartupWrites.
From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps Memdata.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require IpcCreateEntry IpcCreateInit IpcCreateReturn IpcCreateScheduled MainClose MainIpcEntry MainIpcReturn.
From SemFlow Require MainMapOwnership MainMapRequest MainSharedInit MainTraceInit ProcessLinuxFile.
From SemFlow Require ProcessMutex ProcessProjectionLifecycle ProcessSequential ProgramLink Protocol SharedInit WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Local Definition at_time now sleeps out w := file_host (timed_host w now sleeps) out.
Local Definition file_action pid e now sleeps out w w' :=
  ProcessLinuxFile.linux_file_step (at_time now sleeps out w) (FileTimedEvent (ProcessAction pid e))
    (at_time now sleeps out w').

Local Lemma file_cstep_preserves_set before after pid :
  ProcessLinuxFile.linux_file_step before (FileTimedEvent (ProcessAction pid CStep)) after ->
  semaphore_set (timed_process_host (file_timed_host after)) = semaphore_set (timed_process_host (file_timed_host before)).
Proof.
  intro Step. inversion Step; subst.
  match goal with Timed : timed_step _ _ (ProcessAction _ CStep) _ |- _ => inversion Timed; subst end.
  match goal with Fragment : production_fragment_step _ _ _ CStep _ |- _ =>
    destruct Fragment as (program & Linked & Schedule); inversion Schedule; subst
  end.
  match goal with Reduction : reduce _ _ _ _ _ _ CStep _ _ |- _ => inversion Reduction; reflexivity end.
Qed.

Local Lemma file_c_path_preserves_set pid before after :
  ProcessLinuxFile.linux_file_c_steps pid before after ->
  semaphore_set (timed_process_host (file_timed_host after)) = semaphore_set (timed_process_host (file_timed_host before)).
Proof.
  induction 1 as [before | before next after Step _ IH]; [reflexivity |].
  rewrite IH. exact (file_cstep_preserves_set before next pid Step).
Qed.

Local Lemma stock_event_on_file_host pid event now sleeps out w w' :
  PTree.get pid sleeps = None -> clight_production_fragment w pid event w' ->
  file_action pid event now sleeps out w w'.
Proof.
  intros Idle Step. apply ScheduledTimed, ScheduleOrdinary; [exact Idle |].
  now apply ProcessLinuxFile.stock_fragment_is_linux_fragment.
Qed.

Lemma semget_success_enabled program w pid p k values arg cap sid m view :
  ProgramLink.linked = Some program -> PTree.get pid (processes w) = Some p ->
  life p = Running (IpcCreateEntry.waiting_for_semget k values arg cap m) ->
  mapping w = Some view -> import_shared (Some view) m = Some m ->
  semaphore_set w = None -> 0 <= Int.signed sid ->
  exists replied, clight_production_fragment w pid (SemaphoreCreated sid) replied.
Proof.
  intros Linked Found Live Map Imported Empty Sid.
  eexists _. exists program. split; [exact Linked |].
  eapply Scheduled with (original := IpcCreateEntry.waiting_for_semget k values arg cap m)
    (synchronized := m) (region := Some view); [exact Found | exact Live | | |].
  - rewrite Map. exact Imported.
  - unfold IpcCreateEntry.waiting_for_semget, IpcCreateEntry.semget_external. cbn [with_mem].
    apply ReduceSemget; assumption.
  - cbn [reconcile state_mem replace_set mapping]. rewrite Map.
    exact (shared_snapshot_round_trip _ _ _ Imported).
Qed.

Theorem main_mapped_reaches_semget program w replied pid p k le te run cfg b cap old jm R now sleeps out :
  let addr := Vptr b Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  let pool := MainSharedInit.initialized_shared cap addr in
  let timed := at_time now sleeps out in
  ProgramLink.linked = Some program -> clight_production_fragment w pid (Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (processes w) = Some p -> life p = Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _buffer_init = None -> le ! _ipc_create = None -> PTree.get pid sleeps = None -> 2 <= cap <= 32 ->
  semaphore_set w = None ->
  app_pred (MainClose.run_args Tsh run_addr Vundef old * (capacity * R)) (m_phi jm) ->
  exists wait_create at_call values arg view,
    ProcessLinuxFile.linux_file_c_steps pid (timed replied) (timed wait_create) /\
    PTree.get pid (processes wait_create) = Some (process (parent_pid p) (errno_cell p)
      (Running (IpcCreateEntry.waiting_for_semget (MainIpcEntry.create_cont k le te b cap) values arg cap (m_dry at_call)))) /\
    mapping wait_create = Some view /\ shared_block view = b /\ semaphore_set wait_create = None /\
    import_shared (Some view) (m_dry at_call) = Some (m_dry at_call) /\ run <> shared_block view /\
    values <> shared_block view /\ arg <> shared_block view /\
    ScalarImage.scalar_image (m_dry at_call) b /\
    MainMapOwnership.mapped_frame b (m_dry jm) (m_dry at_call) /\
    writes_only [run;b] (m_dry jm) (m_dry at_call) /\
    ~ Mem.valid_block (m_dry jm) values /\ ~ Mem.valid_block (m_dry jm) arg /\
    app_pred (IpcCreateEntry.stack_cells values arg *
      (pool * (MainClose.run_args Tsh run_addr addr old * (capacity * R)))) (m_phi at_call).
Proof.
  cbn zeta. intros Linked Mapped Present Live Run Config Buffer Create Idle Bounds NoSet Owned.
  destruct (ProcessProjectionLifecycle.production_mapping_transition _ _ _ _ _ Mapped)
    as (_ & self & original & allocated & mapped & call & Found & At & Alloc & Fill & Effect).
  assert (self = p) as -> by congruence.
  assert (original = MainMapRequest.waiting_for_mmap k le te (m_dry jm)) as -> by congruence.
  assert (run <> b) as Private.
  { intro Equal. subst b. eapply Mem.fresh_block_alloc; [exact Alloc |].
    eapply MainMapOwnership.stack_run_is_allocated. exact Owned. }
  assert (semaphore_set replied = None) as NoSetReply by (rewrite Effect; exact NoSet).
  destruct (MainTraceInit.main_mmap_event_initializes_trace program w replied pid p k le te run cfg b cap old jm R
    now sleeps out Linked Mapped Present Live Run Config Buffer Idle Bounds Owned)
    as (init & started & view & tail & TracePath & AtTrace & Map & Block & _ & Import & Image & Publish & Writes & Count & Frame & Tail).
  assert (Mem.valid_block (m_dry started) (shared_block view)) as Valid.
  { rewrite Block. eapply Mem.valid_access_valid_block with (chunk := Mint32) (ofs := 788).
    eapply Mem.valid_access_implies; [eapply Mem.load_valid_access; exact Count | constructor]. }
  change (ProcessLinuxFile.linux_file_c_steps pid (at_time now sleeps out replied) (at_time now sleeps out init)) in TracePath.
  assert (semaphore_set init = None) as NoSetInit.
  { rewrite <- NoSetReply. exact (file_c_path_preserves_set _ _ _ TracePath). }
  set (run_args := MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) old) in *.
  set (capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero)) in *.
  set (pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero)) in *.
  assert (app_pred (capacity * (pool * (run_args * R))) (m_phi started)) as CallFrame.
  { eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
  destruct (MainIpcEntry.main_after_trace_reaches_semget program init pid _ k le te b cfg cap tail started view _
    Linked Config Create Tail AtTrace eq_refl Map Valid Import CallFrame)
    as (wait_create & at_call & values & arg & ToCreate & AtCreate & CreateMap & CreateSet & CreateSync & Stack & Keep & StackImage & StackWrites & FreshValues & FreshArg & PV & PA).
  exists wait_create, at_call, values, arg, view. split.
  - apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt.
    + exact TracePath.
    + eapply ProcessLinuxFile.ordinary_c_steps_schedule_with_file; eassumption.
  - refine (conj AtCreate (conj CreateMap (conj Block (conj (eq_trans CreateSet NoSetInit)
      (conj CreateSync (conj _ (conj PV (conj PA _)))))))).
    + now rewrite Block.
    + split; [exact (Keep _ Image)|].
      split; [intros d Selected a Before; now apply StackImage, Publish|].
      split.
      { eapply writes_join; [exact Writes|]. intros a V N. apply StackWrites; [exact V|simpl;tauto]. }
      split.
      { intro V. apply FreshValues. apply (proj1 (Publish (fun _ => true) eq_refl values
          (conj V (fun _ _ _ _ _ _ _ => eq_refl)))). }
      split.
      { intro ValidArg. apply FreshArg. apply (proj1 (Publish (fun _ => true) eq_refl arg
          (conj ValidArg (fun _ _ _ _ _ _ _ => eq_refl)))). }
      set (cells := IpcCreateEntry.stack_cells values arg) in *.
      rewrite (sepcon_comm (pool * (run_args * R)) cells),
        <- (sepcon_assoc capacity cells), (sepcon_comm capacity cells), (sepcon_assoc cells capacity),
        <- (sepcon_assoc capacity pool), (sepcon_comm capacity pool), (sepcon_assoc pool capacity),
        <- (sepcon_assoc capacity run_args), (sepcon_comm capacity run_args), (sepcon_assoc run_args capacity) in Stack.
      exact Stack.
Qed.

Local Lemma mutex_preserved_by_local_tail before after sid :
  semaphore_set after = semaphore_set before -> adjustments after = adjustments before ->
  ProcessMutex.mutex_refines before sid None -> ProcessMutex.mutex_refines after sid None.
Proof.
  unfold ProcessMutex.mutex_refines, adjustment. intros SetEq Undo Free. now rewrite SetEq, Undo.
Qed.

(* On the normal initialization path, the same linked program installs
   the pool, initializes the System V set, and passes its ID to the actual
   run_children call site. The chosen successful kernel replies appear
   between the silent C segments of the timed/file scheduler. *)
Theorem main_mapping_to_children {Job} program w replied pid p k le te run cfg reaped b cap old sid jm R
    now sleeps out (pa pb : list (list Job)) ca cb :
  let addr := Vptr b Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  let pool := MainSharedInit.initialized_shared cap addr in
  let sems := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  let timed := at_time now sleeps out in
  ProgramLink.linked = Some program -> clight_production_fragment w pid (Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (processes w) = Some p -> life p = Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _all_reaped = Some (reaped, tbool) -> le ! _buffer_init = None -> le ! _ipc_create = None ->
  le ! MainIpcReturn.children_sym = None -> PTree.get pid sleeps = None -> 2 <= cap <= 32 ->
  semaphore_set w = None -> 0 <= Int.signed sid ->
  app_pred (MainClose.run_args Tsh run_addr Vundef old * (capacity * R)) (m_phi jm) ->
  exists wait_create created wait_set configured after ready view,
    ProcessLinuxFile.linux_file_c_steps pid (timed replied) (timed wait_create) /\
    file_action pid (SemaphoreCreated sid) now sleeps out wait_create created /\
    ProcessLinuxFile.linux_file_c_steps pid (timed created) (timed wait_set) /\
    file_action pid (SemaphoreConfigured sems) now sleeps out wait_set configured /\
    ProcessLinuxFile.linux_file_c_steps pid (timed configured) (timed after) /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (MainIpcReturn.main_waits_for_children k le te run cfg reaped b cap sid (m_dry ready)))) /\
    semaphore_set after = Some (sid, sems) /\ ProcessMutex.mutex_refines after sid None /\
    mapping after = Some view /\ shared_block view = b /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    app_pred (MainClose.run_args Tsh run_addr addr sid * (capacity * (pool * R))) (m_phi ready).
Proof.
  cbn zeta. intros Linked Mapped Present Live Run Config Reaped Buffer Create Children Idle Bounds NoSet Sid Owned.
  destruct (main_mapped_reaches_semget program w replied pid p k le te run cfg b cap old jm R now sleeps out
    Linked Mapped Present Live Run Config Buffer Create Idle Bounds NoSet Owned)
    as (wait_create & at_call & values & arg & view & ToCreate & AtCreate & CreateMap & Block & CreateSet &
      CreateSync & Separate & PV & PA & _ & _ & _ & _ & _ & Setup).
  set (run_args := MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) old) in *.
  set (capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero)) in *.
  set (pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero)) in *.
  set (cont := MainIpcEntry.create_cont k le te b cap) in *.
  destruct (semget_success_enabled program wait_create pid _ cont values arg cap sid (m_dry at_call) view
    Linked AtCreate eq_refl CreateMap CreateSync CreateSet Sid) as (created & Created).
  destruct (IpcCreateScheduled.semget_event_configures_pool program wait_create created pid _ cont at_call values arg cap sid view
     (Vptr b Ptrofs.zero) (run_args * (capacity * R)) pa pb ca cb
     Linked Created AtCreate eq_refl CreateMap CreateSync Bounds PV PA Setup)
    as (wait_set & configured & at_reply & ToSet & ConfiguredEvent & IPC & Lock & AtReply & SetMap & SetSync & _ & InitResult).
  assert (app_pred (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) *
    (run_args * (capacity * (pool * R)))) (m_phi at_reply)) as FreeFrame.
  { eapply WritevMemory.use_derives; [|exact InitResult]. unfold pool. cancel. }
  destruct (IpcCreateReturn.ipc_create_returns_semid program configured pid _ cont at_reply values arg cap sid view _
    Linked AtReply eq_refl SetMap SetSync PV PA FreeFrame)
    as (returned & ret & ToReturn & AtReturn & RetMap & RetSet & RetUndo & RetSync & _ & _ & _ & _ & _ & RetFrame).
  destruct (MainIpcReturn.main_stores_semid_and_calls_children program returned pid _ k le te run cfg reaped b cap sid old ret view _
    Linked Run Config Reaped Children Sid Separate AtReturn eq_refl RetMap RetSync RetFrame)
    as (after & ready & ToChildren & AtChildren & LastMap & LastSet & LastUndo & LastSync & _ & _ & _ & LastFrame).
  assert (ToMain : ProcessSequential.scheduled_c_steps (globalenv program) pid configured after).
  { apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; eassumption. }
  exists wait_create, created, wait_set, configured, after, ready, view. split; [exact ToCreate |].
  split; [eapply stock_event_on_file_host; eassumption |].
    split; [eapply ProcessLinuxFile.ordinary_c_steps_schedule_with_file; eassumption |].
    split; [eapply stock_event_on_file_host; eassumption |].
    split; [eapply ProcessLinuxFile.ordinary_c_steps_schedule_with_file; eassumption |].
    split; [exact AtChildren |]. split; [congruence |].
    split; [eapply mutex_preserved_by_local_tail with (before := configured); [congruence | congruence | exact Lock] |].
    split; [exact LastMap |]. split; [exact Block |]. split; [exact LastSync | exact LastFrame].
Qed.
