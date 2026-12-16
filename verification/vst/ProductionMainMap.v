From Coq Require Import List Lia Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require ProductionConfigImage ProductionPublicText.
From SemFlow Require ClightStackInit ConfigHeapCalls ConfigNumber ConfigOwned ConfigReadPrefix ConfigReadState ConfigWords
  MainClight MainInput MainMapRequest MainMmap MmapGuard Observation ProcessInputClose ProcessWritev ProductionClockFrame ProductionComposition
  ProductionConfigStorage ProductionDiagnostics ProductionFileOpen ProductionMainOutput ProductionMainRead ProductionMainSignal
  ProductionOutputFile ProductionProgress ProductionReaderBindings ProductionReaderClose ProductionReaderEntry ProductionReaderStart
  ProductionRuntimeInvariant ProductionSignalSetup ProgramLink SharedInit WritevMemory.
Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric Mem.alloc.

Local Lemma temporary_slot_access m allocated slot last after :
  Mem.alloc m 0 128 = (allocated, slot) -> Mem.mem_access last = Mem.mem_access allocated ->
  Mem.free last slot 0 128 = Some after ->
  forall b ofs k, PMap.get b (Mem.mem_access after) ofs k = PMap.get b (Mem.mem_access m) ofs k.
Proof.
  intros Alloc Access Freed b ofs k.
  rewrite (Mem.free_result _ _ _ _ _ Freed). unfold Mem.unchecked_free. cbn [Mem.mem_access].
  rewrite Access. unfold Mem.alloc in Alloc. injection Alloc as <- <-. cbn [Mem.mem_access].
  rewrite PMap.gsspec. destruct (peq b (Mem.nextblock m)) as [->|Other]; [|now rewrite PMap.gso].
  rewrite PMap.gss, Mem.nextblock_noaccess by apply Plt_strict.
  destruct (zle 0 ofs && zlt ofs 128)%bool; reflexivity.
Qed.

Definition startup_untouched action ep b pos :=
  (b = action -> ~ (0 <= pos < 152)) /\ ProductionMainOutput.outside_errno_bytes ep b pos.

Theorem fair_valid_input_requests_mmap points program call conf records run :
  let ext := ProductionDiagnostics.linux_integration points in
  execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.valid_invocation call conf records -> ProductionComposition.fault_free run ->
  exists (finish : nat) (ep : val) (le : env) (te regs : temp_env) (fd : int)
    (cfg action : block) (before original : mem) (parsed : juicy_mem) (ready : mem)
    (file : OpenInput) (log : ProcessDiagnostics.DiagnosticStream) (errno : int)
    (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (wb label fmt close_label : block),
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let ids := ConfigReadState.phase_ids phase in
    let gv := ProductionReaderBindings.parser_globals program in
    let keep := ((ProductionTraceStorage.trace_storage ep * ProductionConfigStorage.initial_config_padding cfg) *
      (ProductionReaderStart.main_caller_storage (globalenv program) le original * TT))%logic in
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
    Mem.unchanged_on (startup_untouched action ep) (m_dry parsed) ready /\
    (forall b ofs k, PMap.get b (Mem.mem_access ready) ofs k = PMap.get b (Mem.mem_access (m_dry parsed)) ofs k) /\
    ProductionPublicText.public_inputs program cfg tasks ep ready /\
    (ProcessInputClose.closed_input_at 0 (stream_state file) * (ConfigOwned.heap_ids ids *
      (ConfigNumber.errno_at ep errno * (cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero) *
        ProductionReaderClose.caller_after_close_resources (Vptr cfg Ptrofs.zero) gv phase None log 1 wb label fmt keep))))%logic (m_phi parsed).
Proof.
  cbn zeta. intros Exec Allowed Valid Healthy.
  assert (Linked : ProgramLink.linked = Some program).
  { destruct (proj1 Exec) as [_ (globals & memory & main & fn & argv & err & cell & Link & _)]; exact Link. }
  destruct (ProductionMainSignal.fair_valid_input_installs_sigchld points program call conf records run Exec Allowed Valid Healthy)
    as (entry & cleared & installed & startup & ep & le & te & cfg & info & action & before & original & parsed &
      regs & ready & file & log & errno & actors & tasks & wb & label & fmt & close_label & _ & _ & _ & _ & _ &
      Config & Info & Action & Stack & Disjoint & Cleanup & AtStartup & Signal & SigAccess & SigMemory & CallerRegs &
      In & _ & Closed & NoHandle & Ids & Heap & Prefix & Owned & Image & Stat & (table & offset & path & ofs & Argument & _) & ErrOld & _).
  pose proof (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup) as Layout.
  assert (MmapGlobal : PTree.get MainClight._mmap le = None)
    by (eapply ProductionMainSignal.main_global_slot; [exact Layout|reflexivity]).
  assert (InfoFresh : ~ Mem.valid_block before info).
  { pose proof (Layout MainClight._input_info) as InfoType. rewrite Info in InfoType. symmetry in InfoType.
    destruct (Stack _ _ InfoType) as (b & Found & Fresh & _).
    rewrite Info in Found. injection Found as <-. exact Fresh. }
  assert (InfoOutside : ProductionFileOpen.outside_errno ep info).
  { intros position At. exact (InfoFresh (ErrOld _ _ At)). }
  assert (ErrOwned : (ConfigNumber.errno_at ep errno * TT)%logic (m_phi parsed)).
  { eapply WritevMemory.use_derives; [|exact Owned].
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (ProductionReaderEntry.errno_owned_access _ _ _ _ ErrOwned) as (_ & err_block & err_offset & ErrAddress & Access).
  assert (ErrValid : forall b pos, ep = Vptr b pos -> Mem.valid_block ready b).
  { intros b pos At. rewrite ErrAddress in At. injection At as <- _.
    eapply Mem.valid_block_unchanged_on; [exact SigMemory|].
    exact (Mem.perm_valid_block _ _ _ _ _ (proj1 Access (Ptrofs.unsigned err_offset) ltac:(cbn; lia))). }
  destruct (ProductionMainOutput.fair_main_output_reaches_truncate points program call run ep le regs table offset path ofs
    info ready startup Linked Exec Allowed Healthy AtStartup Layout Info Argument Stat ErrValid InfoOutside Closed NoHandle)
    as (truncate & fd & slot & temps & memory & _ & AtTruncate & Fd & Nonnegative & Regular & Distinct & Handle &
      Writable & Fresh & (allocated & Alloc & OpenAccess) & OpenImage & OpenMemory & OpenInput & OpenLibc & OpenSignal).
  assert (StillClosed : input_stream (libc (at_state run truncate)) = None) by now rewrite OpenLibc.
  set (caller := PTree.set MainClight._t'29 (Vptr path ofs) regs) in *.
  destruct (ProductionMainOutput.fair_truncate_returns_and_requests_mmap points program call run ep fd slot temps le caller memory
    truncate Linked Exec Allowed Healthy AtTruncate Fd Nonnegative MmapGlobal Regular Distinct Handle StillClosed Writable)
    as (truncated & finish & after & _ & _ & _ & AtMmap & TruncateImage & TruncateMemory & (last & LastAccess & Freed) &
      KeptInput & EmptyOutput & KeptLibc & KeptSignal & KeptHandle).
  pose proof (temporary_slot_access _ _ _ _ _ Alloc (eq_trans LastAccess OpenAccess) Freed) as KeptAccess.
  rewrite SigAccess in KeptAccess.
  assert (KeptMemory : Mem.unchanged_on (startup_untouched action ep) (m_dry parsed) after).
  { eapply Mem.unchanged_on_trans with (m2 := ready).
    - eapply Mem.unchanged_on_implies; [exact SigMemory|]. intros b pos [Safe _] _. exact Safe.
    - eapply Mem.unchanged_on_implies.
      + exact (Mem.unchanged_on_trans _ _ _ _ OpenMemory TruncateMemory).
      + intros b pos [_ Outside] Old. split; [exact Outside|]. intros ->. contradiction. }
  assert (Result : PTree.get MainClight._result (ProductionMainOutput.main_output_regs caller fd) = Some (Vint Int.one)).
  { unfold ProductionMainOutput.main_output_regs, caller. repeat rewrite PTree.gso by discriminate.
    rewrite (CallerRegs _ (or_intror (or_intror eq_refl))).
    exact (ProductionMainRead.main_cleanup_result _ _ _ Cleanup). }
  assert (NoSet : semaphore_set (host_of (at_state run finish)) = None).
  { destruct (semaphore_set (host_of (at_state run finish))) as [[sid values]|] eqn:Semaphores; [|reflexivity].
    exfalso. set (resource := Observation.resource Observation.SemaphoreSet (Z.to_nat (Int.unsigned sid))).
    assert (Kind : Observation.is_child_or_ipc resource) by (now right; left).
    assert (Live : List.In resource (live_resources call (at_state run finish))).
    { unfold live_resources. rewrite Semaphores. apply in_or_app. right. now left. }
    apply (root_input_ledger _ _ _ _ AtMmap resource); [|exact Kind].
    eapply ProductionRuntimeInvariant.linux_reachable_registers_live_ipc; [|exact Live|exact Kind].
    now apply (execution_reaches_states _ _ _ _ Exec). }
  exists finish, ep, le, te, (ProductionMainOutput.main_output_regs caller fd), fd, cfg, action, before, original, parsed, after,
    file, log, errno, actors, tasks, wb, label, fmt, close_label. cbn zeta.
  rewrite KeptSignal, OpenSignal, KeptInput, OpenInput, KeptLibc, OpenLibc.
  refine (conj AtMmap (conj Config (conj Action (conj Stack (conj Disjoint (conj Cleanup
    (conj ErrOld (conj (PTree.gss _ _ _) (conj Result _))))))))).
  pose proof (ProductionPublicText.public_inputs_frame _ _ _ _ _ _ Image
    (ProductionConfigImage.image_join _ _ _ OpenImage TruncateImage)) as Preserved.
  exact (conj Distinct (conj Signal (conj In (conj EmptyOutput (conj Closed (conj NoSet (conj KeptHandle
    (conj Ids (conj Heap (conj Prefix (conj KeptMemory (conj KeptAccess (conj Preserved Owned))))))))))))).
Qed.

Local Notation waiting := MainMapRequest.waiting_for_mmap.
Local Notation at_clock := ProductionClockFrame.at_clock.

Local Lemma mmap_has_provisioned_reply points program call ep ledger writer k le te m s :
  ProgramLink.linked = Some program -> single_root_with_writer ledger writer call ep (waiting k le te m) s ->
  pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s.
Proof.
  intros Linked Root.
  set (size := SharedInit.shared_size).
  set (bytes := SharedInit.zero_bytes size).
  destruct (Mem.alloc m 0 size) as (allocated & base) eqn:Alloc.
  assert (Length : Z.of_nat (List.length bytes) = size).
  { unfold bytes, SharedInit.zero_bytes. rewrite repeat_length, Z2Nat.id; [reflexivity|].
    unfold size. vm_compute; discriminate. }
  destruct (Mem.range_perm_storebytes allocated base 0 bytes) as (ready & Clear).
  { rewrite Length. intros i Range. apply Mem.perm_implies with (p1 := Freeable); [|constructor].
    eapply Mem.perm_alloc_2; [exact Alloc|exact Range]. }
  assert (Export : export_shared (Some (shared_view base bytes)) ready = Some (Some (shared_view base bytes))).
  { cbn [export_shared shared_block shared_bytes]. now rewrite (Mem.loadbytes_storebytes_same _ _ _ _ _ Clear). }
  set (p := process None ep (Running (waiting k le te m))).
  set (local := update_life
    (host (processes (host_of s)) (Some (shared_view base bytes)) (semaphore_set (host_of s)) (adjustments (host_of s)))
    (root_pid call) p (Running (MainMmap.mmap_replied k le te ready (Vptr base Ptrofs.zero)))).
  assert (Schedule : production_fragment_step MmapGuard.linux_step (host_of s) (root_pid call) (Mapped base size) local).
  { exists program. split; [exact Linked|]. unfold local.
    eapply Scheduled with (original := waiting k le te m) (synchronized := m)
      (w' := replace_mapping (host_of s) (shared_view base bytes)).
    - unfold p, current_process. rewrite (root_processes _ _ _ _ Root). apply PTree.gss.
    - reflexivity.
    - now rewrite (root_no_mapping _ _ _ _ Root).
    - unfold waiting, MainMapRequest.mmap_external, MainMapRequest.mmap_values, MainMmap.mmap_replied.
      pose proof MainMapRequest.mmap_argument_size as Size. change (Int64.unsigned MainMapRequest.mmap_length = size) in Size.
      apply ReduceSharedMap with (allocated := allocated).
      + exact (root_no_mapping _ _ _ _ Root).
      + rewrite Size. unfold size. vm_compute; reflexivity.
      + now rewrite Size.
      + rewrite Size. exact Clear.
    - exact Export. }
  set (when := timed_host local (monotonic_now (runtime s)) (pending_sleeps (runtime s))).
  exists (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (Mapped base size))),
    (project_kernel (ProductionDiagnostics.linux_integration points) s
      (ProcessAction (root_pid call) (Mapped base size)) when).
  split; [reflexivity|]. apply ProductionKernel.
  rewrite ProductionClockFrame.runtime_for_unmapped by exact (root_no_mapping _ _ _ _ Root).
  pose proof (root_no_timer _ _ _ _ Root) as Idle.
  unfold when, host_of in *. destruct (runtime s).
  apply ScheduleOrdinary; [|exact Schedule].
  cbn in Idle. rewrite Idle. apply PTree.gempty.
Qed.

Local Lemma mmap_external_excluded ledger writer points program call ep k le te m s pid reply after :
  single_root_with_writer ledger writer call ep (waiting k le te m) s ->
  input_stream (libc s) = None ->
  ~ external_call (ProductionDiagnostics.linux_integration points) program pid reply s after.
Proof.
  intros Root Closed Call.
  assert (Actual : forall p st, current_process s pid = Some p -> life p = Running st -> st = waiting k le te m).
  { intros p st Present Live.
    unfold current_process in Present. rewrite (root_processes _ _ _ _ Root) in Present.
    destruct (Pos.eq_dec pid (root_pid call)) as [->|Other].
    - rewrite PTree.gss in Present. injection Present as <-. now injection Live.
    - rewrite PTree.gso, PTree.gempty in Present by exact Other. discriminate Present. }
  destruct (ProductionMainSignal.linux_external_at_startup_or_mmap _ _ _ _ _ _
    ltac:(intros p st Present Live; rewrite (Actual p st Present Live); reflexivity) Closed
    (root_no_mapping _ _ _ _ Root) Call) as [Signal | Output].
  - inversion Signal as [before who p st synced code next view configured Owner Present Live Imported Reply Exported]; subst.
    rewrite (Actual _ _ Present Live) in Reply. inversion Reply.
  - inversion Output as [before who code p st synced next view effects Present Live Imported Reply Exported]; subst.
    rewrite (Actual _ _ Present Live) in Reply. inversion Reply.
Qed.

Local Lemma mmap_phase_step ledger writer points program call ep k le te m s event after :
  ProgramLink.linked = Some program ->
  single_root_with_writer ledger writer call ep (waiting k le te m) s -> input_stream (libc s) = None ->
  production_step program (ProductionDiagnostics.linux_integration points) s event after ->
  (exists future, event = ProductionExecution.KernelEvent Tick /\ after = at_clock s future) \/
  (exists kind local,
    event = ProductionExecution.KernelEvent (ProcessAction (root_pid call) kind) /\
    clight_production_fragment (host_of s) (root_pid call) kind local /\
    after = project_kernel (ProductionDiagnostics.linux_integration points) s (ProcessAction (root_pid call) kind)
      (timed_host local (monotonic_now (runtime s)) (pending_sleeps (runtime s)))).
Proof.
  intros Linked Root Closed Step.
  pose proof (root_no_mapping _ _ _ _ Root) as Unmapped.
  pose proof (root_no_timer _ _ _ _ Root) as NoSleep.
  assert (Present : forall pid p, current_process s pid = Some p ->
    pid = root_pid call /\ p = process None ep (Running (waiting k le te m))).
  { intros pid p Found. unfold current_process in Found.
    rewrite (root_processes _ _ _ _ Root) in Found.
    destruct (Pos.eq_dec pid (root_pid call)) as [->|Other].
    - rewrite PTree.gss in Found. injection Found as <-. now split.
    - rewrite PTree.gso, PTree.gempty in Found by exact Other. discriminate Found. }
  inversion Step as [before timed local Timed | before out local output result Open Write |
    before result who reply pr ef args ret cc operands cont memory Found Live Idle Clock External |
    before who pr st Pending Other Found Parent Live]; subst before.
  - rewrite ProductionClockFrame.runtime_for_unmapped in Timed by exact Unmapped.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [host now requests future Advances | host now requests kind pid target Idle Move |
      host now requests pid p source synced req Idle Found Live Imported Enter |
      host now requests pid p source synced req wake next view Ticket Found Live Imported Wake Exported].
    all: assert (SameHost : host = host_of s) by (unfold host_of; now rewrite <- Runtime); subst host.
    + left. exists future. split; [reflexivity|].
      change (project_kernel (ProductionDiagnostics.linux_integration points) s Tick
        (timed_host (host_of s) future requests) = at_clock s future).
      replace requests with (pending_sleeps (runtime s)) by now rewrite <- Runtime.
      exact (ProductionClockFrame.tick_only_changes_clock _ _ _ Unmapped).
    + destruct Move as (actual & Link & Schedule). assert (actual = program) as -> by congruence.
      inversion Schedule as [orig effects who p st synced op lifetime view Found Live Imported Reduce Export]; subst.
      destruct (Present _ _ Found) as (-> & ->).
      cbn [life] in Live. injection Live as <-.
      rewrite Unmapped in Imported. cbn [import_shared] in Imported. injection Imported as <-.
      change (with_mem (waiting k le te m) m) with (waiting k le te m) in Reduce.
      inversion Reduce; subst; try solve [exfalso; assumption].
      all: right; eexists _, _; split; [reflexivity|]; split.
      all: try solve [rewrite <- Runtime; reflexivity].
      all: exists program; split; [exact Linked|].
      all: eapply Scheduled with (original := waiting k le te m) (synchronized := m);
        [exact Found|reflexivity|now rewrite Unmapped| |exact Export].
      * apply ReduceSharedMap with (allocated := allocated); assumption.
      * eapply ReduceSharedMapFailure; eassumption.
    + destruct (Present _ _ Found) as (-> & ->). cbn [life] in Live. injection Live as <-.
      rewrite Unmapped in Imported. cbn [import_shared] in Imported. injection Imported as <-. inversion Enter.
    + rewrite <- Runtime in NoSleep. cbn in NoSleep. rewrite NoSleep, PTree.gempty in Ticket. discriminate Ticket.
  - exfalso. eapply single_root_excludes_writev; [exact Root|discriminate|exact Write].
  - exfalso. eapply mmap_external_excluded; eassumption.
  - destruct (Present _ _ Found) as (-> & _). now rewrite (root_invocation _ _ _ _ Root) in Other.
Qed.

Theorem fair_mmap_takes_kernel_reply ledger writer points program call run ep k le te m n :
  let ext := ProductionDiagnostics.linux_integration points in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  single_root_with_writer ledger writer call ep (waiting k le te m) (at_state run n) ->
  input_stream (libc (at_state run n)) = None ->
  exists j kind local,
    (n <= j)%nat /\ single_root_with_writer ledger writer call ep (waiting k le te m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) kind)) /\
    clight_production_fragment (host_of (at_state run j)) (root_pid call) kind local /\
    at_state run (S j) = project_kernel ext (at_state run j) (ProcessAction (root_pid call) kind)
      (timed_host local (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))).
Proof.
  cbn zeta. intros Linked Exec Fair Root Closed.
  set (phase := fun s => single_root_with_writer ledger writer call ep (waiting k le te m) s /\
    input_stream (libc s) = None /\ single_root_resources (at_state run n) s).
  assert (Initial : phase (at_state run n)).
  { split; [exact Root|]. split; [exact Closed|]. unfold single_root_resources. repeat split. }
  assert (Enabled : forall s, phase s -> ~ returned call s /\
      pid_enabled program (ProductionDiagnostics.linux_integration points) (root_pid call) s).
  { intros s (Here & _). split.
    - intros (status & p & memory & Found & _ & Live).
      unfold current_process in Found. rewrite (root_processes _ _ _ _ Here), PTree.gss in Found.
      injection Found as <-. discriminate Live.
    - exact (mmap_has_provisioned_reply _ _ _ _ _ _ _ _ _ _ _ Linked Here). }
  assert (Stutter : forall s event next, phase s ->
    production_step program (ProductionDiagnostics.linux_integration points) s event next ->
    event_process event <> Some (root_pid call) -> phase next).
  { intros s event next (Here & Stream & Frame) Step Other.
    destruct (mmap_phase_step ledger writer points program call ep k le te m s event next Linked Here Stream Step)
      as [(future & -> & ->) | (kind & local & -> & _)]; [|contradiction Other; reflexivity].
    split; [now destruct Here; constructor|]. exact (conj Stream Frame). }
  destruct (ProductionProgress.fair_phase_selects_process _ _ _ _ _ _ phase Exec Fair Initial Enabled Stutter)
    as (j & event & Later & (Here & Stream & Frame) & Action & Selected & Step).
  destruct (mmap_phase_step ledger writer points program call ep k le te m (at_state run j) event
    (at_state run (S j)) Linked Here Stream Step)
    as [(future & -> & _) | (kind & local & -> & Move & Projected)]; [discriminate Selected|].
  exists j, kind, local. exact (conj Later (conj Here (conj Frame (conj Action (conj Move Projected))))).
Qed.

Local Lemma mmap_fragment_is_mapping_or_failure program call ep ledger writer k le te m s kind local :
  ProgramLink.linked = Some program -> single_root_with_writer ledger writer call ep (waiting k le te m) s ->
  clight_production_fragment (host_of s) (root_pid call) kind local ->
  kind = MappingFailed \/ exists base, kind = Mapped base SharedInit.shared_size.
Proof.
  intros Linked Root (linked & Link & Schedule). assert (linked = program) as -> by congruence.
  inversion Schedule as [orig effects who p st synced op lifetime view Found Live Imported Reduce Export]; subst.
  unfold current_process in *. rewrite (root_processes _ _ _ _ Root), PTree.gss in Found.
  injection Found as <-. cbn [life] in Live. injection Live as <-.
  rewrite (root_no_mapping _ _ _ _ Root) in Imported. cbn [import_shared] in Imported. injection Imported as <-.
  change (with_mem (waiting k le te m) m) with (waiting k le te m) in Reduce.
  inversion Reduce; subst; try solve [exfalso; assumption]; [|now left].
  right. eexists. now rewrite MainMapRequest.mmap_argument_size.
Qed.

Theorem fair_mmap_reply_maps_shared ledger writer points program call run ep k le te m n :
  let ext := ProductionDiagnostics.linux_integration points in
  ProgramLink.linked = Some program -> execution program ext call run -> allowed_schedule program ext call run ->
  ProductionComposition.fault_free run ->
  single_root_with_writer ledger writer call ep (waiting k le te m) (at_state run n) ->
  input_stream (libc (at_state run n)) = None ->
  exists j base local,
    (n <= j)%nat /\ single_root_with_writer ledger writer call ep (waiting k le te m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) (Mapped base SharedInit.shared_size))) /\
    clight_production_fragment (host_of (at_state run j)) (root_pid call) (Mapped base SharedInit.shared_size) local /\
    at_state run (S j) = project_kernel ext (at_state run j) (ProcessAction (root_pid call) (Mapped base SharedInit.shared_size))
      (timed_host local (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))).
Proof.
  cbn zeta. intros Linked Exec Allowed Healthy Root Closed.
  destruct (fair_mmap_takes_kernel_reply ledger writer points program call run ep k le te m n
    Linked Exec (proj1 Allowed) Root Closed) as (j & kind & local & Later & Here & Frame & Action & Move & Projected).
  destruct (mmap_fragment_is_mapping_or_failure program call ep ledger writer k le te m (at_state run j) kind local
    Linked Here Move)
    as [-> | (base & ->)].
  - exfalso. apply Healthy. exists j, (ProductionExecution.KernelEvent (ProcessAction (root_pid call) MappingFailed)).
    exact (conj Action I).
  - exists j, base, local. exact (conj Later (conj Here (conj Frame (conj Action (conj Move Projected))))).
Qed.
