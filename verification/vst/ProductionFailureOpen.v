From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Clightdefs Cop Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight ProcessCore ProductionExecution ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigActors ConfigHeapCalls ConfigOwned ConfigReadCaller
  ConfigReadPrefix ConfigReadState ConfigTask ConfigWords InitialMemoryFrame MainCleanupEntry MainCleanupTrace MainClose MainInput
  MainIpcReturn MainMmap MainReadParser MmapGuard ProductionComposition ProductionConfigDestroy ProductionConfigStorage ProductionDiagnostics
  ProductionMainRead ProductionReadOpen ProductionReaderBindings ProductionReaderClose ProductionReaderEnd ProductionReaderLine
  ProductionReaderStart ProgramLink WritevMemory.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope logic_derives.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
From SemFlow Require Import ProductionMainReject ProductionMainOutput ProductionOpenChoice.
From SemFlow Require MainMapRequest ProductionStartupFrame ProductionSignalSetup ProductionMainSignal ProductionMainMap
  ConfigNumber ConfigLibc ProcessInputClose ProductionTraceStorage.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation dry := InitialMemoryFrame.dry_slice.
Local Notation ptr b := (Vptr b Ptrofs.zero).
From SemFlow Require Import ProductionEmptyCleanup ProductionFailureInput ProductionMainSignal.
From SemFlow Require ConfigReadEOF ProcessDiagnostics ProductionPublicText ProductionOutputGuard ProductionSignalSetup.

Definition output_context program call conf records run ep le regs ready info n :=
  exists (te : temp_env) (cfg action : block) (before original : mem) (parsed : juicy_mem)
    (errno : int) (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry),
    let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    let ids := ConfigReadState.phase_ids phase in
    let gv := ProductionReaderBindings.parser_globals program in
    PTree.get _config le = Some (cfg, MainInput.t_config) /\ PTree.get _input_info le = Some (info, MainInput.t_stat) /\
    PTree.get _action le = Some (action, ProductionSignalSetup.action_type) /\
    ClightStackInit.stack_frame (globalenv program) ProductionMainRead.main_types le before original /\
    ClightStackInit.stack_blocks_disjoint le /\ ProductionMainRead.main_cleanup_initialized le te original /\
    sigchld_configured (at_state run n) = true /\
    Mem.mem_access ready = Mem.mem_access (m_dry parsed) /\
    Mem.unchanged_on (fun peer pos => peer = action -> ~ (0 <= pos < 152)) (m_dry parsed) ready /\
    PTree.get _result regs = Some (Vint Int.one) /\
    disk_input (at_state run n) = input_image call /\ disk_output (at_state run n) = output_image call /\
    input_stream (libc (at_state run n)) = None /\ output_handle (at_state run n) = None /\
    allocations (libc (at_state run n)) = ids /\ ConfigHeapCalls.heap_matches ids parsed /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
    (ConfigOwned.heap_ids ids * (fold_right_sepcon (ProductionReaderLine.reader_result_cells (ptr cfg) gv phase None) *
      (ConfigNumber.errno_at ep errno * (ProductionTraceStorage.trace_storage ep * (ProductionConfigStorage.initial_config_padding cfg *
        (ProductionReaderStart.main_caller_storage (globalenv program) le original * TT))))))%logic (m_phi parsed) /\
    ProductionPublicText.public_inputs program cfg tasks ep ready /\
    ProductionOutputGuard.stat_loads ready info (input_attributes call) /\
    (forall b ofs, ep = Vptr b ofs -> Mem.valid_block before b) /\ ProductionReadOpen.input_open_observed call run /\
    exists log, ProductionReaderStart.parser_channel program run before ep log /\
      (ConfigReadEOF.stderr_cell gv (ProcessDiagnostics.stderr_pointer log) * TT)%logic (m_phi parsed).

Definition stat_entry program call conf records run :=
  exists ep le regs ready info n path ofs,
    output_context program call conf records run ep le regs ready info n /\
    c_string_at ready (Vptr path ofs) (output_path call) /\ (forall pos, ep <> Vptr path pos) /\
    output_at_stat call run ep (main_output_cont le (PTree.set _t'29 (Vptr path ofs) regs)) ready info path ofs n.

Local Lemma heap_frame ids parsed jm P :
  ConfigHeapCalls.heap_matches ids parsed -> ghost_of (m_phi jm) = ghost_of (m_phi parsed) ->
  Mem.unchanged_on P (m_dry parsed) (m_dry jm) -> ConfigHeapCalls.heap_matches ids jm.
Proof.
  intros (Oracle & Live & Distinct) Ghost Same. split; [now rewrite Ghost|]. split; [|exact Distinct].
  unfold ConfigLibc.live_id_blocks in *. eapply Forall_impl; [|exact Live]. intros id Valid.
  eapply Mem.valid_block_unchanged_on; [exact Same|exact Valid].
Qed.

Lemma output_rejection_exit {ledger} points program call conf records run ep le regs ready info n path ofs j after :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_context program call conf records run ep le regs ready info n ->
  single_root_with ledger call ep (Returnstate (Vint Int.mone) (main_output_cont le (PTree.set _t'29 (Vptr path ofs) regs)) after) (at_state run j) ->
  disk_input (at_state run j) = disk_input (at_state run n) -> input_stream (libc (at_state run j)) = None ->
  allocations (libc (at_state run j)) = allocations (libc (at_state run n)) -> output_handle (at_state run j) = None ->
  Mem.unchanged_on (outside_errno_bytes ep) ready after ->
  (forall b pos kind, PMap.get b (Mem.mem_access after) pos kind = PMap.get b (Mem.mem_access ready) pos kind) ->
  empty_output_exit ledger call run ep j.
Proof.
  intros Link Exec Fair Context At In Shut Ids Clear Frame Perm.
  destruct Context as (te & cfg & action & before & original & parsed & errno & actors & tasks & Config & Info & Action &
    Stack & Distinct & Cleanup & Signal & Access & Memory & Status & Input & Output & Closed & NoOutput & Ledger & Heap & Prefix &
    Owned & Image & Stat & ErrOld & Opened & Channel).
  destruct (ProductionMainReject.main_cleanup_registers _ _ _ _ _ Stack Cleanup) as
    (rb & flag & Run & Flag & _).
  destruct (ProductionStartupFrame.caller_startup_slices program le original action rb flag info Link Action Run Flag Info)
    as (tail & Slices).
  assert (Separate : forall ofs, ep <> Vptr action ofs).
  { destruct (Stack _action ProductionSignalSetup.action_type eq_refl) as (a & Found & Fresh & _).
    rewrite Action in Found. injection Found as <-. intros pos Ptr. exact (Fresh (ErrOld _ _ Ptr)). }
  assert (Kept : Mem.unchanged_on (ProductionMainMap.startup_untouched action ep) (m_dry parsed) after).
  { eapply Mem.unchanged_on_trans with (m2 := ready).
    - eapply Mem.unchanged_on_implies; [exact Memory|]. intros b pos [Safe _] _. exact Safe.
    - eapply Mem.unchanged_on_implies; [exact Frame|]. intros b pos [_ Safe] _. exact Safe. }
  rewrite Access in Perm.
  set (phase := ConfigReadPrefix.AfterHeader conf records actors tasks) in *.
  set (ids := ConfigReadState.phase_ids phase) in *.
  set (gv := ProductionReaderBindings.parser_globals program) in *.
  set (rest := (ConfigOwned.heap_ids ids * (fold_right_sepcon (ProductionReaderLine.reader_result_cells (ptr cfg) gv phase None) *
    (ProductionConfigStorage.initial_config_padding cfg * (dry original Tsh (rb,0) 16 *
      (dry original Tsh (flag,0) 1 * (dry original Tsh (info,0) 128 * TT))))))%logic).
  assert (Preserve : ((ConfigNumber.errno_at ep errno * dry original Tsh (action,0) 152) * rest)%logic (m_phi parsed)).
  { unfold rest. rewrite <- ProductionEmptyCleanup.room. eapply WritevMemory.use_derives; [|exact Owned].
    rewrite Slices. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (ProductionStartupFrame.startup_preserves_resources _ _ _ _ _ _ _ Separate Kept Perm Preserve)
    as (jm & eb & eo & Dry & _ & Ghost & _ & _ & Saved). subst after.
  assert (Caller : failure_caller program cfg action rb flag info original original phase (m_phi jm)).
  { unfold failure_caller, retained_stack. rewrite <- ProductionEmptyCleanup.room. rewrite <- ProductionEmptyCleanup.room at 1.
    eapply WritevMemory.use_derives; [|exact Saved]. unfold rest, ids, gv.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  exact (failed_output_destroys_config points program call run ep le te (PTree.set _t'29 (Vptr path ofs) regs) cfg action rb flag info
    before original phase jm j Link Exec Fair Config Info Action Run Flag Stack Distinct Cleanup
    ltac:(rewrite PTree.gso by discriminate; exact Status) Caller (heap_frame _ _ _ _ Heap Ghost Kept) Prefix Opened At
    (eq_trans Ids Ledger) (eq_trans In Input) Shut Clear).
Qed.

Lemma output_rejection_safe points program call conf records run ep le regs ready info n path ofs :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  output_context program call conf records run ep le regs ready info n ->
  output_rejected call run ep (main_output_cont le (PTree.set _t'29 (Vptr path ofs) regs)) ready n ->
  failure_result program (linux points) call run.
Proof.
  intros Link Exec Fair Context Reject. apply (rejected_read_safe _ _ _ _ Exec).
  destruct Reject as (j & after & Later & At & In & Out & Shut & Ids & Clear & Frame & Perm).
  destruct (output_rejection_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Context At In Shut Ids Clear Frame Perm)
    as (finish & final & _ & Returned & Final & Input & Disk & Closed & NoOutput & Empty & Opened & _).
  destruct Context as (te & cfg & action & before & original & parsed & errno & actors & tasks & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Output & _).
  exists finish,ep,final. rewrite Disk,Out,Output. exact (conj Returned (conj Final (conj Input (conj eq_refl
    (conj Closed (conj NoOutput (conj Empty (or_intror Opened)))))))).
Qed.

Theorem signal_open_choice points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  signal_entry program call conf records run ->
  failure_result program (linux points) call run \/ stat_entry program call conf records run.
Proof.
  intros Link Exec Fair Start.
  destruct Start as (entry & cleared & installed & n & ep & le & te & cfg & info & action & before & original & parsed &
    regs & ready & file & log & errno & actors & tasks & wb & label & fmt & close_label & _ & _ & _ & _ & _ &
    Config & Info & Action & Stack & Distinct & Cleanup & Root & Signal & Access & Memory & CallerRegs &
    Input & Output & Closed & NoOutput & Ledger & Heap & Prefix & Owned & Image & Stat &
    (table & offset & path & ofs & Arg & _ & _ & Apart) & ErrOld & Opened & Channel).
  assert (Context : output_context program call conf records run ep le regs ready info n).
  { exists te,cfg,action,before,original,parsed,errno,actors,tasks. cbn zeta.
    refine (conj Config (conj Info (conj Action (conj Stack (conj Distinct (conj Cleanup (conj Signal (conj Access
      (conj Memory (conj _ (conj Input (conj Output (conj Closed (conj NoOutput (conj Ledger (conj Heap (conj Prefix
        (conj _ (conj Image (conj Stat (conj ErrOld (conj Opened _)))))))))))))))))))))).
    - rewrite (CallerRegs _ (or_intror (or_intror eq_refl))). exact (ProductionMainRead.main_cleanup_result _ _ _ Cleanup).
    - rewrite <- ProductionEmptyCleanup.room. eapply WritevMemory.use_derives; [|exact Owned].
      unfold ProductionReaderClose.caller_after_close_resources, ProductionReaderClose.caller_config_frame.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
    - exists log. split; [exact Channel|]. rewrite <- ProductionEmptyCleanup.room. eapply WritevMemory.use_derives; [|exact Owned].
      unfold ProductionReaderClose.caller_after_close_resources, ProductionReaderClose.caller_config_frame.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (fair_output_choice points program call run ep le regs table offset path ofs info ready n Link Exec Fair Root
    (ProductionMainRead.main_cleanup_layout _ _ _ Cleanup) Info Arg Apart Closed NoOutput) as [Failed|OpenedFd].
  - left. exact (output_rejection_safe _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Context Failed).
  - right. exists ep,le,regs,ready,info,n,path,ofs. exact (conj Context (conj (proj2 (proj2 Arg)) (conj Apart OpenedFd))).
Qed.

Theorem failures_after_open points :
  (forall program call conf records run, ProgramLink.linked = Some program ->
    execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
    failure_seen run -> ProductionComposition.valid_invocation call conf records ->
    stat_entry program call conf records run -> failure_result program (linux points) call run) ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intro Next. apply failures_after_input. intros program call conf records run Link Exec Allowed Failed Valid Signal.
  destruct (signal_open_choice _ _ _ _ _ _ Link Exec (proj1 Allowed) Signal) as [Done|At].
  - exact Done.
  - exact (Next _ _ _ _ _ Link Exec Allowed Failed Valid At).
Qed.
