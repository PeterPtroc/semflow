From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainCleanupEntry MainCleanupTrace ProductionExecution ProductionRootKernel
  ProductionStartupFrame ProductionMainChildren ProductionCleanupRoot ProductionCleanupWarning ProductionCleanupRemove
  ProductionFirstAbort ProductionAbortReturn ProductionInitializeClosed ProductionCleanupPaths ProductionCollectLoop
  ProductionCollectFinish ProductionReportReturn ProductionStartupLedger ProductionUnmap ProductionWriteSite.
From SemFlow Require ConfigReadPrefix ConfigReadState ConfigOwned Input MainBufferEntry MainClose MainIpcEntry MainIpcReturn MainMmap
  MainTraceInit MainReapProducer MainSharedInit MainWait ProductionDiagnostics ProductionLiveSet ProductionMainRead
  ProductionMainSignal ProductionMainStack ProductionSoloIO ProgramLink SharedInit TraceEvent TraceLockedEntry WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).

(* Only the caller fields of the collection frame are used after the child
   stack has gone away. The three released addresses are immaterial. *)
Lemma abort_reads jm b le (regs : temp_env) rb cfg flag eb eo sid conf actors tasks :
  abort_cells b le rb cfg flag eb eo sid conf actors tasks true (m_phi jm) ->
  (TraceEvent.semid_cell sid (ptr rb) * TT)%logic (m_phi jm) /\
  (MainReapFinish.reaped_flag flag true * (TraceLockedEntry.trace_shared_cell (ptr rb) b * TT))%logic (m_phi jm).
Proof.
  intro Own. set (k := MainIpcReturn.children_cont outer le regs b (Input.capacity conf) sid).
  set (c := collector k rb cfg flag b rb rb rb eb eo).
  apply (cleanup_cells c sid conf actors tasks jm).
  unfold main_owned,caller_post. rewrite <- ProductionMainStack.room.
  eapply WritevMemory.use_derives; [|exact Own]. unfold c,collector_errno,k,abort_cells,cleanup_owned,failure_cells.
  cbn [caller flag_addr shared_addr config_addr run_addr errno_addr errno_offset main_env MainIpcReturn.children_cont call_cont].
  cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Definition empty_trace call conf records run :=
  exists n view jm le te rb cfg flag eb eo sid fd actors tasks,
    let b := shared_block view in let s := at_state run n in let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
    write_site call s view (Vptr eb eo) fd [] (Callstate (Ctypes.Internal trace_write_func) [ptr b; Vint fd]
      (cleanup_trace_cont outer le te b) (m_dry jm)) s /\
    import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\ mapped_length view = SharedInit.shared_size /\
    no_children (acquired_resources s) /\ aliased_paths call = false /\ (cleanup_available run -> semaphore_set (host_of s) = None) /\
    output_handle s = Some (output_descriptor (root_pid call) fd) /\ allocations (libc s) = ConfigReadState.phase_ids phase /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\ NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
    (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
    main_layout le /\ PTree.get _run le = Some (rb,MainClose.t_run) /\ PTree.get _config le = Some (cfg,MainClose.t_config) /\
    PTree.get _all_reaped le = Some (flag,tbool) /\ PTree.get _output_fd te = Some (Vint fd) /\ failed_result te /\
    rb <> b /\ cfg <> b /\ flag <> b /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    abort_cells b le rb cfg flag eb eo sid conf actors tasks true (m_phi jm).

Theorem empty_return_trace points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> empty_return call conf records run ->
  empty_trace call conf records run.
Proof.
  intros Link Exec Fair (n & w & view & jm & le & regs & rb & cfg & flag & eb & eo & sid & actors & tasks &
    At & Only & Map & Sync & Context & Own).
  destruct Context as (Empty & Length & Distinct & Disk & (fd & Fd & Handle & Active) & Ids & Prefix & Unique & Apart &
    Layout & Run & Config & Flag & Failed & R & C & B & Private & Align & Bound & SetAt).
  set (b := shared_block view) in *. set (cap := Input.capacity conf).
  set (te := failure_temps outer le regs b cap sid).
  destruct (abort_reads _ _ _ regs _ _ _ _ _ _ _ _ _ Own) as (Semid & _).
  pose proof (ProductionLiveSet.live_set_id _ _ _ _ _ _ _ Exec SetAt) as Sid.
  pose proof (linked_main_enters_ipc_remove_after_failure program outer le regs rb b cap sid jm TT Link Run
    (ProductionMainSignal.main_global_slot le MainCleanupEntry.remove_symbol Layout eq_refl) Sid Semid) as Start.
  pose proof (MainReapProducer.unchanged_trans _ _ _ _ Start (linked_ipc_remove_requests_semctl program _ _ _ Link)) as Path.
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair (attached_cleanup _ _ _ _ _ _ At Only Map) Sync Path)
    as (i & _ & Request & First).
  assert (Result : failed_result te /\ PTree.get _output_fd te = Some (Vint fd)).
  { unfold failed_result. cbv beta iota delta [te failure_temps MainIpcReturn.returned_temps MainIpcEntry.create_cont
      MainTraceInit.trace_init_temps MainBufferEntry.captured_init_temps MainMmap.tested_temp MainMmap.saved_temp].
    repeat rewrite PTree.gso by discriminate. exact (conj Failed Fd). }
  destruct (cleanup_control _ _ First) as (A & Sem).
  destruct (fair_failed_remove _ _ _ _ view eb eo le te sid _ jm _ i Link Exec Fair Layout (proj1 Result)
    Private Align Sync Own Request (eq_trans Sem SetAt))
    as (h & ready & ts & _ & Removed & Import & Kept & Status & Out & Middle & Available).
  pose proof (eq_trans Out (proj2 Result)) as Descriptor.
  destruct (abort_reads _ _ _ regs _ _ _ _ _ _ _ _ _ Kept) as (_ & Shared).
  pose proof (write_reaped_trace program outer le ts rb flag b fd ready TT Link Run Flag
    (ProductionMainSignal.main_global_slot le MainCleanupTrace.trace_write_symbol Layout eq_refl) Descriptor Shared) as Trace.
  destruct (fair_cleanup_path _ _ _ _ _ _ _ _ _ Link Exec Fair Removed Import Trace)
    as (j & _ & (Call & Alone & View & Idle & Det & Closed) & Last).
  destruct (cleanup_control _ _ Last) as (Z & Same).
  destruct (join_writer_frame _ _ _ A (join_writer_frame _ _ _ Middle Z)) as (File & _ & Output & _ & Alloc & Ledger & H & _).
  exists j,view,ready,le,ts,rb,cfg,flag,eb,eo,sid,fd,actors,tasks. cbn zeta. fold b.
  split.
  - constructor; [now constructor|exact Alone|exact View|]. unfold ProductionSoloIO.written_frame.
    rewrite File,Output,Disk,Active. repeat split.
  - rewrite Ledger,H,Alloc,Same. exact (conj Import (conj Length (conj Empty (conj Distinct (conj Available
      (conj Handle (conj Ids (conj Prefix (conj Unique (conj Apart (conj Layout (conj Run (conj Config
        (conj Flag (conj Descriptor (conj Status (conj R (conj C (conj B (conj Private (conj Align Kept))))))))))))))))))))).
Qed.
