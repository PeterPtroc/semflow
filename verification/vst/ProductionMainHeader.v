From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionCleanupPaths ProductionCollectFinish ProductionCollectLoop
  ProductionTraceStorage ProductionHeaderBytes ProductionCsvTable ProductionExecution ProductionFairCollection ProductionHeaderPath ProductionMainReturn ProductionMainTrace
  ProductionOutputReady ProductionRootKernel ProductionSoloPath ProductionSpawn ProductionTimeline TraceWriteHeaderCall.
From SemFlow Require Input MainCleanupTrace MainReapFinish Observation ProductionComposition ProductionDiagnostics
  ProductionMainRead ProgramLink SharedInit TraceRecordProof WritevMemory.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Open Scope nat_scope.
Local Transparent mpred Nveric Sveric.

Definition main_frame c sid conf actors tasks :=
  (MainReapFinish.reaped_flag (flag_addr c) true * caller_post c sid conf actors tasks * TT)%logic.
Definition trace_cont c le regs conf sid := MainCleanupTrace.main_trace_cont
  (Kseq ProductionMainRead.main_tail Kstop) le regs (shared_addr c) (Input.capacity conf) sid.

Lemma main_trace_image program c sid conf actors tasks jm F : ProgramLink.linked = Some program ->
  (main_frame c sid conf actors tasks * F)%logic (m_phi jm) -> trace_image program (collector_errno c) (m_dry jm).
Proof.
  intros Linked Frame. apply storage_image with (F := TT); [exact Linked|].
  assert (Stored : (reserved_trace (shared_addr c) (collector_errno c) * TT)%logic (m_phi jm)).
  { assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Frame]. unfold main_frame, caller_post. cancel;
      apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct Stored as (r & rest & Join & (_ & Own) & _). exists r,rest. exact (conj Join (conj Own I)).
Qed.

Definition row_origin c sid conf actors tasks head text parts m :=
  exists before, main_frame c sid conf actors tasks (m_phi before) /\
    Mem.valid_block (m_dry before) (shared_addr c) /\
    Mem.range_perm m (shared_addr c) 0 SharedInit.shared_size Cur Freeable /\
    (forall a, Mem.valid_block (m_dry before) a -> Mem.valid_block m a) /\
    TraceWriteHeaderEntry.rows_fresh (m_dry before) m head text parts.

Theorem fair_main_header points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids last f i le regs fd u j jm bytes head text parts global,
    let s := at_state run j in let w := host_of s in let b := shared_addr c in let m := m_dry jm in
    let events := interval f start last in let k := trace_cont c le regs conf sid in
    ProductionMainTrace.cleanup_span points call run last u s /\
    launched program call run conf records c start finish n sid actors tasks ids /\
    ProductionPublicText.input_separation program (config_addr c) tasks (collector_errno c) /\
    row_origin c sid conf actors tasks head text parts m /\
    start <= last /\ last < u < j /\ saved_caller c le regs fd conf sid /\ sid <> Int.mone /\
    action_at run u = Some (ProductionExecution.KernelEvent (ProcessSleep.ProcessAction (root_pid call) SemaphoreRemoved)) /\
    attached_root call w s /\ root_alone call (collector_errno c) (at_header_write_all k (ptr b) fd head text parts m) w /\
    output_ready call fd tasks s /\ semaphore_set w = None /\ adjustments w = PTree.empty _ /\
    Genv.find_symbol (globalenv program) header_symbol = Some global /\ head <> b /\ text <> b /\ parts <> b /\
    header_owned head text parts global (main_frame c sid conf actors tasks) (m_phi jm) /\
    mapping w = Some (shared_view b bytes) /\ Z.of_nat (length bytes) = SharedInit.shared_size /\
    import_shared (mapping w) m = Some m /\ Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint i) /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records events) /\ Observation.normal_timeline conf records events /\
    csv_image program b (config_addr c) actors tasks m events i /\
    global <> head /\ global <> errno_addr c /\ header_readable m global.
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_main_trace _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & last & f & i & le & regs & fd & u & t & before & bytes &
      Clean & Launch & Apart & First & Time & Caller & Sid & Remove & Root & Alone & Output & Clear & Undo & Frame & Map & Size & Sync & Full & Count & Shape & Normal & Rows).
  assert (Live : Mem.valid_block (m_dry before) (shared_addr c)).
  { eapply Mem.perm_valid_block. exact (proj1 (Mem.load_valid_access _ _ _ _ _ Count) 788%Z ltac:(cbn; lia)). }
  rewrite Map in Sync.
  destruct (header_path program (trace_cont c le regs conf sid) _ fd before bytes (main_frame c sid conf actors tasks)
    Linked Live Sync Frame) as (head & text & parts & global & jm & Path & Symbol & New & Fresh & Text & Parts & Keep & Imported & Owned).
  assert (Image : trace_image program (collector_errno c) (m_dry before)).
  { eapply main_trace_image with (sid := sid) (conf := conf) (actors := actors) (tasks := tasks) (F := emp);
      [exact Linked|eapply WritevMemory.use_derives; [|exact Frame]; unfold main_frame; cancel]. }
  destruct (static_header _ _ _ _ _ Linked Image Symbol) as (ValidGlobal & Outside & Bytes).
  rewrite <- Map in Path.
  destruct (fair_solo_path _ _ _ _ _ _ _ _ _ Linked Exec (proj1 Allowed) Root Alone Path)
    as (j & after & _ & Later & Attached & Only & Ready & View & Empty & Reset).
  exists c,start,finish,n,sid,actors,tasks,ids,last,f,i,le,regs,fd,u,j,jm,bytes,head,text,parts,global.
  cbn zeta. rewrite (attached_host _ _ _ Attached).
  split.
  { eapply ProductionMainTrace.advance_cleanup; [exact Clean|].
    destruct Ready as (_ & _ & _ & _ & Acq & _). exact Acq. }
  split; [exact Launch|]. split; [exact Apart|]. split.
  { exists before. split; [exact Frame|]. split; [exact Live|]. split.
    { intros z Range. eapply Mem.perm_unchanged_on; [exact Keep|exact I|exact (Full z Range)]. }
    split; [|exact New].
    intros a A. eapply Mem.valid_block_unchanged_on; eassumption. }
  refine (conj First (conj _ (conj Caller (conj Sid (conj Remove (conj Attached (conj Only
    (conj (attached_ready _ _ _ _ _ Ready Output) (conj (eq_trans Empty Clear) (conj (eq_trans Reset Undo)
      (conj Symbol (conj _ (conj Text (conj Parts (conj Owned (conj (eq_trans View Map) (conj Size
        (conj _ (conj _ (conj Shape (conj Normal _))))))))))))))))))))).
  - lia.
  - intro Eq. rewrite Eq in Fresh. exact (Fresh Live).
  - now rewrite View, Map.
  - eapply Mem.load_unchanged_on; [exact Keep|intros; exact I|exact Count].
  - split.
    + eapply table_csv_image; [exact Launch|exact Valid|exact Normal|exact Rows|exact Map|rewrite Map; exact Imported].
    + split; [intros <-; contradiction|]. split; [exact Outside|].
      eapply Mem.loadbytes_unchanged_on; [exact Keep|intros; exact I|exact Bytes].
Qed.
