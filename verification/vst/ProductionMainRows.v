From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionCollectLoop ProductionCsvTable ProductionExecution
  ProductionFairCollection ProductionMainHeader ProductionHeaderWrite ProductionMainReturn ProductionRootKernel
  ProductionSpawn ProductionTimeline ProductionTraceStorage ProductionWriteSite TraceRowsEntry TraceWriteHeaderEntry.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics ProgramLink WritevMemory.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.
Local Transparent mpred Nveric Sveric.

Lemma rows_trace_image program c sid conf actors tasks jm head text parts global :
  ProgramLink.linked = Some program ->
  rows_owned head text parts global (main_frame c sid conf actors tasks) (m_phi jm) ->
  trace_image program (collector_errno c) (m_dry jm).
Proof.
  intros Linked (final & _ & Own).
  eapply main_trace_image with (sid := sid) (conf := conf) (actors := actors) (tasks := tasks)
    (F := (TraceWriteAll.descriptors (Vptr head Ptrofs.zero) final * TraceWriteHeaderEntry.trace_rows_at text parts)%logic);
    [exact Linked|]. eapply WritevMemory.use_derives; [|exact Own]. cancel.
Qed.

Theorem fair_main_rows points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids last f i le regs fd u t bytes head text parts global j after,
    let origin := at_state run t in let b := shared_addr c in let m := m_dry after in
    let events := interval f start last in let k := trace_cont c le regs conf sid in
    ProductionMainTrace.cleanup_span points call run last u origin /\
    launched program call run conf records c start finish n sid actors tasks ids /\
    ProductionPublicText.input_separation program (config_addr c) tasks (collector_errno c) /\
    row_origin c sid conf actors tasks head text parts m /\
    start <= last /\ last < u < t /\ t < j /\ saved_caller c le regs fd conf sid /\ sid <> Int.mone /\
    action_at run u = Some (ProductionExecution.KernelEvent (ProcessSleep.ProcessAction (root_pid call) SemaphoreRemoved)) /\
    output_ready call fd tasks origin /\ semaphore_set (host_of origin) = None /\ adjustments (host_of origin) = PTree.empty _ /\
    head <> b /\ text <> b /\ parts <> b /\ Z.of_nat (length bytes) = SharedInit.shared_size /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records events) /\ Observation.normal_timeline conf records events /\
    import_shared (Some (shared_view b bytes)) m = Some m /\
    rows_owned head text parts global (main_frame c sid conf actors tasks) (m_phi after) /\
    trace_image program (collector_errno c) m /\ csv_image program b (config_addr c) actors tasks m events i /\
    write_site call origin (shared_view b bytes) (collector_errno c) fd csv_header_bytes
      (at_trace_rows_loop k b fd head text parts i 0 m) (at_state run j).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_main_header _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & last & f & i & le & regs & fd & u & t & jm & bytes &
      head & text & parts & global & Clean & Launch & Sep & Prov & First & Time & Caller & Sid & Remove & Root & Alone & Output & Clear & Undo &
      Symbol & Head & Text & Parts & Owned & Map & Size & Sync & Count & Shape & Normal & Rows & Apart & Private & Bytes).
  rewrite Map in Sync.
  destruct (ProductionFairCollection.private_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as (_ & _ & Err & _).
  destruct (fair_header_write _ _ _ _ c sid conf actors tasks (trace_cont c le regs conf sid) fd bytes head text parts
    global jm i (interval f start last) t Linked Exec Allowed Healthy Root Alone Output Map Head Err Owned Sync Count
    Rows Apart Private Bytes) as (j & after & Later & Imported & Keep & Frame & Image & Site).
  exists c,start,finish,n,sid,actors,tasks,ids,last,f,i,le,regs,fd,u,t,bytes,head,text,parts,global,j,after.
  cbn zeta. split; [exact Clean|]. split; [exact Launch|]. split; [exact Sep|]. split.
  { destruct Prov as (before & Old & Live & Full & Extend & X & Y & Z & A & B & New).
    exists before. do 2 (split; [assumption|]). split.
    { intros z Range. eapply Mem.perm_unchanged_on; [exact Keep|split; congruence|exact (Full z Range)]. }
    split. { intros a Va. eapply Mem.valid_block_unchanged_on; [exact Keep|now apply Extend]. }
    do 3 (split; [assumption|]).
    do 2 (split; [eapply Mem.valid_block_unchanged_on; [exact Keep|assumption]|]). exact New. }
  do 17 (split; [assumption|]).
  exact (conj (rows_trace_image _ _ _ _ _ _ after _ _ _ _ Linked Frame) (conj Image Site)).
Qed.
