From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionBatchControl ProductionBatchLoop ProductionBatchRow
  ProductionCollectFinish ProductionCollectLoop ProductionCsvTable ProductionExecution ProductionFairCollection
  ProductionFormatInputs ProductionHeaderWrite ProductionMainChildren ProductionMainHeader ProductionMainReturn
  ProductionMainRows ProductionRowCall ProductionRowsLayout ProductionRowsLoop ProductionSpawn ProductionStartupFrame
  ProductionTimeline ProductionTraceReturn ProductionWriteSite TraceRowsEntry TraceWriteAll TraceWriteHeaderEntry.
From SemFlow Require Input MainClose MainReapFinish MainSharedInit Observation ProductionComposition ProductionDiagnostics
  ProductionTraceStorage ProgramLink WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Open Scope nat_scope.
Local Transparent mpred Nveric Sveric.

Theorem fair_main_written points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids last f le regs fd u t bytes j after out,
    let origin := at_state run t in let b := shared_addr c in let m := m_dry after in
    let events := interval f start last in let k := trace_cont c le regs conf sid in
    ProductionMainTrace.cleanup_span points call run last u origin /\
    launched program call run conf records c start finish n sid actors tasks ids /\
    start <= last /\ last < u < t /\ t < j /\ saved_caller c le regs fd conf sid /\ sid <> Int.mone /\
    action_at run u = Some (ProductionExecution.KernelEvent (ProcessSleep.ProcessAction (root_pid call) SemaphoreRemoved)) /\
    output_ready call fd tasks origin /\ semaphore_set (host_of origin) = None /\ adjustments (host_of origin) = PTree.empty _ /\
    Z.of_nat (length bytes) = SharedInit.shared_size /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records events) /\ Observation.normal_timeline conf records events /\
    import_shared (Some (shared_view b bytes)) m = Some m /\ main_frame c sid conf actors tasks (m_phi after) /\
    Mem.range_perm m b 0 SharedInit.shared_size Cur Freeable /\
    map ascii_of_byte out = csv_bytes (Observation.csv_rows 1 events) /\
    disk_output (at_state run j) = Some (csv_bytes (Observation.csv_rows 1 events)) /\
    write_site call origin (shared_view b bytes) (collector_errno c) fd out (Returnstate (Vint Int.zero) k m) (at_state run j).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_main_rows _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & last & f & i & le & regs & fd & u & t & bytes & head & text &
      parts & global & j & jm & Clean & Launch & Apart & Prov & First & Time & Later & Caller & Sid & Remove & Output & Clear & Undo &
      H & T & P & Size & Shape & Normal & Sync & (final & Payload & Own) & _ & Image & Site).
  pose proof (main_layout_ready _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Launch Apart Prov) as Layout.
  set (b := shared_addr c) in *.
  set (F := (descriptors (ptr head) final * (MainReapFinish.reaped_flag (flag_addr c) true *
    ((MainClose.run_args Tsh (ptr (run_addr c)) (ptr b) sid *
     (MainSharedInit.capacity_at (Input.capacity conf) (ptr (config_addr c)) *
      (ProductionTraceStorage.reserved_trace b (collector_errno c) * (main_aux (shared_addr c) (main_env (ProductionCollectLoop.caller c)) * workload_resources (config_addr c) conf actors tasks)))) * TT)))%logic).
  set (G := (errno_bytes (errno_addr c) (errno_offset c) * F)%logic).
  assert (Static : input_frame program (config_addr c) actors tasks (collector_errno c) G).
  { intros mid R Frame.
    assert (Ready : (main_frame c sid conf actors tasks * (descriptors (ptr head) final * R))%logic (m_phi mid)).
    { unfold G,F,b in Frame. unfold main_frame,caller_post. eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
    exact (conj (main_trace_image _ _ _ _ _ _ _ _ Linked Ready)
      (main_format_inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Launch Ready)). }
  assert (Start : row_state program b (config_addr c) actors tasks (interval f start last) i text parts (errno_addr c)
    0 csv_header_bytes jm G).
  { split; [exact Layout|]. split; [exact Image|]. split.
    - unfold main_frame,caller_post in Own. unfold G,F,b. eapply WritevMemory.use_derives; [|exact Own]. cancel.
    - unfold lines_to; cbn [Z.to_nat firstn concat]. now rewrite app_nil_r. }
  pose proof (proj1 (proj2 Image)) as Bound.
  destruct (fair_all_rows points program call run Linked Exec Allowed Healthy (proj1 Output) (at_state run t)
    (shared_view b bytes) (errno_addr c) (errno_offset c) fd (trace_cont c le regs conf sid) head b text parts
    (config_addr c) actors tasks (interval f start last) i F eq_refl Static (Z.to_nat i) j jm (trace_rows_regs b fd i 0) 0
    csv_header_bytes ltac:(lia) ltac:(lia) (first_outer b fd i) Sync Start Site)
    as (v & done & te & out & V & Imported & (EndLayout & _ & Frame & Csv) & End).
  assert (Stack : rows_owned head text parts global (main_frame c sid conf actors tasks) (m_phi done)).
  { exists final. split; [exact Payload|]. unfold F,b in Frame. unfold main_frame,caller_post.
    eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
  destruct (trace_return program (shared_view b bytes) (trace_cont c le regs conf sid) head text parts global te done _
    Linked I H T P Imported Stack) as (after & Path & Final & Resources & Keep).
  destruct EndLayout as (_ & _ & _ & _ & _ & _ & _ & _ & Full & _).
  assert (Rights : Mem.range_perm (m_dry after) b 0 SharedInit.shared_size Cur Freeable).
  { intros z Range. eapply Mem.perm_unchanged_on; [exact Keep|reflexivity|exact (Full z Range)]. }
  destruct (write_site_path _ _ _ _ Linked Exec (proj1 Allowed) _ _ _ _ _ _ _ _ End Path) as (l & L & At).
  pose proof (rows_file _ _ _ (proj1 Image) Csv) as File.
  exists c,start,finish,n,sid,actors,tasks,ids,last,f,le,regs,fd,u,t,bytes,l,after,out. cbn zeta.
  split; [exact Clean|]. do 3 (split; [assumption|]). split; [lia|]. do 13 (split; [assumption|]). split; [|exact At].
  rewrite <- File. exact (proj1 (proj2 (site_file _ _ _ _ _ _ _ _ At))).
Qed.
