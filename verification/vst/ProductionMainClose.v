From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessWritev ProductionCleanupPaths ProductionCollectFinish ProductionCollectLoop
  ProductionExecution ProductionFairCollection ProductionMainReturn ProductionMainUnmap ProductionClosePath
  ProductionCloseReply ProductionSingleRoot ProductionSoloUnmap ProductionSpawn ProductionTimeline ProductionUnmapPath
  ProductionStartupFrame ProductionMainReject WorkerSpawnResources.
From SemFlow Require ConfigTask Input MainClight MainWait Observation ProductionComposition ProductionDescriptor
  ProductionDiagnostics ProductionFileOpen ProductionWaitFrame ProgramLink WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Local Lemma store_in_frame jm eb eo v out (F R : mpred) :
  (F * (errno_bytes eb eo * R) * TT)%logic (m_phi jm) ->
  Mem.store Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) v = Some out ->
  exists after, m_dry after = out /\ (F * (errno_bytes eb eo * R) * TT)%logic (m_phi after).
Proof.
  intros Own Store. assert (Cells : (errno_bytes eb eo * (F * R * TT))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. cancel. }
  destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Cells Store) as (after & Dry & Frame).
  exists after. split; [exact Dry|]. eapply WritevMemory.use_derives; [|exact Frame]. cancel.
Qed.

Lemma main_close_frame c sid conf actors tasks jm st err out :
  main_owned c sid conf actors tasks jm ->
  ProductionFileOpen.errno_reply (process None (collector_errno c) (Running st)) (m_dry jm) err out ->
  exists after, m_dry after = out /\ main_owned c sid conf actors tasks after.
Proof.
  intros Own [_ Store]. destruct err as [v|].
  - exact (store_in_frame jm (errno_addr c) (errno_offset c) (int_arg v) out _ _ Own Store).
  - exists jm. split; [symmetry; exact Store|exact Own].
Qed.

Theorem fair_main_closed points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids last f le regs fd u j h i after ts,
    let s := at_state run i in let events := interval f start last in
    ProductionMainTrace.cleanup_span points call run last u s /\
    launched program call run conf records c start finish n sid actors tasks ids /\
    start <= last /\ last < u < j /\ j < h < i /\ saved_caller c le regs fd conf sid /\ sid <> Int.mone /\
    action_at run u = Some (ProductionExecution.KernelEvent (ProcessSleep.ProcessAction (root_pid call) SemaphoreRemoved)) /\
    action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    action_at run h = Some (ExternalEvent (root_pid call) ExternalOK) /\
    final_root None call (collector_errno c) (main_destroy_request le ts (config_addr c) (m_dry after)) s /\
    PTree.get MainClight._result ts = Some (Vint Int.zero) /\ main_owned c sid conf actors tasks after /\
    input_stream (libc s) = None /\ output_handle s = None /\ semaphore_set (host_of s) = None /\
    allocations (libc s) = ConfigTask.known_allocations tasks /\ disk_input s = input_image call /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records events) /\ Observation.normal_timeline conf records events /\
    disk_output s = Some (csv_bytes (Observation.csv_rows 1 events)).
Proof.
  intros Link Exec Allowed Valid Healthy.
  destruct (fair_main_unmapped _ _ _ _ _ _ Link Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & last & f & le & regs & fd & u & j & jm & out &
      Clean & Launch & First & Time & Caller & Sid & Remove & Unmap & (Inv & Only & Map & Idle & Detached & Closed) & Frame &
      (_ & _ & _ & In & _ & Handle & Active & Heap & Sem & _) & Shape & Normal & Disk).
  pose proof (ProductionDescriptor.open_descriptor_not_minus_one _ _ _ _ _ _ _ Exec Handle) as Fd.
  destruct (close_paths _ _ _ _ _ _ _ Link Caller Fd) as (Before & After & Status).
  set (b := shared_addr c). set (cap := Input.capacity conf).
  assert (Root : final_root (Some (output_file (root_pid call) fd out)) call (collector_errno c)
    (Returnstate (int_arg 0) (unmap_cont le regs b cap sid) (m_dry jm)) (at_state run (S j))).
  { constructor; [exact Inv | exact Only | exact Map | exact Idle | exact Active | exact Detached | exact I]. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec (proj1 Allowed) (Before _) _ Root)
    as (q & Q & At & (In1 & Out1 & Lib1 & Acq1 & Handle1 & _ & Sem1 & _)).
  destruct (fair_close_reply _ _ _ _ _ _ _ _ _ _ Link Exec (proj1 Allowed) Healthy At
    ltac:(now rewrite Lib1) ltac:(now rewrite Handle1))
    as (h & err & mem & H & Close & Reply & Post & Clear & In2 & Out2 & Lib2 & Acq2 & Sem2).
  destruct (main_close_frame _ _ _ _ _ _ _ _ _ Frame Reply) as (after & Dry & Own). subst mem.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Link Exec (proj1 Allowed) (After _) _ Post)
    as (i & Later & End & (In3 & Out3 & Lib3 & Acq3 & Handle3 & _ & Sem3 & _)).
  exists c,start,finish,n,sid,actors,tasks,ids,last,f,le,regs,fd,u,j,h,i,after,(destroy_regs le regs b cap sid).
  cbn zeta. rewrite Lib3, Lib2, Lib1, Handle3, Sem3, Sem2, Sem1, In3, In2, In1, Out3, Out2, Out1.
  split; [eapply ProductionMainTrace.advance_cleanup; [exact Clean|now rewrite Acq3, Acq2, Acq1]|].
  refine (conj Launch (conj First (conj Time (conj _ _)))); [lia|].
  exact (conj Caller (conj Sid (conj Remove (conj Unmap (conj Close (conj End (conj Status (conj Own
    (conj Closed (conj Clear (conj Sem (conj Heap (conj In (conj Shape (conj Normal Disk))))))))))))))).
Qed.
