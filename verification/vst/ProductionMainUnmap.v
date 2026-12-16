From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessWritev ProductionCleanupPaths ProductionCollectFinish ProductionCollectLoop
  ProductionExecution ProductionFairCollection ProductionMainReturn ProductionMainWritten ProductionSharedFrame
  ProductionSoloUnmap ProductionSpawn ProductionTimeline ProductionUnmap ProductionUnmapPath ProductionWriteSite
  WorkerSpawnResources.
From SemFlow Require ConfigHeap ConfigOwned InitialMemoryFrame Input MainReapFinish MainWait Observation ProductionComposition
  ProductionDiagnostics ProgramLink SharedInit WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

(* Carve the actual backing from the refreshed rmap.  The dry free is
   the very one selected by the scheduler, so all private cells survive. *)
Lemma unmap_private_frame b bytes jm (P : mpred) freed :
  Z.of_nat (length bytes) = SharedInit.shared_size ->
  import_shared (Some (shared_view b bytes)) (m_dry jm) = Some (m_dry jm) ->
  Mem.range_perm (m_dry jm) b 0 SharedInit.shared_size Cur Freeable ->
  private_assertion (Some (shared_view b bytes)) P -> (P * TT)%logic (m_phi jm) ->
  Mem.free (m_dry jm) b 0 SharedInit.shared_size = Some freed ->
  exists after, m_dry after = freed /\ (P * TT)%logic (m_phi after).
Proof.
  intros Size Import Perm Private Own Free. rewrite <- Zlength_correct in Size.
  destruct (refresh_shared_pool _ _ _ _ _ Import ltac:(rewrite Size; exact Perm) Private Own)
    as (ready & Dry & _ & part & rest & Join & Slice & Frame).
  rewrite Size in Slice. set (a := ConfigOwned.id_allocation b SharedInit.shared_size).
  assert (Pos : 0 < SharedInit.shared_size) by (vm_compute; reflexivity).
  assert (Stack : (ConfigOwned.allocation_at a * (P * TT))%logic (m_phi ready)).
  { exists part,rest. refine (conj Join (conj _ Frame)). unfold a,ConfigOwned.allocation_at,ConfigOwned.id_pointer.
    cbn [ConfigOwned.id_block ConfigOwned.id_size].
    eapply InitialMemoryFrame.dry_slice_memory_block; [apply readable_share_top|lia|vm_compute; reflexivity|exact Slice]. }
  destruct (ConfigHeap.free_call_preserves_frame ready a [] _ Kstop Pos Stack) as (m & Release & _ & Keep).
  exists (free_juicy_mem ready m _ _ _ Release). split; [|exact Keep].
  change (m = freed). clear Keep. rewrite Dry in Release. unfold a in Release. cbn [ConfigOwned.id_block ConfigOwned.id_size] in Release.
  congruence.
Qed.

Definition written_output call fd tasks out s :=
  aliased_paths call = false /\ sigchld_configured s = true /\ input_stream (libc s) = None /\
  disk_input s = input_image call /\ disk_output s = Some (map ascii_of_byte out) /\
  output_handle s = Some (output_descriptor (root_pid call) fd) /\
  active_output s = Some (output_file (root_pid call) fd out) /\
  allocations (libc s) = ConfigTask.known_allocations tasks /\
  semaphore_set (host_of s) = None /\ adjustments (host_of s) = PTree.empty _.

Local Open Scope nat_scope.
Theorem fair_main_unmapped points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids last f le regs fd u j after out,
    let s := at_state run (S j) in let b := shared_addr c in let events := interval f start last in
    ProductionMainTrace.cleanup_span points call run last u s /\
    launched program call run conf records c start finish n sid actors tasks ids /\
    start <= last /\ last < u < j /\ saved_caller c le regs fd conf sid /\ sid <> Int.mone /\
    action_at run u = Some (ProductionExecution.KernelEvent (ProcessSleep.ProcessAction (root_pid call) SemaphoreRemoved)) /\
    action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    detached_root call (collector_errno c) (Returnstate (int_arg 0) (unmap_cont le regs b (Input.capacity conf) sid) (m_dry after)) s /\
    main_owned c sid conf actors tasks after /\ written_output call fd tasks out s /\
    (run_history program call conf records run start last f /\
     ProductionComposition.timed_history_shape conf records events) /\ Observation.normal_timeline conf records events /\
    disk_output s = Some (csv_bytes (Observation.csv_rows 1 events)).
Proof.
  intros Link Exec Allowed Valid Healthy.
  destruct (fair_main_written _ _ _ _ _ _ Link Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & last & f & le & regs & fd & u & t & bytes & i & jm & out &
      Clean & Launch & First & Time & Later & Caller & Sid & Remove & Output & Clear & Undo & Size & Shape & Normal & Sync & Frame & Perm & Csv & Disk & Site).
  destruct (fair_unmap_request _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj1 Allowed) Caller Frame Size Sync Site)
    as (q & Q & Request).
  set (b := shared_addr c). set (view := shared_view b bytes).
  assert (Len : mapped_length view = SharedInit.shared_size) by exact Size.
  assert (Full : Mem.range_perm (m_dry jm) (shared_block view) 0 (mapped_length view) Cur Freeable) by (rewrite Len; exact Perm).
  destruct (fair_solo_unmap points program call run _ _ _ _ view unmap_size _ _ _ Exec (proj1 Allowed) Healthy
    ltac:(rewrite Len;vm_compute;reflexivity) ltac:(rewrite Len; vm_compute; reflexivity) Full Request)
    as (j & freed & J & Event & Free & Root & Active & (In & Out & Lib & AfterLedger & Handle & Sig & Sem & Adj) & _).
  rewrite Len in Free.
  pose proof Launch as [_ _ Private [Run [_ Flag]] Text _ _ _ _ _ _ _ _ _].
  destruct (unmap_private_frame b bytes jm (MainReapFinish.reaped_flag (flag_addr c) true * caller_post c sid conf actors tasks)%logic
    freed Size Sync Perm ltac:(apply sepcon_private; [apply data_at_private;intros v [= <-];exact Flag|
      exact (caller_post_private _ _ _ _ _ Private Run Text bytes)]) Frame Free) as (after & Dry & Owned).
  rewrite <- Dry in Root.
  exists c,start,finish,n,sid,actors,tasks,ids,last,f,le,regs,fd,u,j,after,out. cbn zeta.
  split.
  { eapply ProductionMainTrace.advance_cleanup; [exact Clean|]. rewrite AfterLedger.
    destruct (site_file _ _ _ _ _ _ _ _ Request) as (_ & _ & _ & _ & Acq & _). exact Acq. }
  split; [exact Launch|]. split; [exact First|]. split; [lia|]. do 5 (split; [assumption|]). split; [exact Owned|].
  destruct (site_file _ _ _ _ _ _ _ _ Request) as (_ & File & Input & Library & _ & Descriptor & Signal & Sems & Undo' & _).
  destruct Output as (Distinct & Enabled & Closed & Original & _ & Present & _ & Heap).
  split.
  - unfold written_output. repeat split; congruence.
  - rewrite Out,File,Csv. exact (conj Shape (conj Normal eq_refl)).
Qed.
