From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore MainClight MainUnusedCleanup ProductionExecution ProductionRootKernel
  ProductionMainChildren ProductionFailureInitialize ProductionCreateWarning ProductionUnmap ProductionUnmapPath
  ProductionWriteSite ProductionMainHeader ProductionBatchRow.
From SemFlow Require ConfigHeap ConfigOwned Input MainClose MainMapOwnership MainMmap MainReapFinish MainSharedInit MainWait
  MmapGuard ProductionCloseBody ProductionDiagnostics ProductionMainReject ProductionMainSignal ProductionMainStack
  ProgramLink ScalarStore SharedInit TraceCall TraceEvent TraceRecordProof WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainMmap.linked_main.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition unused_private b le cfg reaped conf actors tasks :=
  (MainSharedInit.capacity_at (Input.capacity conf) (ptr cfg) *
    (MainReapFinish.reaped_flag reaped false * (main_aux b le * workload_resources cfg conf actors tasks * TT)))%logic.

Lemma unused_cells jm view rb eb eo le cfg reaped conf actors tasks :
  let b := shared_block view in let m := m_dry jm in
  warning_frame view rb eb eo (unused_pool b le cfg reaped conf actors tasks) (m_phi jm) ->
  Mem.load Mint32 m rb 8 = Some (Vint Int.mone) /\ Mem.load Mbool m reaped 0 = Some (Vint Int.zero) /\
  Mem.load Mptr m rb 0 = Some (ptr b) /\
  exists after, Mem.free m b 0 SharedInit.shared_size = Some (m_dry after) /\
    warning_frame view rb eb eo (unused_private b le cfg reaped conf actors tasks) (m_phi after).
Proof.
  intros b m Own. fold b in Own.
  assert (Run : (MainClose.run_args Tsh (ptr rb) (ptr b) Int.mone * TT)%logic (m_phi jm)).
  { rewrite <- ProductionMainStack.room. eapply WritevMemory.use_derives; [|exact Own].
    unfold warning_frame,b,unused_pool. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Flag : (MainReapFinish.reaped_flag reaped false * TT)%logic (m_phi jm)).
  { rewrite <- ProductionMainStack.room. eapply WritevMemory.use_derives; [|exact Own].
    unfold warning_frame,unused_pool. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  split.
  - rewrite MainMapOwnership.split_run_args in Run. unfold MainMapOwnership.run_trailing in Run.
    rewrite (@field_at_change_composite MainWait.CompSpecs TraceRecordProof.CompSpecs ProductionCloseBody.main_to_trace Tsh MainClose.t_run
      [StructField MainClight._semid] (Vint Int.mone) (Vint Int.mone) (JMeq_refl _) eq_refl) in Run.
    apply (TraceCall.load_owned_trace_semid jm rb Int.mone TT).
    change ((@field_at TraceRecordProof.CompSpecs Tsh MainClose.t_run [StructField MainClight._semid] (Vint Int.mone) (ptr rb) * TT)%logic (m_phi jm)).
    rewrite <- ProductionMainStack.room. eapply WritevMemory.use_derives; [|exact Run].
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - split; [exact (ScalarStore.load_owned_scalar jm tbool Mbool (ptr reaped) (Vint Int.zero) _ _
      eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Flag)|].
    split; [exact (MainMapOwnership.load_mapped_reply jm rb b Int.mone _ Run)|].
    set (a := ConfigOwned.id_allocation b SharedInit.shared_size).
    assert (Release : (ConfigOwned.allocation_at a * warning_frame view rb eb eo
      (unused_private b le cfg reaped conf actors tasks))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold warning_frame,unused_pool,unused_private,MainSharedInit.initialized_shared.
      sep_apply (data_at_memory_block Tsh MainSharedInit.shared_type (MainSharedInit.initialized_shared_value (Input.capacity conf)) (ptr b)).
      change (sizeof MainSharedInit.shared_type) with SharedInit.shared_size.
      unfold a,ConfigOwned.allocation_at,ConfigOwned.id_pointer. cbn [ConfigOwned.id_size ConfigOwned.id_block]. cancel. }
    destruct (ConfigHeap.free_call_preserves_frame jm a [] _ Kstop ltac:(vm_compute;reflexivity) Release) as (out & Free & _ & Keep).
    exists (free_juicy_mem jm out _ _ _ Free). exact (conj Free Keep).
Qed.

Theorem fair_mapped_unmap_request points program call run origin ep fd out le regs rb v m st i :
  let b := shared_block v in let site := write_site call origin v ep fd out in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le ->
  PTree.get _run le = Some (rb,MainClose.t_run) -> PTree.get _t'17 regs = Some (ptr b) ->
  Mem.load Mptr m rb 0 = Some (ptr b) -> mapped_length v = SharedInit.shared_size ->
  import_shared (Some v) m = Some m -> site st (at_state run i) ->
  state_mem st = m -> ProcessLinuxFile.unchanged_c_steps (globalenv program) st (State code unmap_guard unmap_tail le regs m) ->
  exists j, (i <= j)%nat /\ site (munmap_request v unmap_size (unmap_reply le regs b) m) (at_state run j).
Proof.
  intros b site Link Exec Fair Layout Run Loaded Shared Size Import Start Memory Pre.
  assert (Sync : import_shared (Some v) (state_mem st) = Some (state_mem st)) by (rewrite Memory; exact Import).
  pose proof (unmap_action_path program le regs m rb v Link Run
    (ProductionMainSignal.main_global_slot le _munmap Layout eq_refl) Shared) as Post.
  destruct (write_site_control _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Start Sync Pre) as (t & T & At).
  pose proof At as [Root Only Map File].
  set (w := host_of (at_state run t)). set (pid := root_pid call).
  set (pr := process None ep (Running (State code unmap_guard unmap_tail le regs m))).
  assert (Found : PTree.get pid (processes w) = Some pr).
  { unfold w, pid, root_alone in *. rewrite Only. apply PTree.gss. }
  assert (Nonempty : shared_bytes v <> nil).
  { unfold mapped_length in Size. intro E. rewrite E in Size. vm_compute in Size. discriminate Size. }
  pose proof (MmapGuard.mapped_guard_schedules (globalenv program) w pid pr code unmap_tail le regs m m v
    false _t'17 MainClose.t_shared unmap_action (ProductionMainReject.reset_flag _t'13) Found eq_refl Map Nonempty
    Loaded ltac:(unfold w;rewrite Map; exact Import)) as Guard.
  destruct (fair_attached_root_follows_c_steps _ _ _ _ _ _ _ _ _ Link Exec Fair
    (Relation_Operators.rt1n_trans _ _ _ _ _ Guard (Relation_Operators.rt1n_refl _ _ _)) Root Only)
    as (u & next & U & Attached & Alone & Keep & _).
  assert (Next : site (State code unmap_action unmap_tail le regs m) (at_state run u)).
  { eapply site_framed; [exact At|exact Attached| |exact Keep|reflexivity].
    eapply root_alone_at; [exact Alone|apply PTree.gss]. }
  destruct (write_site_control _ _ _ _ Link Exec Fair _ _ _ _ _ _ _ _ Next Import Post) as (j & J & End).
  exists j. split; [lia|exact End].
Qed.

Theorem fair_unused_unmap_request points program call run origin ep fd le te rb reaped v m i :
  let b := shared_block v in let regs := unused_regs te b in let site := write_site call origin v ep fd [] in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> main_layout le ->
  PTree.get _run le = Some (rb,MainClose.t_run) -> PTree.get _all_reaped le = Some (reaped,tbool) ->
  Mem.load Mint32 m rb 8 = Some (Vint Int.mone) -> Mem.load Mbool m reaped 0 = Some (Vint Int.zero) ->
  Mem.load Mptr m rb 0 = Some (ptr b) -> mapped_length v = SharedInit.shared_size ->
  import_shared (Some v) m = Some m ->
  site (State code (Sgoto _cleanup) MainCreateFailure.denied_tail le te m) (at_state run i) ->
  exists j, (i <= j)%nat /\ site (munmap_request v unmap_size (unmap_reply le regs b) m) (at_state run j).
Proof.
  intros b regs site Link Exec Fair Layout Run Flag Semid Load Shared Size Import Start.
  pose proof (skip_unused_cleanup program le te m rb reaped b Link Run Flag Semid Load Shared) as Pre.
  exact (fair_mapped_unmap_request _ _ _ _ _ _ _ _ _ regs rb v m _ i Link Exec Fair Layout Run
    (PTree.gss _ _ _) Shared Size Import Start eq_refl Pre).
Qed.
