From Coq Require Import List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainReapFinish ProcessCore ProductionCollectFinish ProductionCollectLoop
  ProductionExecution ProductionFairCollection ProductionMainRemove ProductionMainReturn ProductionParent
  ProductionRootKernel WorkerSpawnResources.
From SemFlow Require Input MainBufferEntry MainIpcEntry MainMmap MainTraceInit MainCleanupEntry MainCleanupTrace MainClose MainIpcReturn MainMapOwnership
  MainReapProducer MainWait ProcessLinuxFile ProcessProjectionLifecycle ProductionCloseBody ProductionMainRead
  ProductionMainSignal ProgramLink SharedProjection TraceEvent TraceLockedEntry TraceRecordProof WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).

Definition main_owned c sid conf actors tasks jm :=
  (reaped_flag (flag_addr c) true * caller_post c sid conf actors tasks * TT)%logic (m_phi jm).

Lemma refresh_main program call run conf records c start finish n sid actors tasks ids j st :
  launched program call run conf records c start finish n sid actors tasks ids ->
  let s := at_state run j in let w := host_of s in let b := shared_addr c in
  attached_root call w s -> root_alone call (collector_errno c) st w ->
  children_returned call run c sid conf actors tasks j ->
  exists archived jm, root_alone call (collector_errno c) (Returnstate (Vint Int.zero) (caller c) archived) w /\
    import_shared (mapping w) archived = Some (m_dry jm) /\
    import_shared (mapping w) (m_dry jm) = Some (m_dry jm) /\ main_owned c sid conf actors tasks jm.
Proof.
  intros Launch s w b Root Only (_ & base & (old & bytes & archived & Found & Idle & Map & Size & Import) & Owned).
  destruct Launch as [_ _ Private (Run & _ & Flag) Text _ _ _ _ _ _ _ _ _].
  assert (Keep : private_to b (reaped_flag (flag_addr c) true * caller_post c sid conf actors tasks)%logic).
  { intro cells. apply sepcon_private.
    - apply data_at_private. intros view [= <-]. exact Flag.
    - exact (caller_post_private _ _ _ _ _ Private Run Text cells). }
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (shared_refresh_preserves_private_assertion _ _ _ _ Direct (Keep bytes) Owned) as (jm & Dry & Frame).
  subst fresh. unfold visible_mapping, uses_shared_view in Map. fold s in Map. rewrite (attached_view _ _ _ Root) in Map.
  change (mapping w = Some (shared_view b bytes)) in Map.
  exists archived,jm. split; [eapply root_alone_at; [exact Only|exact Found]|].
  rewrite Map. exact (conj Refresh (conj (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct) Frame)).
Qed.

Lemma cleanup_cells c sid conf actors tasks jm : main_owned c sid conf actors tasks jm ->
  (TraceEvent.semid_cell sid (ptr (run_addr c)) * TT)%logic (m_phi jm) /\
  (reaped_flag (flag_addr c) true * (TraceLockedEntry.trace_shared_cell (ptr (run_addr c)) (shared_addr c) * TT))%logic (m_phi jm).
Proof.
  unfold main_owned, caller_post. intro Own. rewrite MainMapOwnership.split_run_args in Own.
  unfold MainMapOwnership.run_trailing in Own.
  rewrite (@field_at_change_composite MainWait.CompSpecs TraceRecordProof.CompSpecs ProductionCloseBody.main_to_trace Tsh MainClose.t_run
    MainMapOwnership.shared_field (ptr (shared_addr c)) (ptr (shared_addr c)) (JMeq_refl _) eq_refl),
    (@field_at_change_composite MainWait.CompSpecs TraceRecordProof.CompSpecs ProductionCloseBody.main_to_trace Tsh MainClose.t_run
    [StructField MainClight._semid] (Vint sid) (Vint sid) (JMeq_refl _) eq_refl) in Own.
  change ((@field_at TraceRecordProof.CompSpecs Tsh MainClose.t_run [StructField MainClight._semid] (Vint sid) (ptr (run_addr c)) * TT)%logic (m_phi jm) /\
    (reaped_flag (flag_addr c) true * (@field_at TraceRecordProof.CompSpecs Tsh MainClose.t_run MainMapOwnership.shared_field
      (ptr (shared_addr c)) (ptr (run_addr c)) * TT))%logic (m_phi jm)).
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  rewrite <- Room. split; eapply WritevMemory.use_derives; [|exact Own| |exact Own];
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Definition remove_k c le regs conf sid := MainCleanupEntry.main_remove_cont outer le regs (shared_addr c) (Input.capacity conf) sid.
Definition trace_call c le regs conf sid fd := MainCleanupTrace.at_main_trace_write outer le regs (shared_addr c) (Input.capacity conf) sid fd.

Lemma cleanup_paths program c le regs conf sid fd actors tasks jm :
  ProgramLink.linked = Some program -> saved_caller c le regs fd conf sid -> sid <> Int.mone ->
  main_owned c sid conf actors tasks jm ->
  let path := ProcessLinuxFile.unchanged_c_steps (globalenv program) in let m := m_dry jm in
  path (Returnstate (Vint Int.zero) (caller c) m) (MainCleanupEntry.at_remove_request (remove_k c le regs conf sid) sid m) /\
  path (removed_reply (remove_k c le regs conf sid) sid m) (trace_call c le regs conf sid fd m).
Proof.
  intros Linked (Caller & Fd & _ & Layout & Run & _ & Flag) Sid Owned path m.
  destruct (cleanup_cells _ _ _ _ _ _ Owned) as (Semid & Shared).
  pose proof (ProductionMainSignal.main_global_slot le MainCleanupEntry.remove_symbol Layout eq_refl) as Remove.
  pose proof (ProductionMainSignal.main_global_slot le MainCleanupTrace.trace_write_symbol Layout eq_refl) as Write.
  split.
  - rewrite Caller. exact (MainReapProducer.unchanged_trans _ _ _ _
      (MainCleanupEntry.linked_main_enters_ipc_remove_after_success program outer le regs _ _ _ _ _ _ Linked Run Remove Sid Semid)
      (MainCleanupEntry.linked_ipc_remove_requests_semctl program _ _ m Linked)).
  - assert (Out : PTree.get _output_fd (MainCleanupTrace.cleanup_regs outer le regs (shared_addr c) (Input.capacity conf) sid) = Some (Vint fd)).
    { cbv beta iota delta [MainCleanupTrace.cleanup_regs MainCleanupEntry.main_after_remove MainCleanupEntry.main_cleanup_temps
        MainIpcReturn.returned_temps MainIpcEntry.create_cont MainTraceInit.trace_init_temps MainBufferEntry.captured_init_temps
        MainMmap.tested_temp MainMmap.saved_temp].
      rewrite !PTree.gso by discriminate. exact Fd. }
    exact (MainReapProducer.unchanged_trans _ _ _ _
      (MainCleanupEntry.linked_main_continues_after_semctl_removal (globalenv program) outer le regs _ _ _ m)
      (MainCleanupTrace.linked_main_writes_trace_after_reaping program outer le regs _ _ _ _ _ _ _ _ Linked Run Flag Write Out Shared)).
Qed.
