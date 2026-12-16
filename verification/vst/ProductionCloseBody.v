From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Memory Values.
From SemFlow Require Import IpcPublishEntry MainCloseEntry MainCloseFlag MainClosePublishCall ProcessCore ProcessSequential
  ProductionLockedView ProductionCloseImage ProductionCollectBack ProductionCollectFields ProductionCollectLoop ProductionCollectResume
  ProductionCollectStart ProductionExecution ProductionFirstFork ProductionParent ProductionReapReport ProductionReportFrame
  ProductionSpawn ProductionWaitFrame.
From SemFlow Require Input MainClose MainMapOwnership MainReapProducer ProcessLinuxFile ProcessProjectionLifecycle
  ProgramLink TraceEvent TraceLockedEntry TraceRecordProof WorkerSpawnResources WritevMemory.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation backing b bytes := (Some (shared_view b bytes)).
#[local] Instance main_to_trace : change_composite_env MainWait.CompSpecs TraceRecordProof.CompSpecs.
Proof. make_cs_preserve MainWait.CompSpecs TraceRecordProof.CompSpecs. Defined.

Definition close_k c te bit := MainReapProducer.close_cont (loop_k c) (collector_env c) (close_regs te bit).
Definition permits_for conf bit := MainClose.consumer_count (lane bit) (Input.ca_count conf) (Input.cb_count conf).
Definition publish_k c te sid conf bit := close_publish_cont (close_k c te bit) (ptr (run_addr c)) (ptr (config_addr c))
  bit sid (shared_addr c) (permits_for conf bit).
Definition locked_at c te sid bit := at_close_locked (close_k c te bit) (ptr (run_addr c)) (ptr (config_addr c)) bit sid.

Lemma close_cells c slots sid conf actors tasks jm :
  let rb := run_addr c in let cfg := config_addr c in let b := shared_addr c in
  (collector_frame c slots (Vint Int.zero) (live_payload c sid conf actors tasks slots) * TT)%logic (m_phi jm) ->
  (TraceLockedEntry.trace_shared_cell (ptr rb) b * TT)%logic (m_phi jm) /\
  (TraceEvent.semid_cell sid (ptr rb) * (spawn_args cfg conf * TT))%logic (m_phi jm).
Proof.
  intros rb cfg b Own. unfold collector_frame, collect_frame, parent_wait_frame, spawn_frame, table_frame,
    live_payload, collector_data, parent_payload in Own.
  rewrite MainMapOwnership.split_run_args in Own. unfold MainMapOwnership.run_trailing in Own.
  rewrite (@field_at_change_composite MainWait.CompSpecs TraceRecordProof.CompSpecs main_to_trace Tsh MainClose.t_run
    MainMapOwnership.shared_field (ptr (shared_addr c)) (ptr (shared_addr c)) (JMeq_refl _) eq_refl),
    (@field_at_change_composite MainWait.CompSpecs TraceRecordProof.CompSpecs main_to_trace Tsh MainClose.t_run
    [StructField MainClight._semid] (Vint sid) (Vint sid) (JMeq_refl _) eq_refl) in Own.
  change ((@field_at TraceRecordProof.CompSpecs Tsh MainClose.t_run MainMapOwnership.shared_field (ptr b) (ptr rb) * TT)%logic (m_phi jm) /\
    (@field_at TraceRecordProof.CompSpecs Tsh MainClose.t_run [StructField MainClight._semid] (Vint sid) (ptr rb) *
      (spawn_args cfg conf * TT))%logic (m_phi jm)).
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  rewrite <- Room. split; eapply WritevMemory.use_derives; [|exact Own| |exact Own];
    unfold rb, b, cfg;
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

(* Refresh the caller's private frame from the actual backing on each
   side of the flag store. No ownership of either old flag is required. *)
Theorem close_body program c slots sid conf actors tasks te bit base bytes fresh :
  let b := shared_addr c in let R := live_payload c sid conf actors tasks slots in
  ProgramLink.linked = Some program -> collector_private c -> private_to b R -> saved_collector c slots R base ->
  import_shared (backing b bytes) (m_dry base) = Some fresh -> 786 <= Z.of_nat (length bytes) ->
  exists next after, length next = length bytes /\
    Mem.store Mbool fresh b (784 + TraceRecordProof.kind_code bit) (Vint Int.one) = Some (m_dry after) /\
    import_shared (backing b next) (m_dry base) = Some (m_dry after) /\ saved_collector c slots R after /\
    Smallstep.star framed_view_step (globalenv program)
      (locked_at c te sid bit fresh, backing b bytes) E0
      (publish_begin (publish_k c te sid conf bit) sid (lane bit) (permits_for conf bit) (m_dry after), backing b next).
Proof.
  intros b R Linked Private Outside (Live & Own) Import Size.
  pose proof (collect_frame_private c slots (Vint Int.zero) R Private Outside) as Frame.
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import (Frame bytes) Own)
    as (jm & <- & Before).
  destruct (close_store _ _ _ _ bit Import Size) as (out & next & Store & Len & Export & Direct).
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct (Frame next) Own)
    as (after & <- & Kept).
  pose proof (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Import) as Current.
  pose proof (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct) as Synced.
  pose proof (MainCloseFlag.linked_close_loads_shared program (close_k c te bit) jm (run_addr c) (ptr (config_addr c)) bit sid b TT
    Linked (proj1 (close_cells _ _ _ _ _ _ _ Before))) as Read.
  pose proof (close_flag_assignment program (close_k c te bit) (run_addr c) (ptr (config_addr c)) bit sid b _ _ _ _
    Linked Current Store Export) as Assign.
  pose proof (linked_close_calls_publish program (close_k c te bit) after (run_addr c) (config_addr c) bit sid b
    (Input.pa_count conf) (Input.pb_count conf) (Input.ca_count conf) (Input.cb_count conf) TT Linked
    (proj2 (close_cells _ _ _ _ _ _ _ Kept))) as Call.
  exists next,after. refine (conj Len (conj Store (conj Direct (conj (conj _ Kept) _)))).
  - unfold Mem.valid_block. change (Mem.storebytes (m_dry base) b 0 next = Some (m_dry after)) in Direct.
    rewrite (Mem.nextblock_storebytes _ _ _ _ _ Direct). exact Live.
  - eapply Smallstep.star_trans with (t1:=E0) (t2:=E0);
      [exact (unchanged_view_path _ _ _ _ Read Current)| |reflexivity].
    eapply Smallstep.star_trans with (t1:=E0) (t2:=E0); [apply Smallstep.star_one; split; [exact Assign|]|
      exact (unchanged_view_path _ _ _ _ Call Synced)|reflexivity].
    intros fresh Sync a Stack whole Different. change (import_shared (backing b bytes) (m_dry jm) = Some fresh) in Sync.
    rewrite Current in Sync. injection Sync as <-. eapply Mem.store_unchanged_on; [exact Store|].
    intros off Range [Eq [All|Word]]; [subst a; exact (Different All bytes eq_refl)|].
    destruct bit; cbn [TraceRecordProof.kind_code size_chunk] in Range; lia.
Qed.
