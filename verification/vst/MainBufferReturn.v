From SemFlow Require Import StartupWrites.
From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import MainClight MainWait.
From SemFlow Require BufferCheckExecution MainBufferEntry MainBufferResources MainClose MainMapRequest MainSharedInit.
From SemFlow Require ProcessCore ProcessLinuxFile ProcessSequential ProcessSleep ProcessWritev ProgramLink SharedInit.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Local Lemma mapped_bytes_fit_header :
  12 <= Z.of_nat (List.length (SharedInit.zero_bytes SharedInit.shared_size)).
Proof. unfold SharedInit.zero_bytes. rewrite repeat_length. vm_compute. discriminate. Qed.

(* Compose the mmap reply and initialization segments in the same timed
   file scheduler. The returned state retains main's continuation. *)
From SemFlow Require Import ScalarImage ProductionConfigImage.

Theorem main_mmap_event_returns_initialized_pool program w replied pid p k le te run cfg b cap sid jm R
    now sleeps out :
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid (ProcessCore.Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _buffer_init = None -> PTree.get pid sleeps = None -> 2 <= cap <= 32 ->
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef sid *
    (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * R)) (m_phi jm) ->
  exists after returned view tail,
    ProcessLinuxFile.linux_file_c_steps pid
      (ProcessWritev.file_host (ProcessSleep.timed_host replied now sleeps) out)
      (ProcessWritev.file_host (ProcessSleep.timed_host after now sleeps) out) /\
    PTree.get pid (ProcessCore.processes after) = Some (ProcessCore.process
      (ProcessCore.parent_pid p) (ProcessCore.errno_cell p)
      (ProcessCore.Running (Returnstate Vundef (MainBufferEntry.buffer_continuation k le te b cap tail) (m_dry returned)))) /\
    ProcessCore.mapping after = Some view /\ ProcessCore.shared_block view = b /\
    List.length (ProcessCore.shared_bytes view) = List.length (SharedInit.zero_bytes SharedInit.shared_size) /\
    BufferCheckExecution.buffer_words (m_dry returned) b cap 0 0 /\
    ProcessCore.import_shared (Some view) (m_dry returned) = Some (m_dry returned) /\
    scalar_image (m_dry returned) b /\ MainMapOwnership.mapped_frame b (m_dry jm) (m_dry returned) /\
    writes_only [run;b] (m_dry jm) (m_dry returned) /\
    app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) sid *
      (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) *
        (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) * R))) (m_phi returned) /\
    MainMmap.after_check = Ssequence MainSharedInit.init_buffer (Ssequence MainSharedInit.init_trace_count tail).
Proof.
  intros Linked Mapped Present Waiting Run Config Global Awake Bounds Owns.
  destruct (MainBufferEntry.main_mmap_event_enters_buffer_initializer_synced
    program w replied pid p k le te run cfg b cap sid jm R now sleeps out
    Linked Mapped Present Waiting Run Config Global Awake Owns)
    as (callee & entry & tail & Prefix & At & Map & AtEntry & Synchronized & Image & Publish & Writes & Tail).
  rewrite Map in Synchronized.
  set (addr := Vptr b Ptrofs.zero) in *.
  set (run_args := MainClose.run_args Tsh (Vptr run Ptrofs.zero) addr sid) in *.
  set (capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero)) in *.
  rewrite <- (sepcon_assoc run_args capacity),
    <- (sepcon_assoc (run_args * capacity)),
    (sepcon_comm (run_args * capacity) (SharedInit.zero_shared addr)),
    (sepcon_assoc (SharedInit.zero_shared addr)) in AtEntry.
  destruct (MainBufferResources.buffer_initializer_stores_own_pool callee b cap ((run_args * capacity) * R) AtEntry)
    as (with_cap & with_a & returned & StoreCap & StoreA & StoreB & _ & Pool).
  destruct (BufferCheckExecution.linked_buffer_initializer_returns_with_stores program b (m_dry callee) cap
    (MainBufferEntry.buffer_continuation k le te b cap tail)
    (ProcessCore.shared_view b (SharedInit.zero_bytes SharedInit.shared_size))
    (m_dry with_cap) (m_dry with_a) (m_dry returned) Linked I Bounds eq_refl
    mapped_bytes_fit_header Synchronized StoreCap StoreA StoreB) as (view & Init & Words & Block & Length & Sync).
  pose proof (ProcessSequential.ordinary_view_path_schedules _ pid _ _ Init entry _ At eq_refl Map) as Segment.
  pose proof (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid _ _ now sleeps out
    Linked Awake Segment) as Scheduled.
  eexists _, returned, view, tail. split.
  - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption.
  - split; [apply PTree.gss |]. split; [reflexivity |].
    split; [exact Block |]. split; [exact Length |]. split; [exact Words |]. split; [exact Sync |].
    split.
    { eapply store_scalar_frame; [exact StoreB|constructor|].
      eapply store_scalar_frame; [exact StoreA|constructor|].
      eapply store_scalar_frame; [exact StoreCap|constructor|exact Image]. }
    split.
    { intros d Selected a Before. eapply image_scalar_store; [exact StoreB|constructor|].
      eapply image_scalar_store; [exact StoreA|constructor|].
      eapply image_scalar_store; [exact StoreCap|constructor|now apply Publish]. }
    split.
    { eapply writes_join; [exact Writes|].
      eapply writes_join; [eapply writes_store; [exact StoreCap|now right;left]|].
      eapply writes_join; [eapply writes_store; [exact StoreA|now right;left]|].
      eapply writes_store; [exact StoreB|now right;left]. }
    split; [|exact Tail].
    set (init := MainSharedInit.initialized_shared cap addr) in *.
    rewrite <- (sepcon_assoc init), (sepcon_comm init (run_args * capacity)),
      (sepcon_assoc (run_args * capacity)), (sepcon_assoc run_args capacity) in Pool.
    exact Pool.
Qed.

Theorem main_mmap_event_returns_from_buffer_initializer program w replied pid p k le te run cfg b cap sid jm R
    now sleeps out :
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid (ProcessCore.Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _buffer_init = None -> PTree.get pid sleeps = None -> 2 <= cap <= 32 ->
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef sid *
    (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * R)) (m_phi jm) ->
  exists after m view tail,
    ProcessLinuxFile.linux_file_c_steps pid
      (ProcessWritev.file_host (ProcessSleep.timed_host replied now sleeps) out)
      (ProcessWritev.file_host (ProcessSleep.timed_host after now sleeps) out) /\
    PTree.get pid (ProcessCore.processes after) = Some (ProcessCore.process
      (ProcessCore.parent_pid p) (ProcessCore.errno_cell p)
      (ProcessCore.Running (Returnstate Vundef (MainBufferEntry.buffer_continuation k le te b cap tail) m))) /\
    ProcessCore.mapping after = Some view /\ ProcessCore.shared_block view = b /\
    List.length (ProcessCore.shared_bytes view) = List.length (SharedInit.zero_bytes SharedInit.shared_size) /\
    BufferCheckExecution.buffer_words m b cap 0 0 /\
    ProcessCore.import_shared (Some view) m = Some m.
Proof.
  intros Linked Mapped Present Waiting Run Config Global Awake Bounds Owns.
  destruct (main_mmap_event_returns_initialized_pool program w replied pid p k le te run cfg b cap sid jm R
    now sleeps out Linked Mapped Present Waiting Run Config Global Awake Bounds Owns)
    as (after & returned & view & tail & Scheduled & Found & Map & Block & Length & Words & Sync & _).
  exists after, (m_dry returned), view, tail. repeat (first [assumption | split]).
Qed.
