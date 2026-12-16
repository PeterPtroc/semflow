From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Maps.
From SemFlow Require Import Ipc IpcPublishEntry IpcPublishReturn KernelCalls KernelOracle ProcessCore ProcessSleep ProcessWritev SysV.
From SemFlow Require IpcApply KernelCallComposition ProcessLinuxFile ProgramLink SemopMemory WaitOracle WritevMemory.

Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Theorem publish_batch_commits lane n before adj :
  Protocol.mutex before = 0 -> Protocol.mutex adj = 1 ->
  in_sem_range (sem_get before (ready_key lane) + n) ->
  let values := sem_set (adjust before (ready_key lane) n) Mutex 1 in
  let adjusted := sem_set adj Mutex 0 in
  semop_finish (publish_batch lane n) before adj Committed values adjusted.
Proof.
  intros Locked Held Capacity. cbn zeta.
  assert (Undo : undo_batch (publish_batch lane n) adj = sem_set adj Mutex 0).
  { unfold undo_batch, publish_batch, undo_step, adjust.
    cbn [fold_left undo_on_exit sem_key sem_delta sem_get]. now rewrite Held. }
  rewrite <- Undo. apply BatchCommit.
  assert (Check : range_check (sem_get before (ready_key lane) + n) = true)
    by (apply range_check_spec; exact Capacity).
  destruct lane; destruct before as [mu emp qa qb ra rb]; simpl in Locked; subst mu;
    cbn [publish_batch ready_key checked_batch run_op adjust sem_key sem_delta sem_get sem_set
      Protocol.mutex Protocol.ready_a Protocol.ready_b] in Check |- *;
    now rewrite Check.
Qed.

Local Lemma committed_effect_unique batch before adj x y x' y' :
  semop_finish batch before adj Committed x y ->
  semop_finish batch before adj Committed x' y' -> x = x' /\ y = y'.
Proof. intros Left Right. inversion Left; inversion Right; subst; split; congruence. Qed.

Theorem scheduled_ipc_publish_commit_enabled program w now sleeps out pid p k te sid lane n b jm view F before :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> 1 <= n <= 8 ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (publish_request k sid lane n b te (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (batch_at Tsh (publish_batch lane n) (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  semaphore_set w = Some (sid, before) -> Protocol.mutex before = 0 -> Protocol.mutex (adjustment w pid) = 1 ->
  in_sem_range (sem_get before (ready_key lane) + n) ->
  exists after,
    ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
      (FileTimedEvent (ProcessAction pid (SemopEnded (publish_batch lane n) Committed))) after.
Proof.
  intros Linked Idle Count Found At Mapped Current Owned Live Locked Held Capacity.
  pose proof (SemopMemory.production_semop_batches_fit lane n Count) as Bounds.
  rewrite Forall_forall in Bounds.
  destruct (Bounds (publish_batch lane n) ltac:(cbn; auto)) as (_ & Deltas).
  pose proof (SemopMemory.read_owned_semop_batch jm Tsh (publish_batch lane n) b Ptrofs.zero F
    readable_share_top Deltas Owned) as Read.
  pose proof (publish_batch_commits lane n before (adjustment w pid) Locked Held Capacity) as Commit.
  assert (Import : import_shared (mapping w) (m_dry jm) = Some (m_dry jm)) by now rewrite Mapped.
  eexists. apply ScheduledTimed. apply ScheduleOrdinary; [exact Idle |].
  apply ProcessLinuxFile.stock_fragment_is_linux_fragment. exists program. split; [exact Linked |].
  eapply Scheduled with (p := p) (original := publish_request k sid lane n b te (m_dry jm))
    (synchronized := m_dry jm).
  - exact Found.
  - exact At.
  - exact Import.
  - cbn [publish_request IpcApply.at_apply_semop with_mem].
    eapply ReduceSemop with (err := 0).
    + change (1 <= 2 <= 3). lia.
    + exact Read.
    + exact Live.
    + exact Commit.
    + reflexivity.
  - exact (shared_snapshot_round_trip _ _ _ Import).
Qed.

Theorem scheduled_ipc_publish_commits program w now sleeps out pid p k te sid lane n b jm view e waits semops F before :
  let batch := publish_batch lane n in
  let values := sem_set (adjust before (ready_key lane) n) Mutex 1 in
  let adjusted := sem_set (adjustment w pid) Mutex 0 in
  let history' := kernel_history waits (attempt sid batch 0 e :: semops) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k -> 1 <= n <= 8 ->
  PTree.get pid (processes w) = Some p -> life p = Running (publish_request k sid lane n b te (m_dry jm)) ->
  IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 2 ->
  mapping w = Some view -> b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) -> oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) *
    KernelCallComposition.semop_cells Tsh batch (Vptr b Ptrofs.zero) (errno_cell p) e F)%logic (m_phi jm) ->
  semaphore_set w = Some (sid, before) -> Protocol.mutex before = 0 -> Protocol.mutex (adjustment w pid) = 1 ->
  in_sem_range (sem_get before (ready_key lane) + n) ->
  exists after final,
    ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
      (FileTimedEvent (ProcessAction pid (SemopEnded batch Committed))) after /\
    ProcessLinuxFile.linux_file_c_steps pid after
      (file_host (timed_host (update_life (after_semop w pid sid values adjusted) pid p
        (Running (Returnstate (Vint Int.zero) k (m_dry final)))) now sleeps) out) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final history' /\
    app_pred (has_ext history' * (errno_at (errno_cell p) e * F))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Caller Count Found At Params Mapped Private Current ErrnoPrivate Oracle Own
    Live Locked Held Capacity.
  assert (BatchOwn : app_pred (batch_at Tsh (publish_batch lane n) (Vptr b Ptrofs.zero) *
    (has_ext (kernel_history waits semops) * (errno_at (errno_cell p) e * F)))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold KernelCallComposition.semop_cells. cancel. }
  destruct (scheduled_ipc_publish_commit_enabled program w now sleeps out pid p k te sid lane n b jm view _ before
    Linked Idle Count Found At Mapped Current BatchOwn Live Locked Held Capacity) as (after & Step).
  destruct (scheduled_ipc_publish_attempt program w now sleeps out pid p k te sid lane n b (m_dry jm) jm view e
    waits semops F _ after Linked Idle Caller Count Found At Params Mapped Private Current ErrnoPrivate Oracle Own Step)
    as (result & old & values & adjusted & raw & final & next & Event & SetAt & Effect & Path & Route & Sync & History & Resources).
  injection Event as <-. rewrite Live in SetAt. injection SetAt as <-.
  pose proof (publish_batch_commits lane n before (adjustment w pid) Locked Held Capacity) as Expected.
  destruct (committed_effect_unique _ _ _ _ _ _ _ Effect Expected) as (-> & ->).
  destruct Route as (-> & _). exists after, final.
  split; [exact Step |]. split; [exact Path |]. split; [exact Sync |]. split; [exact History |].
  set (frame := (has_ext (kernel_history waits (attempt sid (publish_batch lane n) 0 e :: semops)) *
    (errno_at (errno_cell p) e * F))%logic).
  change (app_pred (VST.msl.seplog.sepcon VST.msl.seplog.emp frame) (m_phi final)) in Resources.
  now rewrite VST.msl.seplog.sepcon_comm, VST.msl.seplog.sepcon_emp in Resources.
Qed.
