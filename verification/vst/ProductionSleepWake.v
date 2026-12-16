From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionDelayControl ProductionDelayMemory
  ProductionExecution ProductionParent ProductionSleepSchedule ProductionStartupFrame ProductionWorkerBound.
From SemFlow Require ProcessPrivateStore ProcessProjectionLifecycle ProductionComposition ProductionDiagnostics
  SharedProjection ProductionProgress WorkerDelay WorkerSpawnResources.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation duration := WorkerDelay.ts_duration.

Lemma copied_duration time k slot te m req s ns :
  read_timespec m (Vptr slot Ptrofs.zero) = Some (s, ns) -> enter_sleep time (sleep_request k slot te m) req ->
  req = sleeping (Vptr slot Ptrofs.zero) s ns time (sleep_cont k slot te).
Proof.
  intros Load Enter. inversion Enter; subst. congruence.
Qed.

Local Lemma remainder_sync b bytes m slot eb eo s ns written out :
  import_shared (Some (shared_view b bytes)) m = Some m -> slot <> b -> eb <> b ->
  write_timespec m (Vptr slot Ptrofs.zero) s ns = Some written ->
  Mem.store Mint32 written eb (Ptrofs.unsigned eo) (int_arg 4) = Some out ->
  import_shared (Some (shared_view b bytes)) out = Some out /\ Mem.nextblock out = Mem.nextblock m.
Proof.
  intros Sync Stack Errno Write Error.
  change (match Mem.store Mint64 m slot 0 (ticks s) with
    | Some m => Mem.store Mint64 m slot 8 (ticks ns) | None => None end = Some written) in Write.
  destruct (Mem.store Mint64 m slot 0 (ticks s)) as [middle|] eqn:First; [|discriminate].
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Stack First) as A.
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ A Stack Write) as B.
  split; [exact (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ B Errno Error)|].
  now rewrite (Mem.nextblock_store _ _ _ _ _ _ Error), (Mem.nextblock_store _ _ _ _ _ _ Write),
    (Mem.nextblock_store _ _ _ _ _ _ First).
Qed.

Definition sleep_outcome run pid parent eb eo b k slot te (P : mpred) s ns start finish :=
  let ep := Vptr eb eo in let cont := sleep_cont k slot te in
  exists after, Mem.valid_block (m_dry after) b /\
  ((action_at run finish = Some (KernelEvent (LeftSleep pid DeadlineReached)) /\
    run_time run start + duration s ns <= run_time run finish /\
    (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (int_arg 0) cont) (at_state run (S finish))) \/
   exists rem_s rem_ns, action_at run finish = Some (KernelEvent (LeftSleep pid (SignalDelivered rem_s rem_ns))) /\
    WorkerDelay.ts_norm rem_s rem_ns /\ run_time run start + duration s ns <= run_time run finish + duration rem_s rem_ns /\
    interrupted eb eo (m_dry after) /\ (timer_frame slot (ticks rem_s) (ticks rem_ns) P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (int_arg (-1)) cont) (at_state run (S finish))).

Local Lemma refresh_timer pid parent ep b base k slot te ticket s ns P current before :
  timer_at pid parent ep b (m_dry base) k slot te ticket current -> replay_context current pid before ->
  slot <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  exists archived fresh, current_process before pid = Some (process parent ep (Running (sleep_request k slot te archived))) /\
    Maps.PTree.get pid (pending_sleeps (runtime before)) = ticket /\
    import_shared (visible_mapping before (Some pid)) archived = Some fresh /\
    read_timespec fresh (Vptr slot Ptrofs.zero) = Some (s, ns).
Proof.
  intros (old & bytes & archived & Found & Pending & Map & Size & Import) (Proc & Sleep & Back) Slot Private Norm Owned.
  destruct (Back _ _ Map) as (now & View & Len).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ (eq_trans Size Len) Import) as (fresh & Direct & Refresh).
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct
    (timer_frame_private _ _ _ _ _ Slot Private now) Owned) as (jm & Dry & Frame).
  exists archived, fresh. rewrite Proc, Sleep, View. refine (conj Found (conj Pending (conj Refresh _))).
  unfold timer_frame in Frame. rewrite VST.msl.seplog.sepcon_assoc in Frame.
  rewrite <- Dry. exact (timer_load _ _ _ _ _ Norm Frame).
Qed.

Lemma timer_can_begin pid parent ep b base k slot te s ns P :
  slot <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  forall s0, timer_at pid parent ep b (m_dry base) k slot te None s0 -> can_replay s0 pid.
Proof.
  intros Stack Private Norm Owned. intros s0 Here prog ext before Link Context.
    destruct (refresh_timer _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Context Stack Private Norm Owned)
      as (archived & fresh & Found & Free & Import & Load).
    set (req := sleeping (Vptr slot Ptrofs.zero) s ns (monotonic_now (runtime before)) (sleep_cont k slot te)).
    exists (KernelEvent (EnteredSleep pid)), (project_kernel ext before (EnteredSleep pid)
      (timed_host (timed_process_host (runtime_for before (Some pid))) (monotonic_now (runtime before))
        (Maps.PTree.set pid req (pending_sleeps (runtime before))))).
    split; [reflexivity|]. apply ProductionKernel. cbn [timed_actor].
    unfold runtime_for, visible_mapping, current_process, host_of in *. destruct (uses_shared_view before (Some pid));
      destruct (runtime before) as [w time sleeps]; cbn [timed_process_host pending_sleeps monotonic_now] in *;
      eapply ScheduleBegin with (s:=sleep_request k slot te archived) (memory:=fresh);
      [exact Free|exact Found|reflexivity|exact Import|constructor; assumption
      |exact Free|exact Found|reflexivity|exact Import|constructor; assumption].
Qed.

Lemma timer_can_wait pid parent ep b base k slot te s ns P time :
  slot <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  forall s0, timer_at pid parent ep b (m_dry base) k slot te
    (Some (sleeping (Vptr slot Ptrofs.zero) s ns time (sleep_cont k slot te))) s0 ->
    sleep_replay s0 pid (sleeping (Vptr slot Ptrofs.zero) s ns time (sleep_cont k slot te)).
Proof.
  intros Stack Private Norm Owned. intros s0 Here before p st Context Present LiveAt Begun.
    destruct (refresh_timer _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Context Stack Private Norm Owned)
      as (archived & fresh & Found & Pending & Sync & Read).
    rewrite Found in Present. injection Present as <-. injection LiveAt as <-.
    exists fresh. split; [exact Sync|]. right. right. eexists. split; [exact Pending|].
    split; [constructor; assumption|]. split; [exact Begun|].
    eexists DeadlineReached,_,_. split; [constructor; lia|exact (shared_snapshot_round_trip _ _ _ Sync)].
Qed.

Definition sleep_fault run pid parent eb eo b k slot te (P : mpred) s ns finish :=
  exists after err, Mem.valid_block (m_dry after) b /\ (err = 14 \/ err = 22) /\
    action_at run finish = Some (KernelEvent (LeftSleep pid (SleepFailed err))) /\
    Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg err) /\
    (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi after) /\
    at_control pid parent (Vptr eb eo) b (m_dry after) (Returnstate (int_arg (-1)) (sleep_cont k slot te)) (at_state run (S finish)).

Lemma wake_result run pid parent eb eo b base k slot te R s ns start finish event :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  Mem.valid_block (m_dry base) b -> slot <> b -> eb <> b -> private_to b P ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  action_at run finish = Some event ->
  timer_effect pid parent ep b (m_dry base) k slot te
    (Some (sleeping (Vptr slot Ptrofs.zero) s ns (run_time run start) (sleep_cont k slot te)))
    (at_state run finish) event (at_state run (S finish)) ->
  sleep_outcome run pid parent eb eo b k slot te P s ns start finish \/
  sleep_fault run pid parent eb eo b k slot te P s ns finish.
Proof.
  intros ep P Live Stack Errno Private Owned WakeEvent (current & fresh & Import & wake & next & archived & -> & Wake & Resume).
  pose proof (timer_frame_private slot b (ticks s) (ticks ns) P Stack Private) as Outside.
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import (Outside current) Owned)
    as (jm & Dry' & Cells). subst fresh.
  pose proof (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Import) as Sync.
  assert (Valid : Mem.valid_block (m_dry jm) b).
  { unfold Mem.valid_block. now rewrite (Mem.nextblock_storebytes _ _ _ _ _ Import). }
  destruct Wake as [Before Budget|rs rn written out Before Normal Budget Write Error|err out Before Class Error].
  - left. exists jm. split; [exact Valid|]. left. refine (conj WakeEvent (conj Budget (conj Cells _))).
    exact (Resume _ _ _ eq_refl Sync).
  - left. change (write_timespec (m_dry jm) (Vptr slot Ptrofs.zero) rs rn = Some written) in Write.
    change (Mem.store Mint32 written eb (Ptrofs.unsigned eo) (int_arg 4) = Some out) in Error.
    destruct (remainder_sync _ _ _ _ _ _ _ _ _ _ Sync Stack Errno Write Error) as (Current & Blocks).
    unfold timer_frame, P in Cells. rewrite !VST.msl.seplog.sepcon_assoc in Cells.
    destruct (interrupted_timer_frame _ _ _ _ _ _ _ _ _ _ _ Cells Write Error) as (after & DryAfter & Updated).
    exists after. split; [unfold Mem.valid_block; now rewrite DryAfter, Blocks|]. right. exists rs, rn.
    refine (conj WakeEvent (conj Normal (conj Budget (conj _ (conj _ _))))).
    + unfold interrupted. rewrite DryAfter, (Mem.load_store_same _ _ _ _ _ _ Error). reflexivity.
    + unfold timer_frame, P. now rewrite !VST.msl.seplog.sepcon_assoc.
    + rewrite DryAfter. exact (Resume _ _ _ eq_refl Current).
  - right. change (Mem.store Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) (int_arg err) = Some out) in Error.
    pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Errno Error) as Current.
    set (T := timer_cells slot (ticks s) (ticks ns)).
    assert (Reorder : (timer_frame slot (ticks s) (ticks ns) P * TT)%logic =
        (errno_bytes eb eo * (T * (R * TT)))%logic).
    { unfold timer_frame, P, T. apply VST.msl.seplog.pred_ext; cancel. }
    change ((timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi jm)) in Cells.
    rewrite Reorder in Cells.
    destruct (ProductionWaitFrame.errno_bytes_store _ _ _ _ _ _ Cells Error) as (after & DryAfter & Updated).
    exists after, err. split; [unfold Mem.valid_block; now rewrite DryAfter, (Mem.nextblock_store _ _ _ _ _ _ Error)|].
    refine (conj Class (conj WakeEvent (conj _ (conj _ _)))).
    + rewrite DryAfter, (Mem.load_store_same _ _ _ _ _ _ Error). reflexivity.
    + rewrite Reorder. exact Updated.
    + rewrite DryAfter. exact (Resume _ _ _ eq_refl Current).
Qed.

Theorem deadline_nanosleep points program call run n stop pid parent eb eo b base k slot te R s ns :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (sleep_request k slot te) (at_state run n) ->
  exists start finish, (n <= start < finish)%nat /\ (finish < stop)%nat /\
    action_at run start = Some (KernelEvent (EnteredSleep pid)) /\ no_commit run pid n (S finish) /\
    sleep_outcome run pid parent eb eo b k slot te P s ns start finish.
Proof.
  intros ep P Exec Healthy Time End Live Stack Errno Private Norm Owned At.
  pose proof (timer_frame_private slot b (ticks s) (ticks ns) P Stack Private) as Outside.
  pose proof (timer_can_begin pid parent ep b base k slot te s ns P Stack Private Norm Owned) as BeginReady.
  destruct (deadline_timer_step _ _ _ _ _ _ pid parent ep b (m_dry base) k slot te None Exec Healthy Time End
    (or_intror BeginReady) At)
    as (start & event & Begin & Wait & Action & bytes & m & Direct & req & -> & Enter & Waiting).
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct (Outside bytes) Owned)
    as (ready & Dry & Frame).
  unfold timer_frame in Frame. rewrite VST.msl.seplog.sepcon_assoc in Frame.
  rewrite <- Dry in Enter. pose proof (timer_load _ _ _ _ _ Norm Frame) as Load.
  apply (copied_duration _ _ _ _ _ _ _ _ Load) in Enter. subst req.
  assert (Ticket : stack_ticket (sleeping (Vptr slot Ptrofs.zero) s ns (run_time run start) (sleep_cont k slot te))).
  { unfold stack_ticket. do 5 eexists. exists WorkerClight._remaining, slot, WorkerDelay.t_timespec, Ptrofs.zero.
    split; [reflexivity|]. split; [reflexivity|]. split; [apply Maps.PTree.gss|reflexivity]. }
  pose proof (timer_can_wait pid parent ep b base k slot te s ns P (run_time run start) Stack Private Norm Owned) as AsleepReady.
  destruct (deadline_timer_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Some (sleeping (Vptr slot Ptrofs.zero) s ns (run_time run start) (sleep_cont k slot te))) Exec Healthy (proj2 Begin) End
    (or_intror (fun s0 Here => conj Ticket (AsleepReady s0 Here))) Waiting)
    as (finish & event & Done & Asleep & WakeEvent & Effect).
  destruct (wake_result _ _ _ _ _ _ _ _ _ _ R s ns start finish _ Live Stack Errno Private Owned WakeEvent Effect)
    as [Result|(after & err & _ & _ & Bad & _)].
  2: { exfalso. apply Healthy. exists finish, (KernelEvent (LeftSleep pid (SleepFailed err))). exact (conj Bad I). }
  exists start, finish. split; [lia|]. refine (conj (proj2 Done) (conj Action _)).
  split; [|exact Result].
  destruct Effect as (current & fresh & Import & wake & next & archived & -> & Wake & Resume).
  { eapply quiet_join; [exact (quiet_selected _ _ _ _ _ Wait Action ltac:(intros batch Eq; discriminate Eq))|].
    exact (quiet_selected _ _ _ _ _ Asleep WakeEvent ltac:(intros batch Eq; discriminate Eq)). }
Qed.

Theorem bounded_nanosleep points program call run n stop pid parent eb eo b base k slot te R s ns :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (sleep_request k slot te) (at_state run n) ->
  exists start finish, (n <= start < finish)%nat /\ (finish < stop)%nat /\
    action_at run start = Some (KernelEvent (EnteredSleep pid)) /\ no_commit run pid n (S finish) /\
    sleep_outcome run pid parent eb eo b k slot te P s ns start finish.
Proof. intros ep P E H T D. exact (deadline_nanosleep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E H T (or_introl D)). Qed.
