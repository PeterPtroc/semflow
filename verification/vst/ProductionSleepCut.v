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
From SemFlow Require Import ProductionSleepWake ProductionWorkerInterval ProductionWorkerBase.
From SemFlow Require ProgramLink.

Lemma replay_here s pid : replay_context s pid s.
Proof. split; [reflexivity|]. split; [reflexivity|]. intros b old Map. exists old. now split. Qed.

Theorem interruptible_nanosleep points program call run n stop pid parent eb eo b base k slot te R s ns :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  (n <= stop)%nat -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (sleep_request k slot te) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => exists start finish,
    (n <= start < finish)%nat /\ t = S finish /\ action_at run start = Some (KernelEvent (EnteredSleep pid)) /\
    (sleep_outcome run pid parent eb eo b k slot te P s ns start finish \/
     sleep_fault run pid parent eb eo b k slot te P s ns finish)).
Proof.
  intros ep P Link Exec Time Live Stack Errno Private Norm Owned At.
  set (request := fun j => sleeping (Vptr slot Ptrofs.zero) s ns (run_time run j) (sleep_cont k slot te)).
  assert (Begin : worker_cut program (linux points) run pid n stop (fun t => exists j,
      (n <= j)%nat /\ t = S j /\ action_at run j = Some (KernelEvent (EnteredSleep pid)) /\
      timer_at pid parent ep b (m_dry base) k slot te (Some (request j)) (at_state run t))).
  { eapply worker_selection with (P := timer_at pid parent ep b (m_dry base) k slot te None);
      [exact Exec|exact Time|exact At|apply timer_peer| |].
    - intros i Range Here. split.
      + destruct Here as (old & bytes & m & Found & _). eexists _,_. exact (conj Found eq_refl).
      + left. exact (timer_can_begin _ _ _ _ _ _ _ _ _ _ _ Stack Private Norm Owned _ Here program (linux points) _ Link (replay_here _ _)).
    - intros j event Range Here Act Sel Step Other.
      destruct (timer_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Step Sel Other)
        as (bytes & m & Direct & req & -> & Enter & Waiting).
      destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct
        (timer_frame_private _ _ _ _ _ Stack Private bytes) Owned) as (ready & Dry & Frame).
      unfold timer_frame in Frame. rewrite VST.msl.seplog.sepcon_assoc in Frame.
      rewrite <- Dry in Enter. pose proof (timer_load _ _ _ _ _ Norm Frame) as Load.
      apply (copied_duration _ _ _ _ _ _ _ _ Load) in Enter. subst req.
      split; [intros batch Eq; discriminate Eq|]. split.
      + exact (timer_can_begin _ _ _ _ _ _ _ _ _ _ _ Stack Private Norm Owned _ Here).
      + exists j. exact (conj (proj1 Range) (conj eq_refl (conj Act Waiting))). }
  eapply worker_bind; [exact Begin|]. intros t Bounds (start & Later & -> & Action & Waiting).
  eapply worker_selection; [exact Exec|exact (proj2 Bounds)|exact Waiting|apply timer_peer| |].
  - intros i Range Here. pose proof Here as (old & bytes & m & Found & _). split.
    + eexists _,_. exact (conj Found eq_refl).
    + right. eexists _,_. refine (conj Found (conj eq_refl _)).
      exact (timer_can_wait _ _ _ _ _ _ _ _ _ _ _ (run_time run start) Stack Private Norm Owned _ Here
        _ _ _ (replay_here _ _) Found eq_refl (ProductionProgress.execution_clock_monotone _ _ _ _ start i Exec ltac:(lia))).
  - intros j event Range Here Act Sel Step Other.
    pose proof (timer_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Step Sel Other) as Effect. split.
    + destruct Effect as (current & fresh & Import & wake & next & archived & -> & _). intros batch Eq. discriminate Eq.
    + split.
      * destruct Effect as (current & fresh & Import & wake & next & archived & -> & _).
        intros req Pending. pose proof Here as (old & bytes & m & Found & Sleep & _).
        rewrite Sleep in Pending. injection Pending as <-. split.
        -- unfold stack_ticket. do 5 eexists. exists WorkerClight._remaining, slot, WorkerDelay.t_timespec, Ptrofs.zero.
           split; [reflexivity|]. split; [reflexivity|]. split; [apply Maps.PTree.gss|reflexivity].
        -- exact (timer_can_wait _ _ _ _ _ _ _ _ _ _ _ (run_time run start) Stack Private Norm Owned _ Here).
      * exists start,j. split; [lia|]. refine (conj eq_refl (conj Action _)).
      exact (wake_result _ _ _ _ _ _ _ _ _ _ R s ns start j _ Live Stack Errno Private Owned Act Effect).
Qed.
