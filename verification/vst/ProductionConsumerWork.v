From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionConsumerBegin ProductionConsumerFrame ProductionConsumerLog
  ProductionConsumerLoop ProductionConsumerRecord ProductionConsumerResume ProductionConsumerRoutes ProductionConsumerTask
  ProductionControl ProductionDelay ProductionExecution ProductionLaneBatch ProductionMutex ProductionMutexEntry
  ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSleepSchedule ProductionTraceCall ProductionWorkerBound SysV.
From SemFlow Require Buffer ConfigActors Input Observation ProductionComposition ProductionDiagnostics ProductionProgress
  ProgramLink ScalarStore TraceCall TraceClight TraceRecordProof WorkerDelay WritevMemory.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation work a := (Input.work_ms (ConfigActors.actor_delay a)).

Local Lemma payload_load jm x j P : (holding x j P * TT)%logic (m_phi jm) ->
  Mem.load Mint32 (m_dry jm) x 12 = Some (Vint (Buffer.item_value j)).
Proof.
  intro Own. unfold holding in Own. rewrite local_task_fields in Own. unfold local_payload in Own.
  rewrite (VST.msl.seplog.sepcon_comm (TraceRecordProof.task_fields _)), !VST.msl.seplog.sepcon_assoc in Own.
  pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh TraceRecordProof.t_task [StructField TraceClight._value]
    (Vint (Buffer.item_value j)) (ptr x)) Own) as (u & v & _ & [Field _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Own by exact Field.
  exact (ScalarStore.load_owned_scalar jm tint Mint32 _ (Vint (Buffer.item_value j)) _ (Vint (Buffer.item_value j))
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Own).
Qed.

Lemma calculation_guard ep b rb cfg i actors tasks x sid P j job conf base :
  consumer_frame ep b rb cfg i actors tasks x sid P -> x <> b -> task_origin conf tasks j job ->
  (holding x j P * TT)%logic (m_phi base) -> refresh_guard b (m_dry base) (calculation_reads rb sid x job).
Proof.
  intros Frame Apart (r & _ & _ & Item) Own.
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & Loads).
  eapply private_frame_guard; [exact Private|exact Own|]. intros jm Kept. split; [exact (proj2 (Loads jm Kept))|].
  pose proof (payload_load _ _ _ _ Kept) as Read. rewrite Item in Read. exact Read.
Qed.

Theorem deadline_consumer_pause points program call run release w stop pid parent ep b freed k te rb cfg i actors tasks x sid P j :
  let a := Znth i actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (release < w <= stop)%nat -> private_deadline run pid stop -> x <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= work a <= 3000 -> consumer_frame ep b rb cfg i actors tasks x sid P -> consumer_regs te rb cfg i a pid ->
  Mem.valid_block (m_dry freed) b -> (holding x j P * TT)%logic (m_phi freed) ->
  at_control pid parent ep b (m_dry freed) (Returnstate (Vint Int.zero) (finish_cont k x te)) (at_state run w) ->
  exists t after out, (release < t <= stop)%nat /\ no_commit run pid w t /\ run_time run release + Observation.nanos (work a) <= run_time run t /\
    consumer_regs out rb cfg i a pid /\ Mem.valid_block (m_dry after) b /\ (holding x j P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (pause_cont k x out)) (at_state run t).
Proof.
  intros a Linked Exec Healthy Time End Apart Index Size Range Frame FinishRegs Fresh Preserved Back.
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & _).
  destruct (holding_errno _ _ _ _ _ _ _ _ _ _ j Frame) as (eb & eo & F & -> & Err & Eq).
  destruct (holding_snapshot _ _ _ _ _ _ _ _ _ _ _ _ Frame Fresh Preserved) as (Snap & Read).
  pose proof (role_field_loads _ _ _ _ _ _ _ _ _ Snap Index Size) as Fields.
  destruct Snap as [_ (? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & Cfg & _)].
  destruct (pause_path _ k x _ _ _ _ _ _ Linked FinishRegs) as (PauseRegs & Pause).
  destruct (deadline_private_guarded_path _ _ _ _ w stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (role_fields_refresh _ _ _ _ _ Cfg Fields) Pause Back) as (s & S & Path & Delay).
  rewrite Eq in Private, Preserved.
  destruct (deadline_delay_ms _ _ _ _ s stop _ _ eb eo b freed (pause_cont k x _) (work a) F
    Linked Exec Healthy ltac:(lia) End Fresh Range Err Private Preserved Delay) as (t & after & T & Quiet & Elapsed & Valid' & Own' & Ret).
  rewrite <- Eq in Own'. exists t, after, (pause_regs te a).
  split; [lia|]. split; [exact (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Path) Quiet)|].
  refine (conj _ (conj PauseRegs (conj Valid' (conj Own' Ret)))).
  pose proof (ProductionProgress.execution_clock_monotone _ _ _ _ release s Exec ltac:(lia)) as Clock.
  unfold Observation.nanos, WorkerDelay.ns_ms, run_time in *. lia.
Qed.

Theorem bounded_consumer_pause points program call run release w stop pid parent ep b freed k te rb cfg i actors tasks x sid P j :
  let a := Znth i actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (release < w < stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= work a <= 3000 -> consumer_frame ep b rb cfg i actors tasks x sid P -> consumer_regs te rb cfg i a pid ->
  Mem.valid_block (m_dry freed) b -> (holding x j P * TT)%logic (m_phi freed) ->
  at_control pid parent ep b (m_dry freed) (Returnstate (Vint Int.zero) (finish_cont k x te)) (at_state run w) ->
  exists t after out, (release < t < stop)%nat /\ no_commit run pid w t /\ run_time run release + Observation.nanos (work a) <= run_time run t /\
    consumer_regs out rb cfg i a pid /\ Mem.valid_block (m_dry after) b /\ (holding x j P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (pause_cont k x out)) (at_state run t).
Proof.
  intros a L E H T End A I S R F G V Owned B.
  destruct (deadline_consumer_pause _ _ _ _ release w stop _ _ _ _ _ k te _ _ i _ _ _ _ _ _ L E H ltac:(lia)
    (or_introl End) A I S R F G V Owned B) as (t & after & out & U & Q & D & Reg & Live & Own & Back).
  assert (t <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Back).
  exists t,after,out. split; [lia|exact (conj Q (conj D (conj Reg (conj Live (conj Own Back)))))].
Qed.

Theorem bounded_consumer_release points program call run n stop pid parent ep b base k te rb cfg i actors tasks x sid P j job conf :
  let a := Znth i actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n < stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= work a <= 3000 -> work_guard_invariant run stop pid parent ep b rb cfg i actors tasks x sid ->
  task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_frame ep b rb cfg i actors tasks x sid P ->
  consumer_regs te rb cfg i a pid -> Mem.valid_block (m_dry base) b -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run n) ->
  exists get na nb release t after out, (n < get < release)%nat /\ (release < t < stop)%nat /\
    consumer_row run pid b cfg i a tasks conf get (Observation.Dequeue job na nb) /\
    batch_event run release pid sid (finish_get_batch (lane a)) Committed /\
    run_time run release + Observation.nanos (work a) <= run_time run t /\
    consumer_regs out rb cfg i a pid /\ Mem.valid_block (m_dry after) b /\ (holding x j P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (pause_cont k x out)) (at_state run t).
Proof.
  intros a Linked Exec Healthy Time End Apart Index Size Range Guard Origin Lane Frame Regs Live Own At.
  destruct (taken_path _ k x _ _ _ _ _ _ Linked Regs) as (TakenRegs & Route).
  destruct (bounded_control_path _ _ _ _ n stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Route At) as (q & Q & Call).
  destruct (bounded_work_log _ _ _ _ q stop _ _ _ _ base (taken_cont k x (taken_regs te)) _ _ _ _ _ _ _ _ _ _ _ Taken
    Linked Exec Healthy (proj2 Q) End I Apart Guard Origin Lane Frame Live Own Call)
    as (get & u & logged & na & nb & Get & U & Row & Valid & Kept & Return).
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & Loads).
  destruct (finish_path _ k x _ _ _ _ _ _ sid Linked TakenRegs) as (FinishRegs & Finish).
  destruct (bounded_guarded_path _ _ _ _ u stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (private_frame_guard _ _ _ _ Private Kept (fun m H => proj2 (Loads m H))) Finish Return) as (v & V & Batch).
  destruct (holding_errno _ _ _ _ _ _ _ _ _ _ j Frame) as (eb & eo & F & -> & Err & Eq).
  rewrite Eq in Private, Kept.
  destruct (bounded_lane_batch _ _ _ _ v stop _ _ eb eo b logged FinishGet (finish_cont k x (finish_regs (taken_regs te) sid))
    sid (lane a) F Linked Exec Healthy ltac:(lia) End Valid I Err Private Kept Batch)
    as (release & w & freed & Release & W & Event & _ & _ & Fresh & Preserved & Back).
  rewrite <- Eq in Preserved.
  destruct (bounded_consumer_pause _ _ _ _ release w stop _ _ _ _ freed k _ _ _ _ _ _ _ _ _ _
    Linked Exec Healthy ltac:(lia) End Apart Index Size Range Frame FinishRegs Fresh Preserved Back)
    as (t & after & out & Later & _ & Result).
  exists get, (Z.to_nat na), (Z.to_nat nb), release, t, after, out.
  split; [lia|exact (conj Later (conj Row (conj Event Result)))].
Qed.

Theorem bounded_consumer_resume points program call run n stop pid parent ep b base k te rb cfg i actors tasks x sid P j job conf :
  let a := Znth i actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n < stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b ->
  work_guard_invariant run stop pid parent ep b rb cfg i actors tasks x sid ->
  task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_frame ep b rb cfg i actors tasks x sid P ->
  consumer_regs te rb cfg i a pid -> Mem.valid_block (m_dry base) b -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (pause_cont k x te)) (at_state run n) ->
  exists lock done request unlock next after out, (n < lock < done)%nat /\ (done < request < unlock)%nat /\
    (unlock < next < stop)%nat /\ batch_event run lock pid sid lock_batch Committed /\
    consumer_row run pid b cfg i a tasks conf done (Observation.Result job (Input.process_task job)) /\
    consumer_row run pid b cfg i a tasks conf request Observation.RequestGet /\
    batch_event run unlock pid sid unlock_batch Committed /\
    consumer_at run pid parent ep b k rb cfg i a x actors tasks sid next after out.
Proof.
  intros a Linked Exec Healthy Time End Apart Guard Origin Lane Frame Regs Live Own At.
  destruct (calculation_path _ k x _ _ _ _ _ _ sid job Linked Regs) as (LRegs & Result & Calculate).
  destruct (bounded_guarded_path _ _ _ _ n stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (calculation_guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Apart Origin Own) Calculate At) as (q & Q & Lock).
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & Loads).
  destruct (holding_errno _ _ _ _ _ _ _ _ _ _ j Frame) as (eb & eo & F & -> & Err & Eq).
  rewrite Eq in Private, Own.
  destruct (bounded_mutex _ _ _ _ q stop _ _ eb eo b base (lock_cont k x (lock_regs te sid job)) false sid F
    Linked Exec Healthy ltac:(lia) End Live I Err Private Own Lock) as (lock & u & locked & L & U & Held & _ & _ & V1 & H1 & Back).
  rewrite <- Eq in H1. set (lt := lock_regs te sid job) in *.
  destruct (done_path _ k x _ _ _ _ _ _ job Linked LRegs Result) as (DRegs & Complete).
  destruct (bounded_control_path _ _ _ _ u stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Complete Back) as (v & V & Done).
  destruct (bounded_work_log _ _ _ _ v stop _ _ _ _ locked (done_cont k x (done_regs lt)) _ _ _ _ _ _ _ _ _ _ _ Completed
    Linked Exec Healthy (proj2 V) End I Apart Guard Origin Lane Frame V1 H1 Done)
    as (done & w & logged & da & db & D & W & Row & V2 & H2 & Logged).
  destruct (again_path _ k x _ _ _ _ _ _ Linked DRegs) as (ARegs & Request).
  destruct (bounded_control_path _ _ _ _ w stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Request Logged) as (s & S & AgainAt).
  destruct (bounded_work_log _ _ _ _ s stop _ _ _ _ logged (again_cont k x (again_regs (done_regs lt))) _ _ _ _ _ _ _ _ _ _ _ Again
    Linked Exec Healthy (proj2 S) End I Apart Guard Origin Lane Frame V2 H2 AgainAt)
    as (request & t & asked & ra & rb' & R & T & Req & V3 & H3 & Asked).
  destruct (resume_path _ k x _ _ _ _ _ _ sid Linked ARegs) as (URegs & Release).
  destruct (bounded_guarded_path _ _ _ _ t stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (private_frame_guard _ _ _ _ (proj1 (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart)) H3 (fun m H => proj2 (Loads m H)))
    Release Asked) as (r & H & Unlock).
  rewrite Eq in H3. set (ut := resume_regs (again_regs (done_regs lt)) sid) in *.
  destruct (bounded_mutex _ _ _ _ r stop _ _ eb eo b asked (resume_cont k x ut) true sid F
    Linked Exec Healthy ltac:(lia) End V3 I Err Private H3 Unlock) as (unlock & z & after & E & Z & Free & _ & _ & V4 & H4 & Returned).
  rewrite <- Eq in H4. destruct (holding_snapshot _ _ _ _ _ _ _ _ _ _ _ _ Frame V4 H4) as (Snapshot & Read).
  destruct (next_path program k x _ _ _ _ _ _ URegs) as (Out & Next).
  destruct (bounded_control_path _ _ _ _ z stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Next Returned) as (next & N & Head).
  exists lock, done, request, unlock, next, after, (next_regs ut).
  refine (conj _ (conj _ (conj _ (conj Held (conj Row (conj Req (conj Free (conj Out (conj Snapshot (conj Read Head)))))))))); lia.
Qed.

Theorem bounded_consumer_work points program call run begin n stop pid parent ep b base k te rb cfg i actors tasks x sid P j job conf :
  let a := Znth i actors in let row := consumer_row run pid b cfg i a tasks conf in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (begin <= n < stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  0 <= work a <= 3000 -> work_guard_invariant run stop pid parent ep b rb cfg i actors tasks x sid ->
  task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_frame ep b rb cfg i actors tasks x sid P ->
  consumer_regs te rb cfg i a pid -> Mem.valid_block (m_dry base) b -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run n) ->
  exists get na nb release lock done request unlock next after out,
    processed run pid sid row a begin job get na nb release lock done request unlock next /\ (next < stop)%nat /\
    consumer_at run pid parent ep b k rb cfg i a x actors tasks sid next after out.
Proof.
  intros a row Linked Exec Healthy Time End Apart Index Size Range Guard Origin Lane Frame Regs Live Own At.
  destruct (bounded_consumer_release _ _ _ _ n stop _ _ _ _ base k te _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy (proj2 Time)
    End Apart Index Size Range Guard Origin Lane Frame Regs Live Own At)
    as (get & na & nb & release & t & mid & regs & G & T & Get & Release & Elapsed & Saved & Valid & Kept & Back).
  destruct (bounded_consumer_resume _ _ _ _ t stop _ _ _ _ mid k regs _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy (proj2 T)
    End Apart Guard Origin Lane Frame Saved Valid Kept Back)
    as (lock & done & request & unlock & next & after & out & D & R & N & Lock & Done & Req & Free & Next).
  exists get, na, nb, release, lock, done, request, unlock, next, after, out. refine (conj _ (conj (proj2 N) Next)).
  refine (conj _ (conj _ (conj R (conj (proj1 N) (conj Lane (conj Get (conj Release (conj _
    (conj Lock (conj Done (conj Req Free))))))))))); try lia.
  exact (Z.le_trans _ _ _ Elapsed (ProductionProgress.execution_clock_monotone _ _ _ _ t done Exec ltac:(lia))).
Qed.
