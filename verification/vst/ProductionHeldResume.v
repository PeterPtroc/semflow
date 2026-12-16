From SemFlow Require Import ProductionRowReceipt ProductionFiled.
From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionApply ClightControl.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionConsumerFrame ProductionConsumerLog
  ProductionConsumerLoop ProductionConsumerRecord ProductionConsumerResume ProductionConsumerRoutes ProductionConsumerTask
  ProductionConsumerWork ProductionControl ProductionCritical ProductionExecution ProductionHeldEntry ProductionHeldMutex ProductionHeldWork
  ProductionMutex ProductionMutexInterval ProductionPrivateSteps ProductionQueueReplay ProductionRound ProductionSemop
  ProductionWorkerBound SysV TraceRecordProof.
From SemFlow Require ConfigActors Input Observation ProductionComposition ProductionDiagnostics ProductionTraceBudget ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation done := ProductionTraceBudget.DoneRow.
Local Notation again := ProductionTraceBudget.Again.

(* The acquiring event is determined before consulting the global pool.
   A peer can move the queue and the trace cursor while the caller waits. *)
Definition work_after_lock program run conf records tasks b sid pid parent ep first k rb cfg cell actors x job :=
  let a := Znth cell actors in
  forall stop, (first < stop)%nat -> private_deadline run pid stop ->
  forall na nb live i used pending q, free_pool conf tasks (at_state run first) b sid na nb live i ->
    booked conf records i used (done job :: again job :: pending) q -> client_interval program b run (S first) stop ->
    exists d r last, (first < d < r)%nat /\ (r < last <= stop)%nat /\
      (consumer_row run pid b cfg cell a tasks conf d (Observation.Result job (Input.process_task job)) /\
       filing run pid b conf tasks first last d 0 2) /\
      (consumer_row run pid b cfg cell a tasks conf r Observation.RequestGet /\
       filing run pid b conf tasks first last r 1 2) /\
      batch_event run last pid sid unlock_batch Committed /\
      section run pid b sid conf tasks first last na nb live i na nb live (i+2) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+2) /\
      booked conf records (i+2) (again job :: done job :: used) pending q /\
      after_commit run pid last (fun next => exists after regs,
        consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid next after regs).

Theorem deadline_held_consumer_resume points program call run conf records tasks b sid pid parent ep n target
    base k te rb cfg cell actors x P j job :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n <= target)%nat -> private_deadline run pid target ->
  x <> b -> task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_regs te rb cfg cell a pid ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> Mem.valid_block (m_dry base) b ->
  (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (pause_cont k x te)) (at_state run n) ->
  exists first, (n < first <= target)%nat /\ batch_event run first pid sid lock_batch Committed /\
  private_span run pid n first /\
  work_after_lock program run conf records tasks b sid pid parent ep first k rb cfg cell actors x job.
Proof.
  intros a Linked Exec Healthy Valid Time End Apart Origin Lane Regs Frame Live Own At.
  destruct (calculation_path _ k x _ _ _ _ _ _ sid job Linked Regs) as (LRegs & Result & Calculate).
  destruct (deadline_private_guarded_path _ _ _ _ n target _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (calculation_guard _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Apart Origin Own) Calculate At) as (l & L & CalcSpan & Lock).
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & _).
  destruct (holding_errno _ _ _ _ _ _ _ _ _ _ j Frame) as (eb & eo & F & -> & Err & Eq).
  rewrite Eq in Private, Own. set (lt := lock_regs te sid job) in *.
  destruct (deadline_mutex _ _ _ _ l target _ _ eb eo b base (lock_cont k x lt) false sid F
    Linked Exec Healthy ltac:(lia) End Live I Err Private Own Lock)
    as (first & B & Begin & Wait & Resume).
  exists first. split; [lia|]. split; [exact Begin|]. split; [exact (span_join _ _ _ _ _ CalcSpan Wait)|].
  intros stop Strict DoneBy na nb live i used pending q Free Credits Client.
  destruct (Resume stop Strict DoneBy) as (u & U & ReturnSpan & locked & V1 & H1 & Back).
  rewrite <- Eq in H1. destruct (done_path _ k x _ _ _ _ _ _ job Linked LRegs Result) as (DRegs & Complete).
  destruct (deadline_private_guarded_path _ _ _ _ u stop _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy ltac:(lia) DoneBy
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Complete) Back)
    as (v & V & DoneSpan & Done).
  destruct (held_log_begin points program call run conf tasks b sid pid first v na nb live i Linked Exec Free Begin
    ltac:(lia) ltac:(intros z e R; apply Client; lia) (span_join _ _ _ _ _ ReturnSpan DoneSpan)) as (Quiet & Pre & Stage).
  destruct (deadline_held_work_pair points program call run conf records tasks b sid pid parent _ first v stop na nb live i
    locked k (done_regs lt) rb cfg cell actors x P j job used pending q Linked Exec Healthy Valid Credits Free Begin
    ltac:(lia) DoneBy Client Quiet Stage Apart Origin Lane DRegs Frame H1 Done)
    as (d & r & w & logged & asked & D & W & _ & Rows & Silent & (_ & Saved1) & (_ & Saved2) & Row & Req & Paid & Updated & URegs & V2 & H2 & Unlock).
  rewrite Eq in H2. set (ut := resume_regs (again_regs (done_regs lt)) sid) in *.
  destruct (deadline_mutex _ _ _ _ w stop _ _ eb eo b asked (resume_cont k x ut) true sid F
    Linked Exec Healthy ltac:(lia) DoneBy V2 I Err Private H2 Unlock)
    as (last & E & Release & Before & Leave).
  destruct (held_log_end points program call run conf tasks b sid pid first w last na nb live i lock_batch unlock_batch na nb live (i+2)
    Linked Exec Free AcquireLock Begin ltac:(lia) ltac:(lia) ltac:(intros t e R; apply Client; lia) Silent Updated Before Release)
    as (Section & Pool & Post).
  exists d,r,last. split; [lia|]. split; [lia|].
  refine (conj (conj Row (file_first _ _ _ _ _ _ _ _ 2 _ _ _ _ _ _ _ _ Free Section Pool (receipt_move _ _ _ _ _ _ Saved1 Post))) (conj (conj Req (file_row _ _ _ _ _ _ _ _ 1 2 _ _ _ _ _ _ _ _ Free Section Pool (receipt_move _ _ _ _ _ _ Saved2 Post))) (conj Release (conj Section (conj _ (conj Pool (conj Paid _))))))).
  { eapply transfer_frame with (t:=v) (u:=w); [exact Linked|exact Exec|lia|lia|exact Pre|exact Rows|exact Post]. }
  intros limit Bound Fence. destruct (Leave limit Bound Fence) as (z & Z & After & after & V3 & H3 & Returned).
  rewrite <- Eq in H3. destruct (holding_snapshot _ _ _ _ _ _ _ _ _ _ _ _ Frame V3 H3) as (Snapshot & Read).
  destruct (next_path program k x _ _ _ _ _ _ URegs) as (Out & Next).
  destruct (deadline_private_guarded_path _ _ _ _ z limit _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy ltac:(lia) Fence
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Next) Returned)
    as (next & N & Tail & Head).
  exists next. split; [lia|]. split; [exact (span_join _ _ _ _ _ After Tail)|].
  exists after,(next_regs ut). exact (conj Out (conj Snapshot (conj Read Head))).
Qed.

Theorem deadline_work_return points program call run conf records tasks b sid pid parent ep first stop k rb cfg cell actors x job :
  let a := Znth cell actors in
  execution program (linux points) call run -> ~ running_at pid (at_state run stop) -> (first < stop)%nat ->
  work_after_lock program run conf records tasks b sid pid parent ep first k rb cfg cell actors x job ->
  forall na nb live i used pending q, free_pool conf tasks (at_state run first) b sid na nb live i ->
    booked conf records i used (done job :: again job :: pending) q -> client_interval program b run (S first) stop ->
    exists d r last next after regs, (first < d < r)%nat /\ (r < last < next)%nat /\ (next < stop)%nat /\
      (consumer_row run pid b cfg cell a tasks conf d (Observation.Result job (Input.process_task job)) /\
       filing run pid b conf tasks first last d 0 2) /\
      (consumer_row run pid b cfg cell a tasks conf r Observation.RequestGet /\
       filing run pid b conf tasks first last r 1 2) /\
      batch_event run last pid sid unlock_batch Committed /\
      section run pid b sid conf tasks first last na nb live i na nb live (i+2) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+2) /\
      booked conf records (i+2) (again job :: done job :: used) pending q /\
      private_span run pid (S last) next /\ consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid next after regs.
Proof.
  intros a Exec End B Work na nb live i used pending q Free Credits Client.
  destruct (Work stop B (or_introl End) na nb live i used pending q Free Credits Client)
    as (d & r & last & D & R & Row & Req & Release & Section & Transfer & Pool & Paid & Resume).
  assert (last <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Release)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (next & N & Gap & after & regs & At).
  assert (next <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact (proj2 (proj2 (proj2 At)))).
  exists d,r,last,next,after,regs. split; [exact D|]. split; [lia|]. split; [lia|].
  exact (conj Row (conj Req (conj Release (conj Section (conj Transfer (conj Pool (conj Paid (conj Gap At)))))))).
Qed.

Theorem held_consumer_resume points program call run conf records tasks b sid pid parent ep n stop
    base k te rb cfg cell actors x P j job :
  let a := Znth cell actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n < stop)%nat -> ~ running_at pid (at_state run stop) ->
  x <> b -> task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_regs te rb cfg cell a pid ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> Mem.valid_block (m_dry base) b ->
  (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (pause_cont k x te)) (at_state run n) ->
  exists first, (n < first < stop)%nat /\ batch_event run first pid sid lock_batch Committed /\
  private_span run pid n first /\
  forall na nb live i used pending q, free_pool conf tasks (at_state run first) b sid na nb live i ->
    booked conf records i used (done job :: again job :: pending) q -> client_interval program b run (S first) stop ->
    exists d r last next after regs, (first < d < r)%nat /\ (r < last < next)%nat /\ (next < stop)%nat /\
      (consumer_row run pid b cfg cell a tasks conf d (Observation.Result job (Input.process_task job)) /\
       filing run pid b conf tasks first last d 0 2) /\
      (consumer_row run pid b cfg cell a tasks conf r Observation.RequestGet /\
       filing run pid b conf tasks first last r 1 2) /\
      batch_event run last pid sid unlock_batch Committed /\
      section run pid b sid conf tasks first last na nb live i na nb live (i+2) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+2) /\
      booked conf records (i+2) (again job :: done job :: used) pending q /\
      private_span run pid (S last) next /\ consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid next after regs.
Proof.
  intros a L E H V T End A O K R F B Own At.
  destruct (deadline_held_consumer_resume points program call run conf records tasks b sid pid parent ep n stop
    base k te rb cfg cell actors x P j job L E H V ltac:(lia) (or_introl End) A O K R F B Own At)
    as (first & Order & Begin & Wait & Work).
  assert (first <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact E|exact (proj1 Begin)]).
  exists first. split; [lia|]. split; [exact Begin|]. split; [exact Wait|].
  exact (deadline_work_return points program call run conf records tasks b sid pid parent ep first stop k rb cfg cell actors x job
    E End ltac:(lia) Work).
Qed.
