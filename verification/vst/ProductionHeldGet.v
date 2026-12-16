From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From SemFlow Require Import ProductionRowReceipt ProductionFiled.
From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionApply ProductionHeldProgress.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessMutex ProductionBufferAppend ProductionBufferRemove
  ProductionConsumerBegin ProductionConsumerFrame ProductionConsumerLog ProductionConsumerLoop ProductionConsumerRecord
  ProductionConsumerRoutes ProductionConsumerTask ProductionConsumerWork ProductionControl ProductionCritical
  ProductionExecution ProductionHeldCall ProductionHeldEntry ProductionHeldMutex ProductionHeldRead ProductionHeldWork
  ProductionIntervalPool ProductionLaneBatch ProductionMutexInterval ProductionPermitInterval ProductionPublicImage
  ProductionPublicQueue ProductionQueueReplay ProductionRound ProductionSectionWrites ProductionSemop ProductionSleepSchedule
  ProductionTraceCall ProductionTraceFields ProductionWorkerBound SysV TraceRecordProof.
From SemFlow Require Buffer ConfigActors Input Observation ProductionComposition ProductionDiagnostics ProductionTraceBudget ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance Buffer.item_default.
#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation work a := (Input.work_ms (ConfigActors.actor_delay a)).
Local Notation got := ProductionTraceBudget.Got.
Local Notation done := ProductionTraceBudget.DoneRow.
Local Notation again := ProductionTraceBudget.Again.
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* The same buffer_get execution supplies the concrete index, the injected
   shared image, the FIFO witness and the task now owned by this consumer. *)
Theorem deadline_held_take points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x bytes common q used pending :
  let a := Znth cell actors in let typ := lane a in let side := lane_bit typ in
  let xa := reduced na side false in let xb := reduced nb side true in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (first < t <= stop)%nat -> private_deadline run pid stop -> pool pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> projected_state pool b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  booked conf records i used pending q -> 0 < lane_count side na nb ->
  exists u r written next after updated P job tail,
    let j := Znth r live in let out := remove_Znth r live in let rest := Observation.replace typ q tail in
    (t < u <= stop)%nat /\ permit_interval run (Some pid) (S first) u /\
    import_shared (backing b next) (m_dry written) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\
    staged run b conf tasks first u na nb live i (begin_get_batch typ) (finish_get_batch typ) xa xb out i /\
    Observation.pick typ q = job :: tail /\ typ = Input.task_kind job /\ task_origin conf tasks j job /\
    represents conf tasks out rest /\ booked conf records i used (got job :: done job :: again job :: pending) rest /\
    (forall past time actor who, Observation.observation_step conf past q (Observation.stamp actor who time
      (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb))) rest) /\
    x <> b /\ consumer_regs te rb cfg cell a pid /\ consumer_frame ep b rb cfg cell actors tasks x sid P /\
    (holding x j P * TT)%logic (m_phi written) /\
    at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u).
Proof.
  intros a typ side xa xb pool Linked Exec Healthy Time End Hidden Index Size Begin Span (Regs & Snap & Load & At)
    Free State Interval Images Credits Pos.
  destruct (held_buffer_entry points program call run conf tasks b cfg sid pid first t na nb live i _ bytes common
    Linked Exec Free (AcquireGet typ) Begin (proj1 Time) Span State
    (public_slice _ _ _ _ _ _ _ first t Interval ltac:(lia) ltac:(lia))) as (Before & Quiet & Held & Len & Queue).
  destruct (split_consumer_frame _ _ _ _ _ _ _ _ _ _ Snap Load Index Size) as (P & Frame & Own).
  destruct (deadline_public_get_return points program call run t stop pid parent ep b cfg tasks base k x te a bytes common sid
    conf (Input.capacity conf) na nb live P Linked Exec Healthy (proj2 Time) End Hidden (proj1 (proj1 Frame)) Own At Before
    (public_slice _ _ _ _ _ _ _ t stop Interval ltac:(lia) ltac:(lia)) Held ltac:(lia) Queue Pos)
    as (u & r & written & next & after & updated & U & Local & _ & Return & Direct & Inject & Project & _ & Kept & _ & Edit & _).
  pose proof (staged_get run b conf tasks first u na nb live i _ _ _ _ typ r bytes _ next _ after
    (proj1 (proj2 State)) (proj1 (proj2 Project)) Edit Direct) as Stage.
  destruct Edit as (synced & Import & Apart & Effect).
  destruct (represented_get conf tasks live q _ _ _ _ _ _ _ _ na nb typ r Images Effect)
    as (job & tail & Head & Kind & Origin & New & Observe).
  exists u,r,written,next,after,updated,P,job,tail.
  split; [exact U|]. split; [exact (extend_permits _ _ _ _ _ Quiet Local)|].
  split; [exact Direct|]. split; [exact Inject|]. split; [exact Project|]. split; [exact Stage|].
  split; [exact Head|]. split; [exact (eq_sym Kind)|]. split; [exact Origin|]. split; [exact New|].
  split; [exact (reserve_get _ _ _ _ _ _ _ _ _ Credits Head)|].
  exact (conj Observe (conj Apart (conj Regs (conj Frame (conj Kept Return))))).
Qed.

Theorem held_take points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x bytes common q used pending :
  let a := Znth cell actors in let typ := lane a in let side := lane_bit typ in
  let xa := reduced na side false in let xb := reduced nb side true in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (first < t < stop)%nat -> ~ running_at pid (at_state run stop) -> pool pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> projected_state pool b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  booked conf records i used pending q -> 0 < lane_count side na nb ->
  exists u r written next after updated P job tail,
    let j := Znth r live in let out := remove_Znth r live in let rest := Observation.replace typ q tail in
    (t < u < stop)%nat /\ permit_interval run (Some pid) (S first) u /\
    import_shared (backing b next) (m_dry written) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\
    staged run b conf tasks first u na nb live i (begin_get_batch typ) (finish_get_batch typ) xa xb out i /\
    Observation.pick typ q = job :: tail /\ typ = Input.task_kind job /\ task_origin conf tasks j job /\
    represents conf tasks out rest /\ booked conf records i used (got job :: done job :: again job :: pending) rest /\
    (forall past time actor who, Observation.observation_step conf past q (Observation.stamp actor who time
      (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb))) rest) /\
    x <> b /\ consumer_regs te rb cfg cell a pid /\ consumer_frame ep b rb cfg cell actors tasks x sid P /\
    (holding x j P * TT)%logic (m_phi written) /\
    at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u).
Proof.
  intros a typ side xa xb pool Linked Exec Healthy Time End Hidden Index Size Begin Span Reserved
    Free State Interval Images Credits Pos.
  destruct (deadline_held_take points program call run conf records tasks b sid pid parent ep first t stop na nb live i base k te rb cfg cell actors x bytes common q used pending
    Linked Exec Healthy ltac:(lia) (or_introl End) Hidden Index Size Begin Span Reserved Free State Interval Images Credits Pos)
    as (u & r & written & next & after & updated & P & job & tail & Bounds & Post).
  pose proof Post as Parts. destruct Parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Returned).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact Returned).
  exists u,r,written,next,after,updated,P,job,tail. split; [lia|exact Post].
Qed.

Theorem deadline_held_get_publish points program call run conf records tasks b sid pid parent ep first u stop na nb live i
    written k te rb cfg cell actors x P j job xa xb out used pending rest :
  let a := Znth cell actors in let typ := lane a in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < u <= stop)%nat -> private_deadline run pid stop ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) u ->
  staged run b conf tasks first u na nb live i (begin_get_batch typ) (finish_get_batch typ) xa xb out i ->
  booked conf records i used (got job :: done job :: again job :: pending) rest -> typ = Input.task_kind job ->
  task_origin conf tasks j job -> x <> b -> consumer_regs te rb cfg cell a pid ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> (holding x j P * TT)%logic (m_phi written) ->
  at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u) ->
  exists get logged last, (u < get < last)%nat /\ (last <= stop)%nat /\
    consumer_slot run pid b cfg cell a get i logged (work_task Taken x j) 3 Int.zero xa xb /\
    (consumer_row run pid b cfg cell a tasks conf get (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb)) /\
       filing run pid b conf tasks first last get 0 1) /\
    batch_event run last pid sid (finish_get_batch typ) Committed /\
    section run pid b sid conf tasks first last na nb live i xa xb out (i+1) /\
    public_transfer program b cfg tasks run u (S last) /\
    free_pool conf tasks (at_state run (S last)) b sid xa xb out (i+1) /\
    booked conf records (i+1) (got job :: used) (done job :: again job :: pending) rest /\
    (forall limit, (last < limit)%nat -> private_deadline run pid limit -> exists t after regs,
    (last < t <= limit)%nat /\ no_commit run pid (S last) t /\ run_time run last + Observation.nanos (work a) <= run_time run t /\
    consumer_regs regs rb cfg cell a pid /\ Mem.valid_block (m_dry after) b /\ (holding x j P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (pause_cont k x regs)) (at_state run t)).
Proof.
  intros a typ Linked Exec Healthy Valid Time End Index Size Range Begin Free Client Quiet Stage Credits Lane Origin
    Apart Regs Frame Own At.
  destruct (taken_path _ k x _ _ _ _ _ _ Linked Regs) as (TakenRegs & Route).
  destruct (progress_held_path points program call run conf tasks b sid pid parent ep first u (fun t => (t <= stop)%nat) na nb live i
    (begin_get_batch typ) (finish_get_batch typ) xa xb out i (m_dry written) _ _ (fun _ => True)
    Linked Exec Healthy Free (AcquireGet typ) Begin ltac:(lia) (proj2 Time)
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage (fun _ _ _ => I)
    (control_path_guard _ _ _ _ Route) ltac:(intro; now split) ltac:(intros m m' E; discriminate E) At)
    as (v & V & CutV & _ & Q1 & S1 & Pre & Call).
  destruct (deadline_held_work_log points program call run conf records tasks b sid pid parent ep first v stop na nb live i
    (begin_get_batch typ) (finish_get_batch typ) xa xb out i written (taken_cont k x (taken_regs te)) rb cfg cell actors x P j
    job Taken used (done job :: again job :: pending ++ due rest) Linked Exec Healthy Valid Credits Free (AcquireGet typ)
    Begin ltac:(lia) End Client Q1 S1 I Apart Origin Lane Frame Own Call)
    as (read & get & z & logged & G & Z & _ & _ & Transfer & Q2 & (Slot & Flow) & Row & Paid & S2 & Live & Kept & Return).
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & Loads).
  destruct (finish_path _ k x _ _ _ _ _ _ sid Linked TakenRegs) as (FinishRegs & Finish).
  destruct (progress_held_path points program call run conf tasks b sid pid parent ep first z (fun t => (t <= stop)%nat) na nb live i
    (begin_get_batch typ) (finish_get_batch typ) xa xb out (i+1) (m_dry logged) _ _ _
    Linked Exec Healthy Free (AcquireGet typ) Begin ltac:(lia) (proj2 Z)
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_held_clients _ _ _ _ _ _ _ Client) Q2 S2
    (private_frame_guard _ _ _ _ Private Kept (fun m H => proj2 (Loads m H))) Finish
    ltac:(intro; now split) ltac:(intros m m' E; discriminate E) Return) as (s & SBound & CutS & _ & Q3 & S3 & FinishMap & Batch).
  destruct (holding_errno _ _ _ _ _ _ _ _ _ _ j Frame) as (eb & eo & F & -> & Err & Eq).
  rewrite Eq in Private, Kept.
  destruct (deadline_lane_batch _ _ _ _ s stop _ _ eb eo b logged FinishGet (finish_cont k x (finish_regs (taken_regs te) sid))
    sid typ F Linked Exec Healthy ltac:(lia) End Live I Err Private Kept Batch)
    as (last & Release & Event & Before & Resume).
  destruct (held_log_end points program call run conf tasks b sid pid first s last na nb live i (begin_get_batch typ)
    (finish_get_batch typ) xa xb out (i+1) Linked Exec Free (AcquireGet typ) Begin ltac:(lia) ltac:(lia)
    ltac:(intros l e R; apply Client; lia) Q3 S3 Before Event) as (Section & Pool & Post).
  exists get,logged,last. split; [lia|]. split; [lia|].
  refine (conj Slot (conj (conj Row (file_first _ _ _ _ _ _ _ _ 1 _ _ _ _ _ _ _ _ Free Section Pool (receipt_move _ _ _ _ _ _ (proj1 Flow) (eq_trans Post FinishMap)))) (conj Event (conj Section (conj _ (conj Pool (conj Paid _))))))).
  { eapply transfer_frame with (t:=v) (u:=z); [exact Linked|exact Exec|lia|lia|exact Pre|exact Transfer|exact (eq_trans Post FinishMap)]. }
  intros limit B Done. destruct (Resume limit B Done) as (w & W & After & freed & Fresh & Preserved & Back).
  rewrite <- Eq in Preserved.
  destruct (deadline_consumer_pause _ _ _ _ last w limit _ _ _ _ freed k _ _ _ _ _ _ _ _ _ _
    Linked Exec Healthy ltac:(lia) Done Apart Index Size Range Frame FinishRegs Fresh Preserved Back)
    as (t & after & regs & T & Waiting & Pause).
  pose proof (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ After) Waiting) as NoCommit.
  exists t,after,regs. exact (conj T (conj NoCommit Pause)).
Qed.

Theorem held_get_publish points program call run conf records tasks b sid pid parent ep first u stop na nb live i
    written k te rb cfg cell actors x P j job xa xb out used pending rest :
  let a := Znth cell actors in let typ := lane a in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < u < stop)%nat -> ~ running_at pid (at_state run stop) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) u ->
  staged run b conf tasks first u na nb live i (begin_get_batch typ) (finish_get_batch typ) xa xb out i ->
  booked conf records i used (got job :: done job :: again job :: pending) rest -> typ = Input.task_kind job ->
  task_origin conf tasks j job -> x <> b -> consumer_regs te rb cfg cell a pid ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> (holding x j P * TT)%logic (m_phi written) ->
  at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u) ->
  exists get logged last t after regs, (u < get < last)%nat /\ (last < t < stop)%nat /\
    consumer_slot run pid b cfg cell a get i logged (work_task Taken x j) 3 Int.zero xa xb /\
    (consumer_row run pid b cfg cell a tasks conf get (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb)) /\
       filing run pid b conf tasks first last get 0 1) /\
    batch_event run last pid sid (finish_get_batch typ) Committed /\
    section run pid b sid conf tasks first last na nb live i xa xb out (i+1) /\
    public_transfer program b cfg tasks run u (S last) /\
    free_pool conf tasks (at_state run (S last)) b sid xa xb out (i+1) /\
    booked conf records (i+1) (got job :: used) (done job :: again job :: pending) rest /\
    no_commit run pid (S last) t /\ run_time run last + Observation.nanos (work a) <= run_time run t /\
    consumer_regs regs rb cfg cell a pid /\ Mem.valid_block (m_dry after) b /\ (holding x j P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (pause_cont k x regs)) (at_state run t).
Proof.
  intros a typ L E H V T End Index Size Range Begin Free Client Quiet Stage Credits Lane Origin Apart Regs Frame Own At.
  destruct (deadline_held_get_publish points program call run conf records tasks b sid pid parent ep first u stop na nb live i
    written k te rb cfg cell actors x P j job xa xb out used pending rest L E H V ltac:(lia) (or_introl End) Index Size Range
    Begin Free Client Quiet Stage Credits Lane Origin Apart Regs Frame Own At)
    as (get & logged & last & G & B & Slot & Row & Event & Section & Transfer & Pool & Paid & Resume).
  assert (last <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact E|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (t & after & regs & U & NoCommit & Delay & Keep & Live & Kept & Back).
  assert (t <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Back).
  exists get,logged,last,t,after,regs. split; [exact G|]. split; [lia|].
  exact (conj Slot (conj Row (conj Event (conj Section (conj Transfer (conj Pool (conj Paid (conj NoCommit
    (conj Delay (conj Keep (conj Live (conj Kept Back)))))))))))).
Qed.
