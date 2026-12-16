From SemFlow Require Import ProductionRowReceipt ProductionFiled.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProductionApply ProductionHeldProgress ClightControl ProductionConsumerRecord ProductionHeldCall ProductionHeldEvent ProductionHeldMutex
  ProductionHeldRow ProductionProducerLoop ProductionProducerPublish ProductionProducerRecord ProductionProducerRequest
  ProductionProducerScan ProductionTaskLoads ProductionTraceCall ProductionTraceReserve ProductionWorkerDispatch WorkerClight.
From SemFlow Require ConfigActors ProductionTraceBudget TraceCall TraceLockedEntry.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionBufferAppend ProductionControl
  ProductionCritical ProductionExecution ProductionHeldEntry ProductionHeldRead ProductionIntervalPool ProductionLockedPool
  ProductionMutexInterval ProductionPermitInterval ProductionPrivateSteps ProductionProducerBuffer ProductionPublicImage
  ProductionPublicQueue ProductionQueueImage ProductionQueueReplay ProductionRoleEntry ProductionRound ProductionSectionWrites
  ProductionSemop ProductionTraceFields ProductionWorkerBound SysV.
From SemFlow Require Buffer ConfigTask ConfigTaskRefinement Input Observation ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation log_task cfg r tasks job := (Some (trace_job cfg r (Znth r tasks) (Input.task_kind job))).
Local Notation asked := ProductionTraceBudget.Asked.
Local Notation put := ProductionTraceBudget.PutRow.

(* Both capacity tests follow from the same atomic semaphore transaction
   that grants the mutex. No earlier request snapshot is used here. *)
Theorem deadline_held_append points program call run conf tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg actors r job bytes common q :
  let typ := Input.task_kind job in let side := lane_bit typ in let pool := public_pool program b cfg tasks in
  let xa := bumped na side false in let xb := bumped nb side true in let out := live ++ [queued_task conf tasks r job] in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (first < t <= stop)%nat -> private_deadline run pid stop -> cfg <> b ->
  batch_event run first pid sid (begin_put_batch typ) Committed -> private_span run pid (S first) t ->
  role_snapshot ep b rb cfg actors tasks None base -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg r) (at_state run t) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> projected_state pool b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  exists u next after updated, (t < u <= stop)%nat /\ permit_interval run (Some pid) (S first) u /\
    import_shared (backing b next) (m_dry base) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\
    staged run b conf tasks first u na nb live i (begin_put_batch typ) (publish_batch typ 1) xa xb out i /\
    represents conf tasks out (enqueue q job) /\
    (forall past time actor who, Observation.observation_step conf past q (Observation.stamp actor who time
      (Observation.Enqueue job (Z.to_nat xa) (Z.to_nat xb))) (enqueue q job)) /\
    at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u).
Proof.
  intros typ side pool xa xb out Linked Exec Healthy Time End Cfg Begin Span Snapshot J Size Match At Free State Interval Images.
  destruct (held_buffer_entry points program call run conf tasks b cfg sid pid first t na nb live i _ bytes common
    Linked Exec Free (AcquirePut typ) Begin (proj1 Time) Span State
    (public_slice _ _ _ _ _ _ _ first t Interval ltac:(lia) ltac:(lia))) as (Before & Quiet & Held & Len & Queue).
  destruct (proj2 (proj2 Free)) as (raw & old & m & v & Map & Import & _).
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as (((Ok & _) & _) & _ & w & Values & Range & Balance).
  pose proof (proj2 (committed_values _ _ _ _ _ _ Values Begin)) as Checked.
  assert (Batch : begin_put_batch typ = admission_batch (PutOn side)) by (unfold side; destruct typ; reflexivity).
  rewrite Batch in Checked.
  destruct (committed_admission (PutOn side) _ _ _ _ _ _ Balance Range Checked ltac:(intros z Eq; discriminate Eq))
    as (Space & Quota).
  destruct (deadline_public_put_return points program call run t stop pid parent ep b rb cfg actors tasks base r conf job
    k te bytes common sid (Input.capacity conf) na nb live Linked Exec Healthy (proj2 Time) End Cfg Snapshot J Size Match At
    Before (public_slice _ _ _ _ _ _ _ t stop Interval ltac:(lia) ltac:(lia)) Held ltac:(lia) Queue Space Quota)
    as (u & next & after & updated & U & Local & _ & Return & Direct & Inject & Project & _ & Copy & _).
  pose proof (staged_put run b conf tasks first u na nb live i r job bytes _ next _ after J Match
    (proj1 (proj2 State)) (proj1 (proj2 Project)) Copy Direct) as Stage.
  destruct (represented_put conf tasks live q r job na nb Images Ok J Match Space Quota) as (New & Observe).
  exists u,next,after,updated. split; [exact U|]. split; [exact (extend_permits _ _ _ _ _ Quiet Local)|].
  exact (conj Direct (conj Inject (conj Project (conj Stage (conj New (conj Observe Return)))))).
Qed.

Theorem held_append points program call run conf tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg actors r job bytes common q :
  let typ := Input.task_kind job in let side := lane_bit typ in let pool := public_pool program b cfg tasks in
  let xa := bumped na side false in let xb := bumped nb side true in let out := live ++ [queued_task conf tasks r job] in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (first < t < stop)%nat -> ~ running_at pid (at_state run stop) -> cfg <> b ->
  batch_event run first pid sid (begin_put_batch typ) Committed -> private_span run pid (S first) t ->
  role_snapshot ep b rb cfg actors tasks None base -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg r) (at_state run t) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> projected_state pool b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  exists u next after updated, (t < u < stop)%nat /\ permit_interval run (Some pid) (S first) u /\
    import_shared (backing b next) (m_dry base) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\
    staged run b conf tasks first u na nb live i (begin_put_batch typ) (publish_batch typ 1) xa xb out i /\
    represents conf tasks out (enqueue q job) /\
    (forall past time actor who, Observation.observation_step conf past q (Observation.stamp actor who time
      (Observation.Enqueue job (Z.to_nat xa) (Z.to_nat xb))) (enqueue q job)) /\
    at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u).
Proof.
  intros typ side pool xa xb out Linked Exec Healthy Time End Cfg Begin Span Snapshot J Size Match At Free State Interval Images.
  destruct (deadline_held_append points program call run conf tasks b sid pid parent ep first t stop na nb live i base k te rb cfg actors r job bytes common q
    Linked Exec Healthy ltac:(lia) (or_introl End) Cfg Begin Span Snapshot J Size Match At Free State Interval Images)
    as (u & next & after & updated & Bounds & Post).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Post)))))))).
  exists u,next,after,updated. split; [lia|exact Post].
Qed.

Lemma producer_fields ep b rb cfg actors tasks sid cell r pa job :
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches pa (Znth r tasks) job -> lane (Znth cell actors) = Input.task_kind job ->
  event_fields b cfg cell (Znth cell actors) (log_task cfg r tasks job) (saved_role ep b rb cfg actors tasks None sid).
Proof.
  intros Index Size J Tasks Match Lane jm (Snap & Read).
  unfold consumer_fields. rewrite Lane.
  exact (role_trace_frame _ _ _ _ _ _ _ _ _ true _ _ _ _ Snap eq_refl Read Index Size J Tasks Match Lane).
Qed.

Lemma held_producer_row program run event pid b cfg cell a tasks i final conf r job na nb (written : bool) :
  0 <= r < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  assigned_index (Input.pa_count conf) job = cell ->
  held_slot program run event pid b cfg cell a tasks i final (log_task cfg r tasks job) (Int.repr (Z.pos pid))
    (if written then put job else asked job) Int.zero na nb ->
  producer_row run pid b cfg cell tasks conf event (put_milestone written job na nb).
Proof.
  intros J Match Owner (dash & Symbol & Na & Nb & (Space & Publish & Write & _) & Row).
  exists r,job,written,i,final,na,nb. refine (conj J (conj Match (conj Owner (conj eq_refl
    (conj Space (conj Na (conj Nb (conj Publish (conj Write _))))))))). destruct written; exact Row.
Qed.

Theorem deadline_held_put_publish points program call run conf records tasks b sid pid parent ep first u stop na nb live i
    base k te rb cfg cell actors r job previous xa xb out used pending q :
  let a := Znth cell actors in let typ := Input.task_kind job in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < u <= stop)%nat -> private_deadline run pid stop ->
  cfg <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  assigned_index (Input.pa_count conf) job = cell -> lane a = typ ->
  batch_event run first pid sid (begin_put_batch typ) Committed -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) u ->
  staged run b conf tasks first u na nb live i (begin_put_batch typ) (publish_batch typ 1) xa xb out i ->
  booked conf records i used (put job :: queued_rows job ++ pending) q ->
  scan_regs te rb cfg cell pid r previous -> PTree.get _task te = Some (task_pointer cfg r) ->
  saved_role ep b rb cfg actors tasks None sid base ->
  at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u) ->
  exists event recorded last, (u < event < last)%nat /\ (last <= stop)%nat /\
    held_slot program run event pid b cfg cell a tasks i recorded (log_task cfg r tasks job) (Int.repr (Z.pos pid))
      (put job) Int.zero xa xb /\
    (producer_row run pid b cfg cell tasks conf event (Observation.Enqueue job (Z.to_nat xa) (Z.to_nat xb)) /\
       filing run pid b conf tasks first last event 0 1) /\
    batch_event run last pid sid (publish_batch typ 1) Committed /\
    section run pid b sid conf tasks first last na nb live i xa xb out (i+1) /\
    public_transfer program b cfg tasks run u (S last) /\
    free_pool conf tasks (at_state run (S last)) b sid xa xb out (i+1) /\
    booked conf records (i+1) (put job :: used) pending (enqueue q job) /\
    after_commit run pid last (fun t => exists regs after,
    scan_regs regs rb cfg cell pid r previous /\ saved_role ep b rb cfg actors tasks None sid after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k regs)) (at_state run t)).
Proof.
  intros a typ Linked Exec Healthy Valid Time End Cfg Index Size J Tasks Match Owner Lane Begin Free Client Quiet Stage
    Credits Regs Task Saved At.
  pose proof (producer_locked_path _ k _ _ _ _ _ _ _ Linked Regs Task) as Route.
  destruct (progress_held_path points program call run conf tasks b sid pid parent ep first u (fun t => (t <= stop)%nat) na nb live i
    (begin_put_batch typ) (publish_batch typ 1) xa xb out i (m_dry base) _ _ (fun _ => True)
    Linked Exec Healthy Free (AcquirePut typ) Begin ltac:(lia) (proj2 Time)
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage (fun _ _ _ => I)
    (control_path_guard _ _ _ _ Route) ltac:(intro; now split) ltac:(intros m m' E; discriminate E) At)
    as (v & V & CutV & _ & Q1 & S1 & Pre & Call).
  destruct (producer_fields ep b rb cfg actors tasks sid cell r _ job Index Size J Tasks Match Lane base Saved)
    as (F & Private & Own & Back).
  assert (Readable : refresh_guard b (m_dry base) (TraceLockedEntry.shared_load rb b)).
  { destruct (role_snapshot_frame _ _ _ _ _ _ _ _ true (proj1 Saved) eq_refl) as (id & P & (Priv & Read) & Frame & _).
    eapply private_frame_guard; [exact Priv|exact Frame|]. intros jm H. exact (proj1 (Read jm H)). }
  assert (Text : public_task_id tasks (log_task cfg r tasks job)) by (exists r; now split).
  destruct (progress_held_trace_locked points program call run conf records tasks b sid pid parent ep first v (fun t => (t <= stop)%nat) na nb live i
    (begin_put_batch typ) (publish_batch typ 1) xa xb out i base (put_logged_cont k te) rb cfg cell a (Int.repr (Z.pos pid))
    (log_task cfg r tasks job) (put job) Int.zero F used ((queued_rows job ++ pending) ++ due q)
    Linked Exec Healthy Valid Credits Text Free (AcquirePut typ) Begin ltac:(lia) CutV
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_held_clients _ _ _ _ _ _ _ Client) Q1 S1 Private Own Readable I Call)
    as (read & event & z & logged & G & Z & CutZ & _ & _ & Transfer & Q2 & (Slot & Flow) & _ & S2 & Live & Kept & Return).
  destruct (Back logged Live Kept) as (Frame & Load).
  destruct (deadline_producer_publish _ _ _ _ z stop _ _ _ _ _ k te _ _ _ _ _ _ _ sid Linked Exec Healthy ltac:(lia)
    End Cfg Index Size Regs Frame Load Return) as (last & L & Publish & Before & Resume).
  fold a in Publish. rewrite Lane in Publish.
  destruct (held_log_end points program call run conf tasks b sid pid first z last na nb live i (begin_put_batch typ)
    (publish_batch typ 1) xa xb out (i+1) Linked Exec Free (AcquirePut typ) Begin ltac:(lia) ltac:(lia)
    ltac:(intros l e R; apply Client; lia) Q2 S2 Before Publish) as (Section & Pool & Post).
  exists event,logged,last. split; [lia|]. split; [lia|]. split; [exact Slot|].
  split; [split; [exact (held_producer_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true J Match Owner Slot)|exact (file_first _ _ _ _ _ _ _ _ 1 _ _ _ _ _ _ _ _ Free Section Pool (receipt_move _ _ _ _ _ _ (proj1 Flow) Post))]|].
  split; [exact Publish|]. split; [exact Section|]. split.
  { eapply transfer_frame with (t:=v) (u:=z); [exact Linked|exact Exec|lia|lia|exact Pre|exact Transfer|exact Post]. }
  split; [exact Pool|].
  split; [exact (proj2 (book_put _ _ _ _ _ _ _ _ Valid Credits))|].
  intros limit Later Done. destruct (Resume limit Later Done) as (t & T & Tail & regs & after & Keep & Fresh & Sid & Ret).
  exists t. split; [exact T|]. split; [exact Tail|]. exists regs,after. exact (conj Keep (conj (conj Fresh Sid) Ret)).
Qed.

Theorem held_put_publish points program call run conf records tasks b sid pid parent ep first u stop na nb live i
    base k te rb cfg cell actors r job previous xa xb out used pending q :
  let a := Znth cell actors in let typ := Input.task_kind job in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < u < stop)%nat -> ~ running_at pid (at_state run stop) ->
  cfg <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  assigned_index (Input.pa_count conf) job = cell -> lane a = typ ->
  batch_event run first pid sid (begin_put_batch typ) Committed -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) u ->
  staged run b conf tasks first u na nb live i (begin_put_batch typ) (publish_batch typ 1) xa xb out i ->
  booked conf records i used (put job :: queued_rows job ++ pending) q ->
  scan_regs te rb cfg cell pid r previous -> PTree.get _task te = Some (task_pointer cfg r) ->
  saved_role ep b rb cfg actors tasks None sid base ->
  at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u) ->
  exists event recorded last t regs after, (u < event < last)%nat /\ (last < t < stop)%nat /\
    held_slot program run event pid b cfg cell a tasks i recorded (log_task cfg r tasks job) (Int.repr (Z.pos pid))
      (put job) Int.zero xa xb /\
    (producer_row run pid b cfg cell tasks conf event (Observation.Enqueue job (Z.to_nat xa) (Z.to_nat xb)) /\
       filing run pid b conf tasks first last event 0 1) /\
    batch_event run last pid sid (publish_batch typ 1) Committed /\
    section run pid b sid conf tasks first last na nb live i xa xb out (i+1) /\
    public_transfer program b cfg tasks run u (S last) /\
    free_pool conf tasks (at_state run (S last)) b sid xa xb out (i+1) /\
    booked conf records (i+1) (put job :: used) pending (enqueue q job) /\ private_span run pid (S last) t /\
    scan_regs regs rb cfg cell pid r previous /\ saved_role ep b rb cfg actors tasks None sid after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k regs)) (at_state run t).
Proof.
  intros a typ Linked Exec Healthy Valid Time End Cfg Index Size J Tasks Match Owner Lane Begin Free Client Quiet Stage
    Credits Regs Task Saved At.
  destruct (deadline_held_put_publish points program call run conf records tasks b sid pid parent ep first u stop na nb live i
    base k te rb cfg cell actors r job previous xa xb out used pending q Linked Exec Healthy Valid ltac:(lia) (or_introl End)
    Cfg Index Size J Tasks Match Owner Lane Begin Free Client Quiet Stage Credits Regs Task Saved At)
    as (event & recorded & last & E & L & Slot & Row & Publish & Section & Transfer & Pool & Paid & Resume).
  assert (last <> stop) by (intro Eq; subst last; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Publish)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (t & T & Tail & regs & after & Keep & Fresh & Ret).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact Ret).
  exists event,recorded,last,t,regs,after. split; [exact E|]. split; [lia|].
  exact (conj Slot (conj Row (conj Publish (conj Section (conj Transfer (conj Pool (conj Paid
    (conj Tail (conj Keep (conj Fresh Ret)))))))))).
Qed.
