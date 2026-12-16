From SemFlow Require Import ProcessMutex ProductionTransferCount.
From SemFlow Require Import ProductionCommitSpan.
From SemFlow Require Import ProductionMutation.
From SemFlow Require Import ProductionFiled.
From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionApply.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Values.
From SemFlow Require Import ProcessCore ProductionBufferAppend ProductionBufferRemove ProductionConsumerBegin
  ProductionConsumerFrame ProductionConsumerLog ProductionConsumerLoop ProductionConsumerRecord ProductionConsumerRoutes
  ProductionConsumerTask ProductionControl ProductionCritical ProductionExecution ProductionHeldClose ProductionHeldGet
  ProductionHeldEntry ProductionHeldResume ProductionIntervalPool ProductionMutexInterval ProductionPrivateSteps ProductionPublicImage
  ProductionPermitInterval ProductionQueueReplay ProductionRound ProductionSemop ProductionSleepSchedule ProductionTraceFields ProductionWorkerBound SysV.
From SemFlow Require Buffer ConfigActors Input Observation ProductionComposition ProductionDiagnostics ProductionProgress
  ProductionTraceBudget ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation work a := (Input.work_ms (ConfigActors.actor_delay a)).
Local Notation got := ProductionTraceBudget.Got.
Local Notation done := ProductionTraceBudget.DoneRow.
Local Notation again := ProductionTraceBudget.Again.

(* Tie the handoff to the same queue witness used by held_take. *)
Definition get_handoff run first stop pid sid typ q (R : nat -> Input.Task -> Prop) :=
  forall last job tail, (first < last < stop)%nat -> Observation.pick typ q = job :: tail ->
    permit_interval run (Some pid) (S first) last -> batch_event run last pid sid (finish_get_batch typ) Committed ->
    R last job.

Definition work_entry run born stop pid b tasks sid conf records (R : nat -> Input.Task -> Prop) :=
  forall last job lock, (born < last < lock)%nat -> (lock < stop)%nat -> R last job ->
    no_commit run pid (S last) lock -> batch_event run lock pid sid lock_batch Committed ->
    exists na nb live i used pending q, free_pool conf tasks (at_state run lock) b sid na nb live i /\
      booked conf records i used (done job :: again job :: pending) q.

Theorem deadline_held_consumer_handoff points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x bytes common q used pending :
  let a := Znth cell actors in let typ := lane a in let side := lane_bit typ in
  let xa := reduced na side false in let xb := reduced nb side true in
  let row := consumer_row run pid b cfg cell a tasks conf in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < t <= stop)%nat -> private_deadline run pid stop ->
  public_pool program b cfg tasks pid x = None -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  projected_state (public_pool program b cfg tasks) b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  booked conf records i used pending q -> 0 < lane_count side na nb ->
  exists job tail out get release,
    let rest := Observation.replace typ q tail in
    (first < get < release)%nat /\ (release <= stop)%nat /\
    lane a = Input.task_kind job /\ (row get (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb)) /\ filing run pid b conf tasks first release get 0 1) /\
    batch_event run release pid sid (finish_get_batch typ) Committed /\
    Observation.pick typ q = job :: tail /\ represents conf tasks out rest /\
    (forall past time actor who, Observation.observation_step conf past q (Observation.stamp actor who time
      (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb))) rest) /\
    section run pid b sid conf tasks first release na nb live i xa xb out (i+1) /\
    (public_interval program b cfg tasks run first (S release) -> public_at program b cfg tasks run (S release)) /\
    free_pool conf tasks (at_state run (S release)) b sid xa xb out (i+1) /\
    booked conf records (i+1) (got job :: used) (done job :: again job :: pending) rest /\
    forall limit, (release < limit)%nat -> private_deadline run pid limit -> exists lock,
      (release < lock <= limit)%nat /\ run_time run release + Observation.nanos (work a) <= run_time run lock /\
      batch_event run lock pid sid lock_batch Committed /\ no_commit run pid (S release) lock /\
      work_after_lock program run conf records tasks b sid pid parent ep lock k rb cfg cell actors x job.
Proof.
  intros a typ side xa xb row Linked Exec Healthy Valid Time End Private Index Size Range Begin Span Reserved Free
    State Interval Image Account Positive.
  destruct (deadline_held_take points program call run conf records tasks b sid pid parent ep first t stop na nb live i base k te
    rb cfg cell actors x bytes common q used pending Linked Exec Healthy Time End Private Index Size Begin Span Reserved
    Free State Interval Image Account Positive)
    as (u & r & written & view & synced & target & P & job & tail & U & Quiet & _ & _ & Project & Stage & Head & Lane &
      Origin & New & Credits & Observe & Apart & Regs & Frame & Own & Return).
  set (j := Znth r live). set (out := remove_Znth r live). set (rest := Observation.replace typ q tail).
  assert (Client : client_interval program b run (S first) stop) by (intros z e B; apply (proj1 Interval); lia).
  destruct (deadline_held_get_publish points program call run conf records tasks b sid pid parent ep first u stop na nb live i
    written k te rb cfg cell actors x P j job xa xb out used pending rest Linked Exec Healthy Valid ltac:(lia) End
    Index Size Range Begin Free Client Quiet Stage Credits Lane Origin Apart Regs Frame Own Return)
    as (get & logged & release & G & B & _ & Get & Release & Take & Transfer & Pool & Paid & Resume).
  exists job,tail,out,get,release. split; [lia|]. split; [exact B|].
  refine (conj Lane (conj Get (conj Release (conj Head (conj New (conj Observe (conj Take (conj _ (conj Pool (conj Paid _)))))))))).
  { intro Through. apply Transfer; [eapply public_slice; [exact Through|lia|lia]|now exists view,target]. }
  intros limit Bound Done. destruct (Resume limit Bound Done)
    as (v & mid & saved & T & Pause & Elapsed & Saved & Live & Kept & Back).
  destruct (deadline_held_consumer_resume points program call run conf records tasks b sid pid parent ep v limit mid k saved rb cfg
    cell actors x P j job Linked Exec Healthy Valid (proj2 T) Done Apart Origin Lane Saved Frame Live Kept Back)
    as (lock & L & Lock & Wait & Continue).
  exists lock. split; [lia|]. split.
  - exact (Z.le_trans _ _ _ Elapsed (ProductionProgress.execution_clock_monotone _ _ _ _ v lock Exec ltac:(lia))).
  - exact (conj Lock (conj (quiet_join _ _ _ _ _ Pause (quiet_private _ _ _ _ Wait)) Continue)).
Qed.

Theorem held_consumer_handoff points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x bytes common q used pending :
  let a := Znth cell actors in let typ := lane a in let side := lane_bit typ in
  let xa := reduced na side false in let xb := reduced nb side true in
  let row := consumer_row run pid b cfg cell a tasks conf in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < t < stop)%nat -> ~ running_at pid (at_state run stop) ->
  public_pool program b cfg tasks pid x = None -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  projected_state (public_pool program b cfg tasks) b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  booked conf records i used pending q -> 0 < lane_count side na nb ->
  exists job tail out get release lock,
    let rest := Observation.replace typ q tail in
    (first < get < release)%nat /\ (release < lock < stop)%nat /\
    lane a = Input.task_kind job /\ (row get (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb)) /\ filing run pid b conf tasks first release get 0 1) /\
    batch_event run release pid sid (finish_get_batch typ) Committed /\
    run_time run release + Observation.nanos (work a) <= run_time run lock /\
    batch_event run lock pid sid lock_batch Committed /\ no_commit run pid (S release) lock /\
    Observation.pick typ q = job :: tail /\ represents conf tasks out rest /\
    (forall past time actor who, Observation.observation_step conf past q (Observation.stamp actor who time
      (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb))) rest) /\
    section run pid b sid conf tasks first release na nb live i xa xb out (i+1) /\
    public_at program b cfg tasks run (S release) /\
    free_pool conf tasks (at_state run (S release)) b sid xa xb out (i+1) /\
    booked conf records (i+1) (got job :: used) (done job :: again job :: pending) rest /\
  forall na nb live i used pending q, free_pool conf tasks (at_state run lock) b sid na nb live i ->
    booked conf records i used (done job :: again job :: pending) q -> client_interval program b run (S lock) stop ->
    exists d r last next after regs, (lock < d < r)%nat /\ (r < last < next)%nat /\ (next < stop)%nat /\
      (consumer_row run pid b cfg cell a tasks conf d (Observation.Result job (Input.process_task job)) /\ filing run pid b conf tasks lock last d 0 2) /\
      (consumer_row run pid b cfg cell a tasks conf r Observation.RequestGet /\ filing run pid b conf tasks lock last r 1 2) /\
      batch_event run last pid sid unlock_batch Committed /\
      section run pid b sid conf tasks lock last na nb live i na nb live (i+2) /\
      public_transfer program b cfg tasks run lock (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+2) /\
      booked conf records (i+2) (again job :: done job :: used) pending q /\
      private_span run pid (S last) next /\ consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid next after regs.
Proof.
  intros a typ side xa xb row Linked Exec Healthy Valid Time End Private Index Size Range Begin Span Reserved Free
    State Interval Image Account Positive.
  destruct (deadline_held_consumer_handoff points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x bytes common q used pending Linked Exec Healthy Valid ltac:(lia) (or_introl End) Private
    Index Size Range Begin Span Reserved Free State Interval Image Account Positive)
    as (job & tail & out & get & release & G & B & Lane & Get & Release & Head & New & Observe & Take & Project & Pool & Paid & Resume).
  assert (release <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Release)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (lock & L & Elapsed & Lock & Wait & Work).
  assert (lock <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Lock)]).
  exists job,tail,out,get,release,lock. split; [exact G|]. split; [lia|].
  refine (conj Lane (conj Get (conj Release (conj Elapsed (conj Lock (conj Wait (conj Head (conj New
    (conj Observe (conj Take (conj (Project _) (conj Pool (conj Paid _))))))))))))).
  - eapply public_slice; [exact Interval|lia|lia].
  - exact (deadline_work_return points program call run conf records tasks b sid pid parent ep lock stop k rb cfg cell actors x job
      Exec End ltac:(lia) Work).
Qed.

Theorem held_consumer_round points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x bytes common q used pending R :
  let a := Znth cell actors in let typ := lane a in let side := lane_bit typ in
  let xa := reduced na side false in let xb := reduced nb side true in
  let row := consumer_row run pid b cfg cell a tasks conf in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (first < t < stop)%nat -> ~ running_at pid (at_state run stop) ->
  public_pool program b cfg tasks pid x = None -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> private_span run pid (S first) t ->
  get_reserved run pid parent ep b k rb cfg cell a x actors tasks sid t base te ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  projected_state (public_pool program b cfg tasks) b bytes b common (at_state run first) ->
  public_interval program b cfg tasks run first stop -> represents conf tasks live q ->
  booked conf records i used pending q -> 0 < lane_count side na nb ->
  get_handoff run first stop pid sid typ q R ->
  work_entry run first stop pid b tasks sid conf records R ->
  exists job tail out get release lock d request unlock next after regs,
    let rest := Observation.replace typ q tail in
    processed run pid sid (fun t op => row t op /\ filed run pid b conf tasks first t op) a first job get (Z.to_nat xa) (Z.to_nat xb) release lock d request unlock next /\
    (next < stop)%nat /\ transfers run pid next = (transfers run pid first + 1)%nat /\ consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid next after regs /\
    Observation.pick typ q = job :: tail /\ represents conf tasks out rest /\
    (forall past time actor who, Observation.observation_step conf past q (Observation.stamp actor who time
      (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb))) rest) /\
    section run pid b sid conf tasks first release na nb live i xa xb out (i+1) /\
    public_at program b cfg tasks run (S release) /\
    free_pool conf tasks (at_state run (S release)) b sid xa xb out (i+1) /\
    booked conf records (i+1) (got job :: used) (done job :: again job :: pending) rest /\
    exists ca cb current index paid remaining queues,
      free_pool conf tasks (at_state run lock) b sid ca cb current index /\
      booked conf records index paid (done job :: again job :: remaining) queues /\
      section run pid b sid conf tasks lock unlock ca cb current index ca cb current (index+2) /\
      public_transfer program b cfg tasks run lock (S unlock) /\
      free_pool conf tasks (at_state run (S unlock)) b sid ca cb current (index+2) /\
      booked conf records (index+2) (again job :: done job :: paid) remaining queues.
Proof.
  intros a typ side xa xb row Linked Exec Healthy Valid Time End Private Index Size Range Begin Span Reserved Free
    State Interval Image Account Positive Pass Resume.
  destruct (held_consumer_handoff points program call run conf records tasks b sid pid parent ep first t stop na nb live i
    base k te rb cfg cell actors x bytes common q used pending Linked Exec Healthy Valid Time End Private Index Size Range
    Begin Span Reserved Free State Interval Image Account Positive)
    as (job & tail & out & get & release & lock & G & L & Lane & Get & Release & Elapsed & Lock & Pause & Head &
        New & Observe & Take & Public & Pool & Paid & Continue).
  assert (Client : client_interval program b run (S first) stop) by (intros z e B; apply (proj1 Interval); lia).
  pose proof (Pass release job tail ltac:(lia) Head (proj1 (proj2 Take)) Release) as PaidJob.
  destruct (Resume release job lock ltac:(lia) (proj2 L) PaidJob
    Pause Lock)
    as (ca & cb & current & index & paid & remaining & queues & Ready & Due).
  destruct (Continue ca cb current index paid remaining queues Ready Due ltac:(intros z e B; apply Client; lia))
    as (d & request & unlock & next & after & regs & D & ReqTime & N & Done & Req & Unlock & Work & WorkMap & Released & Spent & ResumeSpan & Next).
  destruct Get as (Get & GetFile). destruct Done as (Done & DoneFile). destruct Req as (Req & ReqFile).
  exists job,tail,out,get,release,lock,d,request,unlock,next,after,regs. split.
  - refine (conj _ (conj _ (conj _ (conj _ (conj Lane (conj (conj Get _) (conj Release (conj _
      (conj Lock (conj (conj Done _) (conj (conj Req _) Unlock))))))))))); try lia.
    { eapply filed_one; [| |exact GetFile]; lia. }
    exact (Z.le_trans _ _ _ Elapsed (ProductionProgress.execution_clock_monotone _ _ _ _ lock d Exec ltac:(lia))).
    { exists lock,unlock,0,2. split; [lia|]. split; [exact DoneFile|right; split; reflexivity]. }
    { exists lock,unlock,1,2. split; [lia|]. split; [exact ReqFile|right; split; reflexivity]. }
  - split; [exact N|]. split.
    { rewrite (transfer_private _ _ (S unlock) next ltac:(lia) ResumeSpan),
        (transfer_held _ _ _ _ _ _ _ (proj1 Work) AcquireLock Lock (proj1 (proj2 Work)) Unlock),
        (transfer_quiet _ _ (S release) lock ltac:(lia) Pause),
        (transfer_held _ _ _ _ _ _ _ (proj1 Take) (AcquireGet _) Begin (proj1 (proj2 Take)) Release).
      rewrite Nat.add_0_r. reflexivity. }
    refine (conj Next (conj Head (conj New (conj Observe (conj Take (conj _ (conj Pool (conj Paid _)))))))).
    + exact Public.
    + exists ca,cb,current,index,paid,remaining,queues. exact (conj Ready (conj Due (conj Work (conj WorkMap (conj Released Spent))))).
Qed.

Definition get_entry_pool program run born stop pid b cfg tasks sid conf records typ R :=
  forall first, (born < first < stop)%nat -> batch_event run first pid sid (begin_get_batch typ) Committed ->
    exists na nb live i bytes common q used pending,
      free_pool conf tasks (at_state run first) b sid na nb live i /\
      projected_state (public_pool program b cfg tasks) b bytes b common (at_state run first) /\
      public_interval program b cfg tasks run first stop /\ represents conf tasks live q /\
      booked conf records i used pending q /\ get_handoff run first stop pid sid typ q R.

Theorem held_consumer_segment points program call run born stop pid parent ep b k rb cfg cell actors tasks x sid conf records R :
  let a := Znth cell actors in let typ := lane a in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> ~ running_at pid (at_state run stop) -> is_call_cont k ->
  x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  get_entry_pool program run born stop pid b cfg tasks sid conf records typ R ->
  work_entry run born stop pid b tasks sid conf records R ->
  get_segment_from (transfers run pid) 1%nat run born stop pid parent ep b k rb cfg cell a x actors tasks sid
    (located_row run pid b conf tasks records born (consumer_row run pid b cfg cell a tasks conf)).
Proof.
  intros a typ Linked Exec Healthy Valid End Caller Apart Private Index Size Range Start Resume n jm regs Time Head.
  destruct (bounded_consumer_begin _ _ _ _ n stop _ _ _ _ jm k regs _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Apart Head)
    as (first & t & base & te & Order & T & Event & Before & Span & Reserved).
  exists first. split; [lia|]. split; [exact Event|].
  destruct (Start first ltac:(lia) Event) as (na & nb & live & i & bytes & common & q & used & pending & Free &
    State & Interval & Image & Account & Pass).
  destruct (Z.eq_dec (lane_count (lane_bit typ) na nb) 0) as [Empty|Nonempty].
  - left. destruct (held_empty_get points program call run conf tasks b sid pid parent ep first t stop na nb live i
      base k te rb cfg cell a actors x bytes common Linked Exec Healthy ltac:(lia) End Caller Apart Event Span Reserved
      Free State Interval Empty) as (last & finish & dry & Later & Limit & Unlock & Closed & _ & _ & Tail & Return).
    exists last,finish,dry. split; [lia|]. refine (conj Limit (conj Unlock (conj _ (conj _ Return)))).
    2: { rewrite (transfer_quiet _ _ (S last) finish ltac:(lia) Tail),
        (transfer_held _ _ _ _ _ _ _ (proj1 Closed) (AcquireGet _) Event (proj1 (proj2 Closed)) Unlock),
        (transfer_private _ _ n first ltac:(lia) Before). apply Nat.add_0_r. }
    intros j batch RangeJ Act. destruct (proj1 (proj2 Closed) j pid _ RangeJ Act) as (p & Eq & Other). congruence.
  - right. assert (Positive : 0 < lane_count (lane_bit typ) na nb).
    { destruct (proj2 (proj2 Free)) as (raw & old & m & v & Map & Import & _).
      destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as ((((( _ & A & B & _) & _) & _) & _) & _).
      unfold lane_count in *. destruct (lane_bit typ); lia. }
    destruct (held_consumer_round points program call run conf records tasks b sid pid parent ep first t stop na nb live i
      base k te rb cfg cell actors x bytes common q used pending R Linked Exec Healthy Valid ltac:(lia) End Private
      Index Size Range Event Span Reserved Free State Interval Image Account Positive Pass
      ltac:(intros last job lock B; exact (Resume last job lock ltac:(lia))))
      as (job & tail & out & get & release & lock & d & request & unlock & next & after & saved & Process & Limit & Count & Next & HeadJob & Rep & Observe & Take & _ & Pool & Paid & _).
    exists job,get,(Z.to_nat (reduced na (lane_bit typ) false)),(Z.to_nat (reduced nb (lane_bit typ) true)),
      release,lock,d,request,unlock,next,after,saved. split; [|split; [exact Limit|split; [|exact Next]]].
    2: { rewrite Count, (transfer_private _ _ n first ltac:(lia) Before). reflexivity. }
    destruct Process as (G & L & D & N & Lane & (Get & GetFile) & Release & Delay & Lock & (Done & DoneFile) & (Req & ReqFile) & Unlock).
    refine (conj G (conj L (conj D (conj N (conj Lane (conj (conj Get (conj _ _)) (conj Release (conj Delay
      (conj Lock (conj (conj Done (conj _ I)) (conj (conj Req (conj _ I)) Unlock))))))))))).
    1: eapply filed_earlier; [|exact GetFile]; lia.
    2: eapply filed_earlier; [|exact DoneFile]; lia.
    2: eapply filed_earlier; [|exact ReqFile]; lia.
    exists first,release. split; [lia|]. exists sid,(begin_get_batch typ),(finish_get_batch typ),q,(Observation.replace typ q tail).
    refine (conj G (conj _ (conj Event (conj (proj1 (proj2 Take)) (conj Release _))))).
    + change (typ = Input.task_kind job) in Lane. cbn [change_batches]. rewrite <- Lane. split; reflexivity.
    + split; [do 6 eexists; exact (conj Free (conj Image Account))|].
      split; [do 6 eexists; exact (conj Pool (conj Rep Paid))|].
      exists (ConfigActors.actor_key a),(Z.pos pid),(run_time run get). apply Observe.
Qed.
