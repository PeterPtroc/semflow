From SemFlow Require Import ProductionMutation ProductionTransferCount.
From SemFlow Require Import ProductionFiled.
From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionPermitInterval ProductionApply ProcessMutex ProductionBalances.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionBufferAppend ProductionControl ProductionCritical
  ProductionExecution ProductionHeldEntry ProductionHeldEvent ProductionHeldPut ProductionHeldRow ProductionIntervalPool ProductionMutexInterval
  ProductionParent ProductionPrivateSteps ProductionProducerBegin ProductionProducerBuffer ProductionProducerHistory
  ProductionProducerLoop ProductionProducerPlan ProductionProducerPublish ProductionProducerRecord ProductionProducerRequest
  ProductionProducerScan ProductionPublicImage ProductionQueueImage ProductionQueueReplay ProductionReap ProductionRoleEntry
  ProductionRound ProductionSemop ProductionSleepSchedule ProductionSpawn ProductionTaskLoads ProductionTraceCall ProductionTraceFields
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerRole SysV WorkerClight.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask ConfigTaskRefinement Input MainClight MainForkReturn
  Observation ProductionComposition ProductionDiagnostics ProductionTraceBudget ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation start := WorkerActorResources.actor_start.
Local Notation asked := ProductionTraceBudget.Asked.
Local Notation written := ProductionTraceBudget.PutRow.
Local Notation rows := ProductionTraceBudget.task_rows.

(* The outstanding plan belongs to the producer, while the rest of the
   shared budget can change between the two acquisitions. *)
Definition producer_tail conf records cell r := flat_map rows (remaining_plan conf records cell (r+1)).

Definition request_pool program run stop pid b tasks conf records cell r job n sid :=
  forall lock, (n < lock < stop)%nat -> private_span run pid n lock -> batch_event run lock pid sid lock_batch Committed ->
    exists na nb live i used pending q, free_pool conf tasks (at_state run lock) b sid na nb live i /\
      booked conf records i used (rows job ++ producer_tail conf records cell r ++ pending) q /\
      client_interval program b run (S lock) stop.

Definition append_pool program run stop pid b cfg tasks conf records cell r job n sid :=
  forall lock request last first na nb live i,
    (n < lock)%nat -> (lock < request < last)%nat -> (last < first < stop)%nat ->
    private_span run pid n lock -> batch_event run lock pid sid lock_batch Committed ->
    batch_event run last pid sid unlock_batch Committed ->
    section run pid b sid conf tasks lock last na nb live i na nb live (i+1) ->
    producer_row run pid b cfg cell tasks conf request (Observation.RequestPut job) ->
    private_span run pid (S last) first -> batch_event run first pid sid (begin_put_batch (Input.task_kind job)) Committed ->
    exists xa xb before index used pending q bytes common,
      free_pool conf tasks (at_state run first) b sid xa xb before index /\
      projected_state (public_pool program b cfg tasks) b bytes b common (at_state run first) /\
      public_interval program b cfg tasks run first stop /\ represents conf tasks before q /\
      booked conf records index used (written job :: queued_rows job ++ producer_tail conf records cell r ++ pending) q.

(* Each wait receives its own current queue and budget. This also lets a
   prefix proof stop at either wait without assuming later acquisitions. *)
Theorem deadline_producer_stages points program call run conf records tasks b sid pid parent ep n target
    base k te rb cfg cell actors r job previous :
  let a := Znth cell actors in let typ := Input.task_kind job in let side := lane_bit typ in
  let row := producer_row run pid b cfg cell tasks conf in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n <= target)%nat -> private_deadline run pid target ->
  cfg <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  assigned_index (Input.pa_count conf) job = cell -> lane a = typ ->
  scan_regs te rb cfg cell pid r previous -> PTree.get _task te = Some (task_pointer cfg r) ->
  saved_role ep b rb cfg actors tasks None sid base ->
  at_control pid parent ep b (m_dry base) (put_request k te rb cfg cell pid r) (at_state run n) ->
  exists lock, (n < lock <= target)%nat /\ private_span run pid n lock /\ batch_event run lock pid sid lock_batch Committed /\
  forall stop, (lock < stop)%nat -> private_deadline run pid stop ->
  forall aa ab init index paid rest old, free_pool conf tasks (at_state run lock) b sid aa ab init index ->
    booked conf records index paid (rows job ++ producer_tail conf records cell r ++ rest) old ->
    client_interval program b run (S lock) stop ->
  exists request last, (lock < request < last)%nat /\ (last <= stop)%nat /\
    (row request (Observation.RequestPut job) /\ filing run pid b conf tasks lock last request 0 1) /\ batch_event run last pid sid unlock_batch Committed /\
    section run pid b sid conf tasks lock last aa ab init index aa ab init (index+1) /\
    public_transfer program b cfg tasks run lock (S last) /\
  forall limit, (last < limit)%nat -> private_deadline run pid limit ->
  exists first, (last < first <= limit)%nat /\ private_span run pid (S last) first /\
    batch_event run first pid sid (begin_put_batch typ) Committed /\
  forall fence horizon, (first < fence <= horizon)%nat -> private_deadline run pid fence ->
    (running_at pid (at_state run fence) -> permit_interval run (Some pid) (S first) fence ->
      batch_event run fence pid sid (publish_batch typ 1) Committed -> (fence < horizon)%nat) ->
  forall xa xb live i used pending q, free_pool conf tasks (at_state run first) b sid xa xb live i ->
    public_at program b cfg tasks run first -> public_interval program b cfg tasks run first horizon ->
    represents conf tasks live q ->
    booked conf records i used (written job :: queued_rows job ++ producer_tail conf records cell r ++ pending) q ->
  exists event publish na nb, let out := live ++ [queued_task conf tasks r job] in
    (first < event < publish)%nat /\ (publish <= fence)%nat /\ (publish < horizon)%nat /\
    (row event (Observation.Enqueue job (Z.to_nat na) (Z.to_nat nb)) /\ filing run pid b conf tasks first publish event 0 1) /\ batch_event run publish pid sid (publish_batch typ 1) Committed /\
    section run pid b sid conf tasks first publish xa xb live i na nb out (i+1) /\
      public_at program b cfg tasks run (S publish) /\
      free_pool conf tasks (at_state run (S publish)) b sid na nb out (i+1) /\ represents conf tasks out (enqueue q job) /\
      booked conf records (i+1) (written job :: used) (producer_tail conf records cell r ++ pending) (enqueue q job) /\
      (forall past, Observation.observation_step conf past q (Observation.stamp (ConfigActors.actor_key a) (Z.pos pid)
        (run_time run event) (Observation.Enqueue job (Z.to_nat na) (Z.to_nat nb))) (enqueue q job)) /\
    after_commit run pid publish (fun t => exists regs after,
    scan_regs regs rb cfg cell pid r previous /\ saved_role ep b rb cfg actors tasks None sid after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k regs)) (at_state run t)).
Proof.
  intros a typ side row Linked Exec Healthy Valid Time Early Cfg Index Size J Tasks Match Owner Lane Regs Task Saved At.
  set (arg := Some (trace_job cfg r (Znth r tasks) typ)).
  assert (Text : public_task_id tasks arg) by (exists r; now split).
  destruct (deadline_trace_event points program call run conf records tasks b sid pid parent ep n target base (put_cont k te)
    rb cfg cell a (Int.repr (Z.pos pid)) arg (asked job) Int.zero (saved_role ep b rb cfg actors tasks None sid)
    Linked Exec Healthy Valid ltac:(lia) Early I Text I (role_mutex_resources ep b rb cfg actors tasks None sid true eq_refl)
    (producer_fields ep b rb cfg actors tasks sid cell r _ job Index Size J Tasks Match Lane) Saved At)
    as (lock & L & Before & Lock & Continue).
  exists lock. refine (conj L (conj Before (conj Lock _))).
  intros stop Later End aa ab init index paid rest old Free Credits Client.
  destruct (Continue stop Later End aa ab init index paid ((written job :: queued_rows job ++ producer_tail conf records cell r ++ rest) ++ due old)
    Free Credits Client) as (request & recorded & last & R & V & (Slot & File) & Unlock & Section & RequestMap & Released & Paid & Resume).
  exists request,last. split; [exact R|]. split; [exact V|].
  refine (conj (conj (held_producer_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ false J Match Owner Slot) File)
    (conj Unlock (conj Section (conj RequestMap _)))).
  intros limit Next Deadline. destruct (Resume limit Next Deadline) as (v & W & Tail & released & (Snap & Read) & Returned).
  destruct (deadline_producer_begin _ _ _ _ v limit pid parent ep b released k te rb cfg cell r previous actors tasks sid
    Linked Exec Healthy ltac:(lia) Deadline Cfg Index Size Regs Task Snap Read Returned)
    as (first & B & Begin & Wait & EnterPut).
  fold a in Begin. rewrite Lane in Begin. exists first. split; [lia|].
  split; [exact (span_join _ _ _ _ _ Tail Wait)|]. split; [exact Begin|].
  intros fence horizon Times Cut Strict xa xb live i used pending q New (bytes & common & State) Interval Images Budget.
  destruct (EnterPut fence (proj1 Times) Cut) as (w & T & Held & tmp & ready & Cursor & Pointer & Fresh & Sid & Begun).
  destruct (deadline_buffer_call _ _ _ _ w fence pid parent ep b ready k tmp rb cfg cell r previous actors tasks
    Linked Exec Healthy ltac:(lia) Cut Fresh Cursor Pointer Begun) as (x & out & X & Path & Keep & Ptr & Enter).
  destruct (deadline_held_append points program call run conf tasks b sid pid parent ep first x fence xa xb live i ready k out rb cfg actors
    r job bytes common q Linked Exec Healthy ltac:(lia) Cut Cfg Begin (span_join _ _ _ _ _ Held Path) Fresh J Tasks Match Enter
    New State (public_slice _ _ _ _ _ _ _ first fence Interval ltac:(lia) ltac:(lia)) Images) as (u & next & memory & updated & U & Quiet & _ & _ & Project & Stage & Queue & Observe & Return).
  destruct (deadline_held_put_publish points program call run conf records tasks b sid pid parent ep first u fence xa xb live i
    ready k out rb cfg cell actors r job previous _ _ _ used (producer_tail conf records cell r ++ pending) q
    Linked Exec Healthy Valid ltac:(lia) Cut Cfg Index Size J Tasks Match Owner Lane Begin New
    ltac:(intros l e E; apply (proj1 Interval); lia) Quiet Stage Budget Keep Ptr (conj Fresh Sid) Return)
    as (event & logged & publish & E & Limit & _ & Row & Publish & Write & Transfer & Pool & Spent & Exit).
  assert (BeforeEnd : (publish < horizon)%nat).
  { destruct (Nat.eq_dec publish fence) as [->|Ne]; [apply Strict; [eapply deadline_action_running; [exact Exec|exact (proj1 Publish)]|exact (proj1 (proj2 Write))|exact Publish]|lia]. }
  exists event,publish,(bumped xa side false),(bumped xb side true).
  split; [lia|]. split; [exact Limit|]. split; [exact BeforeEnd|].
  refine (conj Row (conj Publish (conj Write (conj _ (conj Pool (conj Queue (conj Spent (conj (fun past => Observe past _ _ _) Exit)))))))).
  apply Transfer; [eapply public_slice; [exact Interval|lia|lia]|now exists next,updated].
Qed.

Theorem held_producer_stages points program call run conf records tasks b sid pid parent ep n stop
    base k te rb cfg cell actors r job previous :
  let a := Znth cell actors in let typ := Input.task_kind job in let side := lane_bit typ in
  let row := producer_row run pid b cfg cell tasks conf in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n < stop)%nat -> ~ running_at pid (at_state run stop) ->
  cfg <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  assigned_index (Input.pa_count conf) job = cell -> lane a = typ ->
  scan_regs te rb cfg cell pid r previous -> PTree.get _task te = Some (task_pointer cfg r) ->
  saved_role ep b rb cfg actors tasks None sid base ->
  at_control pid parent ep b (m_dry base) (put_request k te rb cfg cell pid r) (at_state run n) ->
  exists lock, (n < lock < stop)%nat /\ private_span run pid n lock /\ batch_event run lock pid sid lock_batch Committed /\
  forall aa ab init index paid rest old, free_pool conf tasks (at_state run lock) b sid aa ab init index ->
    booked conf records index paid (rows job ++ producer_tail conf records cell r ++ rest) old ->
    client_interval program b run (S lock) stop ->
  exists request last first, (lock < request < last)%nat /\ (last < first < stop)%nat /\
    (row request (Observation.RequestPut job) /\ filing run pid b conf tasks lock last request 0 1) /\ batch_event run last pid sid unlock_batch Committed /\
    section run pid b sid conf tasks lock last aa ab init index aa ab init (index+1) /\
    public_transfer program b cfg tasks run lock (S last) /\ private_span run pid (S last) first /\
    batch_event run first pid sid (begin_put_batch typ) Committed /\
  forall xa xb live i used pending q, free_pool conf tasks (at_state run first) b sid xa xb live i ->
    public_at program b cfg tasks run first -> public_interval program b cfg tasks run first stop ->
    represents conf tasks live q ->
    booked conf records i used (written job :: queued_rows job ++ producer_tail conf records cell r ++ pending) q ->
  exists event publish t regs after na nb, let out := live ++ [queued_task conf tasks r job] in
    (first < event < publish)%nat /\ (publish < t < stop)%nat /\
    (row event (Observation.Enqueue job (Z.to_nat na) (Z.to_nat nb)) /\ filing run pid b conf tasks first publish event 0 1) /\ batch_event run publish pid sid (publish_batch typ 1) Committed /\
    scan_regs regs rb cfg cell pid r previous /\ saved_role ep b rb cfg actors tasks None sid after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k regs)) (at_state run t) /\
      section run pid b sid conf tasks first publish xa xb live i na nb out (i+1) /\ private_span run pid (S publish) t /\
      public_at program b cfg tasks run (S publish) /\
      free_pool conf tasks (at_state run (S publish)) b sid na nb out (i+1) /\ represents conf tasks out (enqueue q job) /\
      booked conf records (i+1) (written job :: used) (producer_tail conf records cell r ++ pending) (enqueue q job) /\
      (forall past, Observation.observation_step conf past q (Observation.stamp (ConfigActors.actor_key a) (Z.pos pid)
        (run_time run event) (Observation.Enqueue job (Z.to_nat na) (Z.to_nat nb))) (enqueue q job)).
Proof.
  intros a typ side row Linked Exec Healthy Valid Time End Cfg Index Size J Tasks Match Owner Lane Regs Task Saved At.
  destruct (deadline_producer_stages points program call run conf records tasks b sid pid parent ep n stop
    base k te rb cfg cell actors r job previous Linked Exec Healthy Valid ltac:(lia) (or_introl End) Cfg Index Size J Tasks
    Match Owner Lane Regs Task Saved At) as (lock & L & Before & Lock & Continue).
  assert (lock <> stop) by (intro Eq; subst lock; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Lock)]).
  exists lock. split; [lia|]. split; [exact Before|]. split; [exact Lock|].
  intros aa ab init index paid rest old Free Credits Client.
  destruct (Continue stop ltac:(lia) (or_introl End) aa ab init index paid rest old Free Credits Client)
    as (request & last & R & V & Req & Unlock & Section & RequestMap & Resume).
  assert (last <> stop) by (intro Eq; subst last; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Unlock)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (first & B & Span & Begin & Write).
  assert (first <> stop) by (intro Eq; subst first; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Begin)]).
  exists request,last,first. split; [exact R|]. split; [lia|].
  refine (conj Req (conj Unlock (conj Section (conj RequestMap (conj Span (conj Begin _)))))).
  intros xa xb live i used pending q New State Interval Images Budget.
  destruct (Write stop stop ltac:(lia) (or_introl End) ltac:(contradiction) xa xb live i used pending q New State Interval Images Budget)
    as (event & publish & na & nb & E & _ & Limit & Row & Publish & Put & Public & Pool & Queue & Spent & Observe & Exit).
  destruct (Exit stop Limit (or_introl End)) as (t & T & Tail & regs & after & Keep & Fresh & Ret).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact Ret).
  exists event,publish,t,regs,after,na,nb. split; [exact E|]. split; [lia|].
  exact (conj Row (conj Publish (conj Keep (conj Fresh (conj Ret (conj Put (conj Tail (conj Public
    (conj Pool (conj Queue (conj Spent Observe))))))))))).
Qed.

Theorem held_producer_round points program call run conf records tasks b sid pid parent ep n stop
    base k te rb cfg cell actors r job previous :
  let a := Znth cell actors in let typ := Input.task_kind job in let side := lane_bit typ in
  let row := producer_row run pid b cfg cell tasks conf in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n < stop)%nat -> ~ running_at pid (at_state run stop) ->
  cfg <> b -> 0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  assigned_index (Input.pa_count conf) job = cell -> lane a = typ ->
  scan_regs te rb cfg cell pid r previous -> PTree.get _task te = Some (task_pointer cfg r) ->
  saved_role ep b rb cfg actors tasks None sid base ->
  at_control pid parent ep b (m_dry base) (put_request k te rb cfg cell pid r) (at_state run n) ->
  request_pool program run stop pid b tasks conf records cell r job n sid ->
  append_pool program run stop pid b cfg tasks conf records cell r job n sid ->
  exists lock request last first event publish t regs after na nb,
    (n < lock < request)%nat /\ (request < last < first)%nat /\ (first < event < publish)%nat /\ (publish < t < stop)%nat /\
    batch_event run lock pid sid lock_batch Committed /\ (row request (Observation.RequestPut job) /\ filing run pid b conf tasks lock last request 0 1) /\
    batch_event run first pid sid (begin_put_batch typ) Committed /\
    (row event (Observation.Enqueue job (Z.to_nat na) (Z.to_nat nb)) /\ filing run pid b conf tasks first publish event 0 1) /\ batch_event run publish pid sid (publish_batch typ 1) Committed /\
    scan_regs regs rb cfg cell pid r previous /\ saved_role ep b rb cfg actors tasks None sid after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k regs)) (at_state run t) /\
    private_span run pid n lock /\ batch_event run last pid sid unlock_batch Committed /\
    exists aa ab init index xa xb live i used pending q, let out := live ++ [queued_task conf tasks r job] in
      free_pool conf tasks (at_state run first) b sid xa xb live i /\ represents conf tasks live q /\
      booked conf records i used (written job :: queued_rows job ++ producer_tail conf records cell r ++ pending) q /\
      section run pid b sid conf tasks lock last aa ab init index aa ab init (index+1) /\ private_span run pid (S last) first /\
      public_transfer program b cfg tasks run lock (S last) /\
      section run pid b sid conf tasks first publish xa xb live i na nb out (i+1) /\ private_span run pid (S publish) t /\
      public_at program b cfg tasks run (S publish) /\
      free_pool conf tasks (at_state run (S publish)) b sid na nb out (i+1) /\ represents conf tasks out (enqueue q job) /\
      booked conf records (i+1) (written job :: used) (producer_tail conf records cell r ++ pending) (enqueue q job) /\
      (forall past, Observation.observation_step conf past q (Observation.stamp (ConfigActors.actor_key a) (Z.pos pid)
        (run_time run event) (Observation.Enqueue job (Z.to_nat na) (Z.to_nat nb))) (enqueue q job)).
Proof.
  intros a typ side row Linked Exec Healthy Valid Time End Cfg Index Size J Tasks Match Owner Lane Regs Task Saved At Request Append.
  destruct (held_producer_stages points program call run conf records tasks b sid pid parent ep n stop base k te rb cfg cell
    actors r job previous Linked Exec Healthy Valid Time End Cfg Index Size J Tasks Match Owner Lane Regs Task Saved At)
    as (lock & L & Before & Lock & Continue).
  destruct (Request lock L Before Lock) as (aa & ab & init & index & paid & rest & old & Free & Credits & Client).
  destruct (Continue aa ab init index paid rest old Free Credits Client)
    as (request & last & first & R & B & Req & Unlock & Section & RequestMap & Span & Begin & Write).
  destruct (Append lock request last first aa ab init index (proj1 L) R B Before Lock Unlock Section (proj1 Req) Span Begin)
    as (xa & xb & live & i & used & pending & q & bytes & common & New & State & Interval & Images & Budget).
  destruct (Write xa xb live i used pending q New (ex_intro _ bytes (ex_intro _ common State)) Interval Images Budget)
    as (event & publish & t & regs & after & na & nb & E & T & Row & Publish & Next & Save & Back & Result).
  exists lock,request,last,first,event,publish,t,regs,after,na,nb.
  split; [lia|]. split; [lia|]. split; [exact E|]. split; [exact T|].
  refine (conj Lock (conj Req (conj Begin (conj Row (conj Publish (conj Next (conj Save (conj Back _)))))))).
  split; [exact Before|]. split; [exact Unlock|]. exists aa,ab,init,index,xa,xb,live,i,used,pending,q.
  exact (conj New (conj Images (conj Budget (conj Section (conj Span (conj RequestMap Result)))))).
Qed.

Definition producer_balance run origin plan pid t jobs :=
  balance run origin plan pid t = flat_map rows jobs.

Lemma requested_balance run start plan pid n lock last first sid job tail :
  (start <= n < lock)%nat -> (lock < last < first)%nat ->
  balance run start plan pid n = rows job ++ tail ->
  private_span run pid n lock -> batch_event run lock pid sid lock_batch Committed ->
  ProductionPermitInterval.permit_interval run (Some pid) (S lock) last ->
  batch_event run last pid sid unlock_batch Committed -> private_span run pid (S last) first ->
  balance run start plan pid first = written job :: queued_rows job ++ tail.
Proof.
  intros Times Range Before Wait Begin Held Unlock Span.
  rewrite (balance_private _ start _ _ (S last) first ltac:(lia) Span),
    (balance_commit _ start _ _ last _ _ ltac:(lia) Unlock),
    (balance_held _ start _ _ lock last _ _ ltac:(lia) AcquireLock Begin Held),
    (balance_private _ start _ _ n lock ltac:(lia) Wait), Before. reflexivity.
Qed.

Definition producer_acquisitions program run born stop pid parent ep b k rb cfg cell actors tasks conf records origin plan :=
  forall n base r job te previous sid,
    0 <= r < Zlength tasks -> job = Znth r (Input.tasks records) -> assigned_index (Input.pa_count conf) job = cell ->
    scan_regs te rb cfg cell pid r previous -> PTree.get _task te = Some (task_pointer cfg r) ->
    (born <= n < stop)%nat -> producer_balance run origin plan pid n (job :: remaining_plan conf records cell (r+1)) ->
    saved_role ep b rb cfg actors tasks None sid base ->
    at_control pid parent ep b (m_dry base) (put_request k te rb cfg cell pid r) (at_state run n) ->
    request_pool program run stop pid b tasks conf records cell r job n sid /\
    append_pool program run stop pid b cfg tasks conf records cell r job n sid.

Definition production_credit run origin plan pid born jobs t remaining :=
  producer_balance run origin plan pid t remaining /\
  (transfers run pid t + length remaining = transfers run pid (S born) + length (jobs : list Input.Task))%nat.

Theorem held_producer_dispatch points program call run born stop pid parent ep b k rb cfg cell actors tasks conf records origin plan :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> ~ running_at pid (at_state run stop) -> cfg <> b ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  (origin <= born)%nat -> producer_acquisitions program run born stop pid parent ep b k rb cfg cell actors tasks conf records origin plan ->
  put_dispatch run born stop pid parent ep b k rb cfg cell actors tasks conf records
    (located_row run pid b conf tasks records born (producer_row run pid b cfg cell tasks conf))
    (production_credit run origin plan pid born (plan_for records (Znth cell actors))).
Proof.
  intros Linked Exec Healthy Valid End Cfg Index Size Prefix Born Pool n base r job te prev J Match Job Owner Regs Task Time [Grant Count] Snap At.
  destruct (assignment_bounds _ _ _ _ _ Prefix) as (Bound & _ & Stored).
  apply (f_equal (@Zlength val)) in Stored. rewrite !Zlength_map in Stored.
  pose proof (assigned_entry_lane _ _ _ _ _ cell r job Prefix ltac:(lia) J Match Owner) as Lane.
  destruct (role_snapshot_frame _ _ _ _ _ _ _ _ true Snap eq_refl) as (sid & P & Frame & Own & _).
  pose proof (conj Snap (proj2 (proj2 Frame base Own))) as Saved.
  destruct (Pool n base r job te prev sid J Job Owner Regs Task Time Grant Saved At) as (Request & Append).
  destruct (held_producer_round points program call run conf records tasks b sid pid parent ep n stop base k te rb cfg cell
    actors r job prev Linked Exec Healthy Valid (proj2 Time) End Cfg Index Size J ltac:(lia) Match Owner Lane Regs Task Saved At Request Append)
    as (lock & request & last & first & event & publish & t & regs & after & na & nb & L & R & E & T & Lock & (Req & RequestFile) & Begin &
      (Row & PutFile) & Publish & Keep & (Next & _) & Return & Wait & Unlock & aa & ab & init & index & xa & xb & live & i &
      used & pending & q & Open & Images & Budget & Section & Span & _ & Write & Exit & _ & PoolAfter & Rep & Paid & Observe).
  exists sid,lock,request,first,event,publish,(Z.to_nat na),(Z.to_nat nb),t,regs,after.
  split; [exact L|]. split; [lia|]. split; [lia|]. split; [lia|].
  split.
  1: split.
  { pose proof (requested_balance run origin plan pid n lock last first sid job (producer_tail conf records cell r)
      ltac:(lia) ltac:(lia) Grant Wait Lock (proj1 (proj2 Section)) Unlock Span) as AtPut.
    unfold producer_balance. rewrite (balance_private _ origin _ _ (S publish) t ltac:(lia) Exit),
      (balance_commit _ origin _ _ publish _ _ ltac:(lia) Publish),
      (balance_held _ origin _ _ first publish _ _ ltac:(lia) (AcquirePut _) Begin (proj1 (proj2 Write))), AtPut.
    destruct (Input.task_kind job); reflexivity. }
  { rewrite (transfer_private _ _ (S publish) t ltac:(lia) Exit),
      (transfer_held _ _ _ _ _ _ _ (proj1 Write) (AcquirePut _) Begin (proj1 (proj2 Write)) Publish),
      (transfer_private _ _ (S last) first ltac:(lia) Span),
      (transfer_held _ _ _ _ _ _ _ (proj1 Section) AcquireLock Lock (proj1 (proj2 Section)) Unlock),
      (transfer_private _ _ n lock ltac:(lia) Wait).
    cbn [length] in Count. change (transfer_cost unlock_batch) with 0%nat.
    change (transfer_cost (publish_batch (Input.task_kind job) 1)) with 1%nat. lia. }
  refine (conj Lock (conj (conj Req (conj _ I)) (conj Begin (conj (conj Row (conj _ _)) (conj Publish (conj Keep (conj Next Return))))))).
  { eapply filed_one; [| |exact RequestFile]; lia. }
  { eapply filed_one; [| |exact PutFile]; lia. }
  exists first,publish. split; [lia|].
  exists sid, (begin_put_batch (Input.task_kind job)), (publish_batch (Input.task_kind job) 1),q,(enqueue q job).
  refine (conj E (conj (conj eq_refl eq_refl) (conj Begin (conj (proj1 (proj2 Write)) (conj Publish _))))).
  split; [do 6 eexists; exact (conj Open (conj Images Budget))|].
  split; [do 6 eexists; exact (conj PoolAfter (conj Rep Paid))|].
  do 3 eexists. exact (Observe nil).
Qed.

Theorem held_producer_run points program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records origin plan :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get MainClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> WorkerActorResources.actor_is_producer (Znth cell actors) = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks cell child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  (origin <= forked)%nat -> producer_balance run origin plan child (S forked) (plan_for records (Znth cell actors)) ->
  (plan_for records (Znth cell actors) <> [] -> forall te, spawn_registers te rb cfg reaped cell ->
    producer_acquisitions program run forked stop child (Some (root_pid call)) ep b
      (role_cont (MainForkReturn.worker_cont k ve te) rb cfg cell (start (Znth cell actors)) child true)
      rb cfg cell actors tasks conf records origin plan) ->
  producer_post (fun t => transfers run child t = (transfers run child (S forked) + length (plan_for records (Znth cell actors)))%nat)
    call run ep records (Znth cell actors) child forked stop
    (located_row run child b conf tasks records forked (producer_row run child b cfg cell tasks conf)).
Proof.
  intros Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Producer Launch Before Reap Born Initial Pool.
  assert (Post : producer_post (fun t => production_credit run origin plan child forked (plan_for records (Znth cell actors)) t [])
    call run ep records (Znth cell actors) child forked stop
    (located_row run child b conf tasks records forked (producer_row run child b cfg cell tasks conf))).
  2: { destruct Post as (n & finish & exit & h & Time & Bound & (_ & Count) & Rest).
       exists n,finish,exit,h. refine (conj Time (conj Bound (conj _ Rest))). cbn [length] in Count. lia. }
  eapply dispatched_producer_history with (invariant := production_credit run origin plan child forked (plan_for records (Znth cell actors)));
    [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|
    exact Cfg|exact Text|exact Index|exact Size|exact Producer|exact Launch|exact Before|exact Reap| |exact (conj Initial eq_refl)|].
  { intros n t jobs Bounds Quiet. unfold production_credit, producer_balance.
    now rewrite (balance_quiet _ origin _ _ n t ltac:(lia) Quiet), (transfer_quiet _ _ n t ltac:(lia) Quiet). }
  intros Nonempty te Regs. eapply held_producer_dispatch; [exact Linked|exact Exec|exact Healthy|exact Valid|
    exact (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap)|exact Cfg|exact Index|exact Size|exact Prefix|exact Born|
    exact (Pool Nonempty te Regs)].
Qed.
