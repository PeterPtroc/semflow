From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionControl ProductionExecution ProductionProducerLoop
  ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSleepSchedule ProductionWorkerDispatch SysV WorkerClight.
From SemFlow Require ConfigActors Input Observation ProductionProgress TraceCall WorkerGet.

Local Open Scope Z_scope.
Local Notation stamp := Observation.stamp.
Local Notation key := ConfigActors.actor_key.
Local Notation "'lane' a" := (Input.kind (key a)) (at level 10).

Definition consumer_regs te rb cfg i a pid :=
  PTree.get _run te = Some (Vptr rb Ptrofs.zero) /\ PTree.get _actor te = Some (actor_at cfg i) /\
  PTree.get _pid te = Some (pid_result pid) /\ PTree.get _type te = Some (lane_word a).
Definition loop_head k x te := State WorkerGet.consume_code consumer_loop k (consumer_env x) te.
Definition consumer_at run pid parent ep b k rb cfg i a x actors tasks sid n base te :=
  consumer_regs te rb cfg i a pid /\ role_snapshot ep b rb cfg actors tasks (Some x) base /\
  TraceCall.semid_load rb sid (m_dry base) /\
  at_control pid parent ep b (m_dry base) (loop_head k x te) (at_state run n).

(* The next request is emitted while holding the DONE lock. It belongs to the
   next iteration, including the final iteration which consumes a close token. *)
Definition processed run pid sid (row : nat -> Observation.Milestone -> Prop) a
    begin job get na nb release lock done request unlock next :=
  (begin < get < release)%nat /\ (release < lock < done)%nat /\
  (done < request < unlock)%nat /\ (unlock < next)%nat /\ lane a = Input.task_kind job /\
  row get (Observation.Dequeue job na nb) /\
  batch_event run release pid sid (finish_get_batch (lane a)) Committed /\
  run_time run release + Observation.nanos (Input.work_ms (ConfigActors.actor_delay a)) <= run_time run done /\
  batch_event run lock pid sid lock_batch Committed /\ row done (Observation.Result job (Input.process_task job)) /\
  row request Observation.RequestGet /\ batch_event run unlock pid sid unlock_batch Committed.

Definition metered_round (meter : nat -> nat) (fee : nat) run stop pid parent ep b k rb cfg i a x actors tasks sid row n :=
  exists begin, (n <= begin < stop)%nat /\ batch_event run begin pid sid (begin_get_batch (lane a)) Committed /\
    ((exists unlock finish dry, (begin < unlock < finish)%nat /\ (finish < stop)%nat /\
      batch_event run unlock pid sid unlock_batch Committed /\ no_commit run pid (S begin) unlock /\
      meter finish = meter n /\ at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish)) \/
     (exists job get na nb release lock done request unlock next after te',
      processed run pid sid row a begin job get na nb release lock done request unlock next /\ (next < stop)%nat /\
      meter next = (meter n + fee)%nat /\ consumer_at run pid parent ep b k rb cfg i a x actors tasks sid next after te')).

Definition get_segment run stop pid parent ep b k rb cfg i a x actors tasks sid row :=
  forall n base te, (n < stop)%nat -> consumer_at run pid parent ep b k rb cfg i a x actors tasks sid n base te ->
    metered_round (fun _ => 0%nat) 0%nat run stop pid parent ep b k rb cfg i a x actors tasks sid row n.

Definition get_segment_from meter fee run born stop pid parent ep b k rb cfg i a x actors tasks sid row :=
  forall n base te, (born < n < stop)%nat -> consumer_at run pid parent ep b k rb cfg i a x actors tasks sid n base te ->
    metered_round meter fee run stop pid parent ep b k rb cfg i a x actors tasks sid row n.

Inductive consumer_steps run pid sid (row : nat -> Observation.Milestone -> Prop) a :
    nat -> nat -> nat -> list Observation.Point -> Prop :=
| ConsumerClosed request n begin unlock finish :
    (request < n <= begin)%nat -> (begin < unlock < finish)%nat -> row request Observation.RequestGet ->
    batch_event run begin pid sid (begin_get_batch (lane a)) Committed ->
    batch_event run unlock pid sid unlock_batch Committed -> no_commit run pid (S begin) unlock ->
    consumer_steps run pid sid row a request n finish [stamp (key a) (Z.pos pid) (run_time run request) Observation.RequestGet]
| ConsumerNext request n begin job get na nb release lock done request' unlock next finish history :
    (request < n <= begin)%nat -> row request Observation.RequestGet ->
    batch_event run begin pid sid (begin_get_batch (lane a)) Committed ->
    processed run pid sid row a begin job get na nb release lock done request' unlock next ->
    consumer_steps run pid sid row a request' next finish history ->
    consumer_steps run pid sid row a request n finish
      (stamp (key a) (Z.pos pid) (run_time run request) Observation.RequestGet ::
       stamp (key a) (Z.pos pid) (run_time run get) (Observation.Dequeue job na nb) ::
       stamp (key a) (Z.pos pid) (run_time run release) Observation.ReleaseSlot ::
       stamp (key a) (Z.pos pid) (run_time run done) (Observation.Result job (Input.process_task job)) :: history).

Definition queue_points h := length (filter (fun e => match Observation.event e with
  | Observation.Enqueue _ _ _ | Observation.Dequeue _ _ _ => true | _ => false end) h).

Theorem consumer_loop_from meter fee run born stop pid parent ep b k rb cfg i a x actors tasks sid row :
  get_segment_from meter fee run born stop pid parent ep b k rb cfg i a x actors tasks sid row ->
  forall request n base te, (born < n)%nat -> (request < n < stop)%nat -> row request Observation.RequestGet ->
  consumer_at run pid parent ep b k rb cfg i a x actors tasks sid n base te ->
  exists finish dry history, (n <= finish < stop)%nat /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish) /\
    consumer_steps run pid sid row a request n finish history /\
    meter finish = (meter n + fee * queue_points history)%nat.
Proof.
  intros Segment request n base te. remember (stop - n)%nat as fuel eqn:Fuel. revert request n base te Fuel.
  induction fuel as [fuel IH] using lt_wf_ind. intros request n base te Fuel Born Time Row Head.
  destruct (Segment n base te ltac:(lia) Head) as (begin & Bound & Begin & [Closed|More]).
  - destruct Closed as (unlock & finish & dry & Order & Limit & Event & Quiet & Count & Returned).
    eexists finish, dry, _. split; [lia|]. split; [exact Returned|].
    split; [eapply ConsumerClosed with (begin:=begin); [lia|exact Order|exact Row|exact Begin|exact Event|exact Quiet]|].
    unfold queue_points. cbn. lia.
  - destruct More as (job & get & na & nb & release & lock & done & request' & unlock & next & after & te' & Round & Limit & Count & Head').
    pose proof Round as (Get & Lock & Req & Unlock & _ & _ & _ & _ & _ & _ & Row' & _).
    destruct (IH (stop-next)%nat ltac:(lia) request' next after te' eq_refl ltac:(lia) ltac:(lia) Row' Head')
      as (finish & dry & history & Order & Returned & Tail & Total).
    eexists finish, dry, _. split; [lia|]. split; [exact Returned|].
    split; [eapply ConsumerNext with (begin:=begin); [lia|exact Row|exact Begin|exact Round|exact Tail]|].
    unfold queue_points in *. cbn [filter length Observation.event Observation.stamp]. lia.
Qed.

Theorem bounded_consumer_loop run stop pid parent ep b k rb cfg i a x actors tasks sid row :
  get_segment run stop pid parent ep b k rb cfg i a x actors tasks sid row ->
  forall request n base te, (request < n < stop)%nat -> row request Observation.RequestGet ->
  consumer_at run pid parent ep b k rb cfg i a x actors tasks sid n base te ->
  exists finish dry history, (n <= finish < stop)%nat /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish) /\
    consumer_steps run pid sid row a request n finish history.
Proof.
  intros Segment request n base te Time Row Head.
  destruct (consumer_loop_from (fun _ => 0%nat) 0%nat run 0%nat stop pid parent ep b k rb cfg i a x actors tasks sid row
    ltac:(intros j m regs Bound; apply Segment; lia) request n base te ltac:(lia) Time Row Head)
    as (finish & dry & h & Bound & Returned & Steps & _). exists finish,dry,h. exact (conj Bound (conj Returned Steps)).
Qed.

Theorem consumer_steps_history program ext call run pid sid row a request n finish history exit reap :
  execution program ext call run -> consumer_steps run pid sid row a request n finish history ->
  forall earliest, earliest <= run_time run request ->
  Observation.consumer_history (key a) (Z.pos pid) (ConfigActors.actor_delay a) earliest
    (history ++ producer_end run pid a exit reap).
Proof.
  intros Exec Steps. induction Steps as [|request n begin job get na nb release lock done request' unlock next finish history
    Order Req Begin Round Tail IH]; intros earliest Due.
  - now apply Observation.ConsumerFinishes.
  - destruct Round as (_ & _ & Times & _ & Kind & _ & _ & Delay & _).
    cbn [app]. apply Observation.ConsumerProcesses; [exact Kind|exact Due|exact Delay|].
    apply IH. exact (ProductionProgress.execution_clock_monotone _ _ _ _ done request' Exec ltac:(lia)).
Qed.
