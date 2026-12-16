From SemFlow Require Import ProductionFiled.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionAllocation ProductionCast ProductionCollectHistory
  ProductionCollectLoop ProductionCollectStart ProductionCollectedWorkers ProductionConsumerHistory ProductionConsumerLoop
  ProductionConsumerRecord ProductionExecution ProductionFairCollection ProductionFairReport ProductionHeldRow
  ProductionProducerHistory ProductionProducerLoop ProductionProducerRecord ProductionResults ProductionSemop
  ProductionSleepSchedule ProductionSpawn ProductionTraceBudget ProductionWorkerExit ProductionWorkerRun ProductionWorkerCredits ProductionMutation ProductionTransferCount SysV.
From SemFlow Require ConfigActors ConfigTask Input Observation WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope nat_scope.
Local Notation key := ConfigActors.actor_key.
Local Notation stamp := Observation.stamp.

(* Each local observation has a concrete occurrence in [lo,hi). Successive
   observations are ordered by scheduler index even at equal clock values. *)
Inductive sampled run a child (R : nat -> Observation.Milestone -> Prop) : nat -> nat -> list Observation.Point -> Prop :=
| samples_nil lo hi : lo <= hi -> sampled run a child R lo hi []
| samples_cons lo hi t op rest : lo <= t -> R t op -> sampled run a child R (S t) hi rest ->
    sampled run a child R lo hi (stamp a (Z.pos child) (run_time run t) op :: rest).

Definition empty_at run pid lane start exit := exists first last sid,
  start <= first < last /\ last < exit /\ batch_event run first pid sid (begin_get_batch lane) Committed /\
  no_commit run pid (S first) last /\ batch_event run last pid sid unlock_batch Committed.

Lemma terminal_get run child sid row a req n finish h : consumer_steps run child sid row a req n finish h ->
  forall start exit, start <= req -> finish <= exit -> empty_at run child (Input.kind (key a)) start exit.
Proof.
  induction 1 as [req n begin unlock finish Time Last Ask Take Unlock Quiet|
    req n begin job read na nb release lock done again unlock next finish history Time Ask Take Work More IH];
    intros start exit Early Late.
  - exists begin, unlock, sid. split; [lia|]. split; [lia|]. exact (conj Take (conj Quiet Unlock)).
  - destruct Work as (Order & Lock & Req & _). apply IH; lia.
Qed.

Definition counted_script call run child start last h := exists forked exit,
  start <= forked < exit /\ exit < last /\
  action_at run forked = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))) /\
  action_at run exit = Some (KernelEvent (ProcessAction child (Exited Int.zero))) /\
  transfers run child exit = transfers run child (S forked) + queue_points h.

Local Lemma count_producer run pid row a n prev jobs finish h :
  producer_steps run pid row a n prev jobs finish h -> queue_points h = length jobs.
Proof.
  unfold queue_points. induction 1; cbn [filter length Observation.event Observation.stamp]; [reflexivity|now f_equal].
Qed.

Local Lemma count_report run child a exit wait h tm :
  queue_points (map (report_time tm) (h ++ producer_end run child a exit wait)) = queue_points h.
Proof.
  unfold queue_points. induction h as [|[time who pid op] h IH]; [reflexivity|].
  destruct op; cbn [map app report_time Observation.stamp Observation.event filter length]; now rewrite IH.
Qed.

Section Worker.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (c : Collector)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (conf : Input.Configuration)
  (i : Z) (child : positive) (start : nat) (records : list Input.InputRecord).
Let a := Znth i actors.
Let b := shared_addr c.
Let cfg := config_addr c.
Let root := root_pid call.
Let birth := collector_launch call run c actors tasks i child.
Let put := producer_row run child b cfg i tasks conf.
Let get := consumer_row run child b cfg i a tasks conf.

Let locate := located_row run child b conf tasks records.

Inductive occurrence : nat -> Observation.Milestone -> Prop :=
| born t : birth t -> occurrence t Observation.Spawn
| produced t op : locate start put t op -> occurrence t op
| consumed t op : locate start get t op -> occurrence t op
| published t sid job : batch_event run t child sid (publish_batch (Input.task_kind job) 1) Committed ->
    occurrence t Observation.PublishPut
| released t sid : batch_event run t child sid (finish_get_batch (Input.kind (key a))) Committed ->
    occurrence t Observation.ReleaseSlot
| exited t : successful_exit run child (Some root) (collector_errno c) t ->
    (Input.role (key a) = Input.Consumes -> empty_at run child (Input.kind (key a)) start t) ->
    occurrence t (Observation.Exit 0)
| reported t j recorded index na nb : j < t ->
    action_at run j = Some (KernelEvent (ProcessAction root (Reaped child Int.zero))) ->
    (held_slot program run t root b cfg i a tasks index recorded None (Int.repr (Z.pos child))
      (Report (key a)) Int.zero na nb /\ filed run root b conf tasks start t (Observation.Reaped 0)) -> occurrence t (Observation.Reaped 0).

Let log := sampled run (key a) child occurrence.

Lemma producer_samples forked n prev jobs finish h (EarlyFork : start <= forked) : producer_steps run child (locate forked put) a n prev jobs finish h ->
  forall lo hi exit wait report, lo <= n -> finish <= exit -> exit < report -> report < hi ->
  occurrence exit (Observation.Exit 0) -> occurrence report (Observation.Reaped 0) ->
  log lo hi (map (report_time (run_time run report)) (h ++ producer_end run child a exit wait)).
Proof.
  induction 1 as [n prev finish Time|n prev job tail finish history lock req begin write publish next sid na nb
    T1 T2 T3 Delay Lock Ask Begin Put Pub More IH]; intros lo hi exit wait report Early Late End Limit Exit Reported.
  - apply samples_cons; [lia|exact Exit|]. apply samples_cons; [lia|exact Reported|]. apply samples_nil. lia.
  - apply samples_cons; [lia|exact (produced _ _ (located_earlier _ _ _ _ _ _ _ _ _ _ _ EarlyFork Ask))|]. apply samples_cons; [lia|exact (produced _ _ (located_earlier _ _ _ _ _ _ _ _ _ _ _ EarlyFork Put))|].
    apply samples_cons; [lia|exact (published _ _ job Pub)|]. apply IH; try lia; assumption.
Qed.

Lemma consumer_samples forked sid req n finish h (EarlyFork : start <= forked) : consumer_steps run child sid (locate forked get) a req n finish h ->
  forall lo hi exit wait report, lo <= req -> finish <= exit -> exit < report -> report < hi ->
  occurrence exit (Observation.Exit 0) -> occurrence report (Observation.Reaped 0) ->
  log lo hi (map (report_time (run_time run report)) (h ++ producer_end run child a exit wait)).
Proof.
  induction 1 as [req n begin unlock finish Time Last Ask Take Unlock Quiet|
    req n begin job read na nb release lock done again unlock next finish history Time Ask Take Work More IH];
    intros lo hi exit wait report Early Late End Limit Exit Reported.
  - apply samples_cons; [lia|exact (consumed _ _ (located_earlier _ _ _ _ _ _ _ _ _ _ _ EarlyFork Ask))|]. apply samples_cons; [lia|exact Exit|].
    apply samples_cons; [lia|exact Reported|]. apply samples_nil. lia.
  - destruct Work as (Order & Lock & Result & _ & _ & Get & Release & _ & _ & Done & _).
    apply samples_cons; [lia|exact (consumed _ _ (located_earlier _ _ _ _ _ _ _ _ _ _ _ EarlyFork Ask))|]. apply samples_cons; [lia|exact (consumed _ _ (located_earlier _ _ _ _ _ _ _ _ _ _ _ EarlyFork Get))|].
    apply samples_cons; [lia|exact (released _ _ Release)|]. apply samples_cons; [lia|exact (consumed _ _ (located_earlier _ _ _ _ _ _ _ _ _ _ _ EarlyFork Done))|].
    apply IH; try lia; assumption.
Qed.

Theorem finished_samples last forked wait report :
  start <= forked -> wait < report < last -> birth forked -> occurrence report (Observation.Reaped 0) ->
  complete_child call run c actors tasks conf records i child forked wait ->
  exists h, log start last h /\ script records (key a) (Z.pos child) h /\ counted_script call run child start last h.
Proof.
  intros Early Later Launch Row Worker.
  unfold complete_child, scanned_finish, WorkerActorResources.actor_is_producer in Worker.
  fold a in Worker. destruct (Input.role (key a)) eqn:Role.
  - destruct Worker as (n & finish & exit & h & Time & Last & Count & Exit & Wait & Steps & Life).
    set (body := h ++ producer_end run child a exit wait).
    exists (map (report_time (run_time run report)) (stamp (key a) (Z.pos child) (run_time run forked) Observation.Spawn :: body)).
    split.
    + apply samples_cons; [exact Early|exact (born _ Launch)|].
      exact (producer_samples forked _ _ _ _ _ Early Steps (S forked) last exit wait report ltac:(lia) ltac:(lia) ltac:(lia)
        (proj2 Later) (exited _ Exit ltac:(intro Contra; rewrite Role in Contra; discriminate Contra)) Row).
    + split.
      * apply report_script. exists (run_time run forked), body. split; [reflexivity|]. rewrite Role. exact Life.
      * exists forked,exit. split; [lia|]. split; [lia|]. split; [exact (proj1 Launch)|]. split; [exact (proj1 Exit)|].
        change (transfers run child exit = transfers run child (S forked) + queue_points (map (report_time (run_time run report)) body)).
        unfold body. rewrite count_report. rewrite (count_producer _ _ _ _ _ _ _ _ _ Steps). exact Count.
  - destruct Worker as (sid & lock & request & unlock & n & finish & exit & h & Time & More & Bound & Last &
      Lock & Unlock & Count & Exit & Wait & Steps & Life).
    set (body := h ++ producer_end run child a exit wait).
    exists (map (report_time (run_time run report)) (stamp (key a) (Z.pos child) (run_time run forked) Observation.Spawn :: body)).
    split.
    + apply samples_cons; [exact Early|exact (born _ Launch)|].
      exact (consumer_samples forked _ _ _ _ _ Early Steps (S forked) last exit wait report ltac:(lia) ltac:(lia) ltac:(lia)
        (proj2 Later) (exited _ Exit (fun _ => terminal_get _ _ _ _ _ _ _ _ _ Steps start exit ltac:(lia) ltac:(lia))) Row).
    + split.
      * apply report_script. exists (run_time run forked), body. split; [reflexivity|]. rewrite Role. exact Life.
      * exists forked,exit. split; [lia|]. split; [lia|]. split; [exact (proj1 Launch)|]. split; [exact (proj1 Exit)|].
        change (transfers run child exit = transfers run child (S forked) + queue_points (map (report_time (run_time run report)) body)).
        unfold body. rewrite count_report. lia.
Qed.
End Worker.

Section Collection.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat).
Let actor := worker_key ids actors.
Let witness := observed_child call run ids actors (collector_launch call run c actors tasks) start finish
  (reported_chain program call run c sid conf records tasks actors) (complete_child call run c actors tasks conf records) n last.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.

Lemma assigned_actors : map actor ids = roster conf.
Proof.
  destruct Launch as [_ Prefix _ _ _ _ _ _ Size _ History _ _ _].
  rewrite !Zlength_correct in Size. unfold actor. rewrite worker_keys;
    [exact (configured_keys _ _ _ _ _ Prefix)|exact (proj1 (launch_history_index _ _ _ _ History))|lia].
Qed.

Lemma assigned_cell i child : (0 <= i < Zlength actors)%Z -> nth_error ids (Z.to_nat i) = Some child ->
  actor child = key (Znth i actors).
Proof.
  intros Range At. destruct Launch as [_ _ _ _ _ _ _ _ Size _ History _ _ _]. rewrite !Zlength_correct in Size.
  pose proof (worker_keys ids actors (proj1 (launch_history_index _ _ _ _ History)) ltac:(lia)) as Keys.
  apply (f_equal (fun xs => nth_error xs (Z.to_nat i))) in Keys. cbn beta in Keys. rewrite !nth_error_map, At in Keys.
  destruct (nth_error actors (Z.to_nat i)) as [cell|] eqn:Cell; [|discriminate Keys].
  unfold Znth. rewrite if_false by lia. erewrite List.nth_error_nth by exact Cell. injection Keys as Eq. exact Eq.
Qed.

Definition worker_log child h := exists i, (0 <= i < Zlength actors)%Z /\ nth_error ids (Z.to_nat i) = Some child /\
  sampled run (actor child) child (occurrence program call run c actors tasks conf i child start records) start last h.

Theorem observed_log child : witness child ->
  exists h, worker_log child h /\ script records (actor child) (Z.pos child) h /\ counted_script call run child start last h.
Proof.
  intros (i & forked & j & u & t & s & Range & At & Born & Created & (Wait & Step & Reap & _) & Time &
    (_ & _ & report & recorded & index & na & nb & Later & (Slot & File) & _) & Finished).
  assert (Row : occurrence program call run c actors tasks conf i child start records report (Observation.Reaped 0)).
  { eapply reported; [|exact Reap|]. 1: lia. split; [exact Slot|]. eapply filed_earlier; [|exact File].
    destruct Launch as [_ _ _ _ _ _ _ _ _ _ _ After _ _]. lia. }
  destruct (finished_samples _ _ _ _ _ _ _ _ _ start records last forked j report ltac:(lia) ltac:(lia) Created Row Finished)
    as (h & Log & Script).
  exists h. split; [exists i; split; [exact Range|split; [exact At|]]|]; rewrite (assigned_cell _ _ Range At); assumption.
Qed.
End Collection.
