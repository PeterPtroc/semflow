From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps.
From SemFlow Require Import MainReapTable ProcessCore ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionClientCommit ProductionClientInduction ProductionClientPrefix ProductionCollectLoop ProductionCollectStart ProductionCommitSpan ProductionExecution
  ProductionFairClose ProductionFairCollection ProductionFairEvent ProductionGetLabels ProductionLifetime
  ProductionMutexSchedule ProductionPrivateSchedule ProductionMutexInterval ProductionOwnerInduction ProductionParentAdmission ProductionParentFrame ProductionParentHistory
  ProductionParentOwners ProductionParentPrefix ProductionPermitInterval ProductionPrivateSteps ProductionPublicImage ProductionPublicScan
  ProductionReapSlots ProductionRootKernel ProductionSemop ProductionSpawn ProductionWorkerBase SysV.
From SemFlow Require ConfigActors ConfigTask Input ProcessWritev ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Only the current owner may write the backing. Input text and the
   parsed configuration are protected even in a critical section. *)
Definition step_frame program b cfg tasks run j who op :=
  (~ holds (host_of (at_state run j)) who -> private_timer program b (runtime (at_state run j)) op) /\
  forall a, In a (public_reads program cfg tasks) -> a <> b -> private_timer program a (runtime (at_state run j)) op.

Lemma public_one program b cfg tasks run j who op :
  action_at run j = Some (KernelEvent op) -> timed_actor op = Some who ->
  (timer_client (host_of (at_state run j)) op /\ replay_op (at_state run j) op) -> step_frame program b cfg tasks run j who op ->
  public_interval program b cfg tasks run j (S j).
Proof.
  intros Act Actor Client [Private Read]. split; intros t e Range At; replace t with j in At |- * by lia.
  - exists op. split; [congruence|]. split; [exact Client|]. intros other Eq.
    replace other with who by congruence. exact Private.
  - replace e with op by congruence. exact Read.
Qed.

Definition steady_ipc op := match op with
  | ProcessAction _ (SemaphoreCreated _ | SemaphoreConfigured _ | SemaphoreRemoved) => False
  | _ => True end.

Section Frames.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let cut := cut_state program call run conf records c start sid actors tasks ids.
Let frame := step_frame program b cfg tasks run.
Let window := root_window program call run conf records c start finish n sid actors tasks ids.

Definition worker_frame := forall j op who cell birth done rest picked,
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  action_at run j = Some (KernelEvent op) -> timed_actor op = Some who -> nth_error ids cell = Some who ->
  (start <= birth < finish)%nat -> (birth < j)%nat -> 0 <= Z.of_nat cell < Zlength actors ->
  collector_launch call run c actors tasks (Z.of_nat cell) who birth -> live_through run who (S birth) j ->
  balance run start plan who (S birth) = worker_grant records (ConfigActors.actor_key (Znth (Z.of_nat cell) actors)) ->
  cut j done rest picked -> timer_client (host_of (at_state run j)) op -> frame j who op.

Definition root_control := forall stop j event done rest picked, window stop -> (n <= j < stop)%nat ->
  action_at run j = Some event -> event_process event = Some pid -> live_through run pid start j ->
  cut j done rest picked -> exists op, event = KernelEvent op /\ steady_ipc op /\ replay_op (at_state run j) op.

Definition root_frame := root_control /\ forall stop j op done rest picked, window stop -> (start <= j < stop)%nat ->
  action_at run j = Some (KernelEvent op) -> timed_actor op = Some pid -> live_through run pid start j ->
  cut j done rest picked -> timer_client (host_of (at_state run j)) op -> frame j pid op.

Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point)
  (Linked : ProgramLink.linked = Some program) (Exec : execution program (linux points) call run)
  (Healthy : ProductionComposition.fault_free run) (Valid : Input.valid_input (input_image call) conf records)
  (Launch : launched program call run conf records c start finish n sid actors tasks ids).

Theorem worker_frame_step : worker_frame -> worker_step program call run conf records c start finish sid actors tasks ids.
Proof.
  intros Frame j event who cell birth done rest picked plan Act Actor At Time Early Index Child Alive Grant Cut.
  destruct (worker_event_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch
    _ _ _ _ _ _ _ _ Act Actor At Time Early Index Child Alive Grant Cut) as (op & -> & Client).
  exact (public_one _ _ _ _ _ _ _ _ Act Actor Client
    (Frame j op who cell birth done rest picked Act Actor At Time Early Index Child Alive Grant Cut (proj1 Client))).
Qed.

Lemma root_event_client stop j event done rest picked : root_control -> window stop -> (start <= j < stop)%nat ->
  action_at run j = Some event -> event_process event = Some pid -> live_through run pid start j ->
  cut j done rest picked -> exists op, event = KernelEvent op /\ timer_client (host_of (at_state run j)) op /\ replay_op (at_state run j) op.
Proof.
  intros Control Window Range Act Actor Live Cut. destruct (Nat.lt_ge_cases j n) as [Early|Late].
  { destruct (root_launch _ _ _ _ _ _ _ _ _ _ _ _ _ Launch j event ltac:(lia) Act Actor)
      as [[-> Replay]|(child & _ & _ & -> & Replay)]; eexists; exact (conj eq_refl (conj I Replay)). }
  destruct (Control stop j event done rest picked Window ltac:(lia) Act Actor Live Cut) as (op & -> & Safe & Replay).
  exists op. split; [reflexivity|]. split; [|exact Replay]. destruct op as [|p action| |]; try exact I.
  change (Some p = Some pid) in Actor. injection Actor as ->. destruct action; try contradiction; try exact I.
  destruct ret; try exact I. exact (root_commit_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Launch
    stop j _ done rest picked Window Range Act Cut).
Qed.

Theorem root_frame_step : root_frame -> root_step program call run conf records c start finish n sid actors tasks ids.
Proof.
  intros [Control Frame] stop j event done rest picked Window Range Act Actor Live Cut.
  destruct (root_event_client _ _ _ _ _ _ Control Window Range Act Actor Live Cut) as (op & -> & Client).
  exact (public_one _ _ _ _ _ _ _ _ Act Actor Client
    (Frame stop j op done rest picked Window Range Act Actor Live Cut (proj1 Client))).
Qed.
End Frames.

Theorem framed_collection points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids,
    let interval := public_interval program (shared_addr c) (config_addr c) tasks run start in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) (shared_addr c) sid (config_addr c) tasks /\
    (root_frame program call run conf records c start finish n sid actors tasks ids ->
     worker_frame program call run conf records c start finish sid actors tasks ids ->
     exists order final last mark release,
       collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
       (interval last /\ replayed program call run conf records c start finish n sid actors tasks ids order last /\
         exists st, root_alone call (collector_errno c) st (host_of (at_state run last)))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (client_collection _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & Launch & Origin & Loop).
  exists c,start,finish,n,sid,actors,tasks,ids. split; [exact Launch|]. split; [exact Origin|]. intros Root Worker.
  apply Loop.
  - exact (root_frame_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Launch Root).
  - exact (worker_frame_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Valid Launch Worker).
Qed.
