From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProductionAllocation ProductionBalanceScan ProductionCritical ProductionSpawn ProductionBalances ProductionCast ProductionCollectHistory
  ProductionCollectLoop ProductionCollectStart ProductionCollectedPool ProductionCollectedWorkers ProductionDrain
  ProductionExecution ProductionFairCollection ProductionFairReport ProductionGetLabels ProductionHeldEntry
  ProductionPublicOrigin ProductionPublicScan ProductionResults ProductionRootKernel ProductionSections ProductionTimeline
  ProductionWorkerLog.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Section Collection.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat).
Let actor := worker_key ids actors.
Definition observed_event child t op := exists i, (0 <= i < Zlength actors)%Z /\ nth_error ids (Z.to_nat i) = Some child /\
  occurrence program call run c actors tasks conf i child start records t op.

Definition observed_timeline f :=
  annotated run actor observed_event ids f start last /\ (forall t, NoDup (map Observation.who (f t))) /\
  Observation.ordered_times (interval f start last) /\
  cast_history conf records (interval f start last) (cast_pid ids actor).

Definition counted_timeline f := forall child, In child ids ->
  counted_script call run child start last (track (interval f start last) (actor child)).

Theorem collected_timeline ext : execution program ext call run -> ProductionComposition.valid_invocation call conf records ->
  launched program call run conf records c start finish n sid actors tasks ids ->
  (forall child, In child ids -> observed_child call run ids actors (collector_launch call run c actors tasks) start finish
    (reported_chain program call run c sid conf records tasks actors) (complete_child call run c actors tasks conf records) n last child) ->
  exists f, observed_timeline f /\ counted_timeline f.
Proof.
  intros Exec Valid Launch Children.
  pose proof (assigned_actors _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Table. fold actor in Table.
  assert (Names : NoDup (map (fun p => Input.actor_name (actor p)) ids)).
  { rewrite <- map_map, Table. exact (roster_names _ _ _ Valid). }
  assert (Logs : forall p, In p ids -> exists h, sampled run (actor p) p (observed_event p) start last h /\
    script records (actor p) (Z.pos p) h /\ counted_script call run p start last h).
  { intros p Member. destruct (observed_log _ _ _ _ _ _ _ _ _ _ _ _ _ last Launch p (Children p Member))
      as (h & (i & Range & At & Log) & Life). exists h. split; [|exact Life].
    clear Life Children Launch. induction Log as [lo hi T|lo hi t op rest Early Event Tail IH].
    - exact (samples_nil _ _ _ _ _ _ T).
    - apply samples_cons; [exact Early|exists i; exact (conj Range (conj At Event))|exact IH]. }
  destruct (merge_samples _ _ _ _ _ _ (fun p h => script records (actor p) (Z.pos p) h /\ counted_script call run p start last h) Names Logs) as (f & Source & Distinct & Scripts).
  exists f. split; [|exact (fun p H => proj2 (Scripts p H))]. split; [exact Source|]. split; [exact Distinct|]. split; [exact (interval_ordered _ _ _ _ _ _ _ _ _ _ Exec Source)|].
  apply (cast_of_workers _ _ _ _ _ _ Valid Table); [|exact (fun p H => proj1 (Scripts p H))].
  intros e H. apply interval_members in H as (t & _ & Found).
  destruct (Source t e Found) as (_ & _ & p & Member & Who & _). exists p. exact (conj Member Who).
Qed.
End Collection.

Theorem fair_observed_timeline points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids order final last mark release st picked na nb live i f,
    let b := shared_addr c in let cfg := config_addr c in
    let plan := fork_plan (root_pid call) ids actors records order picked in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) b sid cfg tasks /\
    collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
    root_alone call (collector_errno c) st (host_of (at_state run last)) /\
    get_labels run b sid conf records tasks last picked /\ balance run start plan (root_pid call) last = nil /\
    owner_path program run b cfg sid conf records tasks start last plan /\
    accounted_interval program run b cfg sid conf records tasks start last (balances run start plan) /\
    history run b sid conf tasks start last na nb live i /\
    free_pool conf tasks (at_state run last) b sid na nb live i /\
    accounted_pool program b cfg tasks run conf records (balances run start plan) last na nb live i /\
    observed_timeline program call run conf records c start actors tasks ids last f /\
    counted_timeline call run start actors ids last f.
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_collected_pool _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & order & final & last & mark & release & st & picked &
        na & nb & live & i & Launch & Origin & Done & Alone & Labels & Paid & Owners & Interval & Steps & Free & Pool & Children).
  destruct (collected_timeline _ _ _ _ _ _ _ _ _ _ _ _ _ last _ Exec Valid Launch Children) as (f & Trace).
  exists c,start,finish,n,sid,actors,tasks,ids,order,final,last,mark,release,st,picked,na,nb,live,i,f.
  exact (conj Launch (conj Origin (conj Done (conj Alone (conj Labels (conj Paid (conj Owners
    (conj Interval (conj Steps (conj Free (conj Pool Trace))))))))))).
Qed.
