From Coq Require Import Lia List PArith ZArith.
From compcert Require Import Clight Integers Maps.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAllocation ProductionBalanceScan ProductionBalances
  ProductionClientStack ProductionCollectLoop ProductionCommitSpan ProductionCritical ProductionExecution
  ProductionFairClose ProductionFairCollection ProductionGetLabels ProductionHeldEntry ProductionMutexSchedule
  ProductionParentHistory ProductionParentOwners ProductionPermitInterval ProductionPublicImage ProductionPublicScan
  ProductionRootKernel ProductionSections ProductionSectionScan ProductionSemop ProductionSpawn SysV.
From SemFlow Require ConfigActors ConfigTask Input ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

(* The final wait has no successor request. Every parent acquisition in
   the completed chain already has its matching release inside the chain. *)
Lemma parent_releases program run pid b cfg sid conf records tasks n u keys :
  parent_chain program run pid b cfg sid conf records tasks n u keys ->
  forall j ac, n <= j < u -> acquire_batch ac -> batch_event run j pid sid ac Committed ->
    ~ permit_interval run (Some pid) (S j) u.
Proof.
  induction 1 as [n u Le Gap|n t u l r L IH R IR|first last a Time Lock Quiet Release Body|
    first last lane count Time Lock Quiet Release Body]; intros j ac Range Acquire Event Still.
  - exact (Gap j ac Range (proj1 Event)).
  - pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ L).
    pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ R).
    destruct (Nat.lt_ge_cases j t).
    + exact (IH j ac ltac:(lia) Acquire Event ltac:(intros i p op B; apply Still; lia)).
    + exact (IR j ac ltac:(lia) Acquire Event Still).
  - pose proof (ProductionParentOwners.parent_only_lock _ _ _ _ _ _ _ _ Range Quiet Release ReleaseUnlock Acquire Event) as ->.
    exact (proj2 (permit_owner _ _ _ _ last Still ltac:(lia)) _ (proj1 Release)).
  - pose proof (ProductionParentOwners.parent_only_lock _ _ _ _ _ _ _ _ Range Quiet Release (ReleasePublish _ _) Acquire Event) as ->.
    exact (proj2 (permit_owner _ _ _ _ last Still ltac:(lia)) _ (proj1 Release)).
Qed.

Section Collection.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive)
  (order : list positive) (final : list (option positive)) (last mark release : nat).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Context (Launch : launched program call run conf records c start finish n sid actors tasks ids)
  (Done : collected program call run conf records c start finish n sid actors tasks ids order final last mark release).

Lemma complete_parent : parent_chain program run pid b cfg sid conf records tasks start last
    (map (worker_key ids actors) order).
Proof.
  destruct Launch as [_ _ _ _ _ _ _ _ Size Tracks History Later Trace _]. destruct Done as [Run _ _ _ _ _ _ _].
  pose proof (fair_parent_calls program call run c sid conf records tasks actors) as Calls.
  pose proof (proj1 (launch_history_index _ _ _ _ History)) as Distinct.
  assert (Time : start <= finish) by (clear -History; induction History; lia).
  eapply ProductionParentOwners.parent_join with (left := nil) (right := map (worker_key ids actors) order) (t := n).
  - apply parent_gap; [lia|exact (deadline_launch_quiet _ _ _ _ _ _ Trace)].
  - exact (collection_chain program call run c sid conf records tasks ids actors _ start finish _ _ _ _ _ _ _ _ _
      Size Distinct Calls Run Tracks).
Qed.

Theorem collected_pool points st stock : ProgramLink.linked = Some program -> execution program (linux points) call run ->
  root_alone call (collector_errno c) st (host_of (at_state run last)) ->
  accounted_interval program run b cfg sid conf records tasks start last stock ->
  exists na nb live i, history run b sid conf tasks start last na nb live i /\
    free_pool conf tasks (at_state run last) b sid na nb live i /\
    accounted_pool program b cfg tasks run conf records stock last na nb live i.
Proof.
  intros Linked Exec Alone (Initial & Interval & Seed & Idle & Owners).
  pose proof complete_parent as Chain. pose proof (parent_bounds _ _ _ _ _ _ _ _ _ _ _ _ Chain) as Time.
  destruct (scan_invariant _ _ _ _ _ _ _ _ _ _ _ last _ Linked Exec Initial (proj1 Interval) Seed
    (accounted_idle _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Interval Idle) Owners ltac:(lia))
    as [(na & nb & live & i & Steps & Image)|(first & who & ac & na & nb & live & i & Open & Image)].
  - exists na,nb,live,i. split; [exact Steps|]. split; [|exact Image].
    exact (proj2 (proj2 (proj2 (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial (proj1 Interval) Steps)))).
  - exfalso. destruct (opened_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial (proj1 Interval) Open)
      as (_ & _ & _ & Running).
    destruct (Running who eq_refl) as (proc & src & Found & Live).
    destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone Found) as (-> & _).
    destruct Open as (Past & Early & Acquire & Event & Still).
    pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Past)) as Bound.
    exact (parent_releases _ _ _ _ _ _ _ _ _ _ _ _ Chain first ac ltac:(lia) Acquire Event Still).
Qed.
End Collection.

(* The free pool and the worker and parent observations refer to one and
   the same cut. In particular the PID assignment and GET labels agree. *)
Theorem fair_collected_pool points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids order final last mark release st picked na nb live i,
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
    forall child, In child ids -> ProductionCollectHistory.observed_child call run ids actors
      (ProductionCollectStart.collector_launch call run c actors tasks) start finish
      (ProductionFairReport.reported_chain program call run c sid conf records tasks actors)
      (ProductionCollectedWorkers.complete_child call run c actors tasks conf records) n last child.
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (stack_collection _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & Launch & Origin & order & final & last & mark & release &
        Done & _ & (picked & Labels & Paid & Owners & Interval & Children) & st & Alone).
  destruct (collected_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Done _ _ _ Linked Exec Alone Interval)
    as (na & nb & live & i & Steps & Free & Pool).
  exists c,start,finish,n,sid,actors,tasks,ids,order,final,last,mark,release,st,picked,na,nb,live,i.
  exact (conj Launch (conj Origin (conj Done (conj Alone (conj Labels (conj Paid (conj Owners
    (conj Interval (conj Steps (conj Free (conj Pool Children))))))))))).
Qed.
