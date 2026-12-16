From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProductionAllocation ProductionBalanceScan ProductionCritical ProductionSpawn ProductionBalances ProductionCast ProductionCollectHistory
  ProductionCollectLoop ProductionCollectStart ProductionCollectedPool ProductionCollectedWorkers ProductionDrain
  ProductionExecution ProductionFairCollection ProductionFairReport ProductionGetLabels ProductionHeldEntry
  ProductionPublicOrigin ProductionPublicScan ProductionResults ProductionRootKernel ProductionSections ProductionTimeline
  ProductionObservedTimeline ProductionCoverage ProductionDenseRows ProductionReplayCuts ProductionSectionReplay.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Theorem fair_normal_history points program call conf records run :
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
    counted_timeline call run start actors ids last f /\
    replay_cuts run conf c start sid tasks last f /\
    ProductionComposition.timed_history_shape conf records (interval f start last) /\
    Observation.normal_timeline conf records (interval f start last) /\
    row_table program conf b cfg actors tasks ids (ProcessCore.mapping (host_of (at_state run last))) i (interval f start last).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_observed_timeline _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & order & final & last & mark & release & st & picked &
        na & nb & live & i & f & Launch & Origin & Done & Alone & Labels & Paid & Owners & Scan & Steps & Free & Pool & Observed & Counts).
  pose proof (complete_coverage points program call run conf records c start finish n sid actors tasks ids order final last mark release
    picked Linked Exec Launch Done Owners Scan f Observed Valid Healthy Counts _ _ _ _ Free) as Cover.
  assert (Cuts : replay_cuts run conf c start sid tasks last f).
  { intros t a d items j Limit History.
    destruct (sections_replay points program call run conf records c start finish n sid actors tasks ids order last picked
      Linked Exec Launch Scan f Observed Valid Cover t a d items j Limit History) as ((Rep & _) & Updates).
    exact (conj Rep Updates). }
  pose proof (replay_of_cuts points program call run conf records c start finish n sid actors tasks ids order final last mark release
    picked Linked Exec Launch Done Owners Scan f Observed Healthy _ _ _ _ Valid Cuts Steps) as Shape.
  pose proof (history_complete _ _ _ _ Valid Shape) as Normal.
  pose proof (collected_rows points program call run conf records c start finish n sid actors tasks ids last na nb live i f _
    Linked Exec Valid Launch Observed (initial_free_pool _ _ _ _ _ _ (proj1 Scan)) (proj1 (proj1 (proj2 Scan))) Steps Pool Normal) as Table.
  exists c,start,finish,n,sid,actors,tasks,ids,order,final,last,mark,release,st,picked,na,nb,live,i,f.
  exact (conj Launch (conj Origin (conj Done (conj Alone (conj Labels (conj Paid (conj Owners
    (conj Scan (conj Steps (conj Free (conj Pool (conj Observed (conj Counts (conj Cuts
      (conj Shape (conj Normal Table)))))))))))))))).
Qed.
