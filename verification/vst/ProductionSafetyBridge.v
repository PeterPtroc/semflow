From Coq Require Import Arith Lia List ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionAfterChildren ProductionExecution
  ProductionFairCollection ProductionMainDestroy ProductionMainReturn ProductionMainTrace ProductionMonitor
  ProductionNormalOutput ProductionRootKernel ProductionSingleProcessSafety ProductionSoloRanges ProductionSoloSafety
  ProductionSoloView.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics ProgramLink.
Local Open Scope nat_scope.

Theorem safety_bridge program call conf records run start last f u finish :
  execution program linux call run -> start <= last -> last < u -> u < finish ->
  action_at run u = Some (KernelEvent (ProcessAction (root_pid call) SemaphoreRemoved)) ->
  cleanup_span points call run last u (at_state run finish) ->
  run_history program call conf records run start last f -> returned call (at_state run finish) ->
  (forall n, start <= n < last -> state_safe program linux call (at_state run n)) ->
  ProductionComposition.safe_run program linux call run.
Proof.
  intros Exec First Before End Remove Clean History Return Mid.
  destruct History as (c & fork & wait & sid & actors & tasks & ids & order & final & mark & release & st & picked &
    na & nb & live & i & Launch & _ & Done & Alone & _ & _ & _ & _ & _ & Free & _).
  destruct (main_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as
    (le & regs & fd & _ & _ & _ & _ & _ & _ & _ & _ & (Distinct & _) & Startup & _).
  assert (Only : only_root_process call (at_state run last)).
  { intros pid p Found. exact (proj1 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone Found)). }
  pose proof (cleanup_only _ _ _ last u finish Exec Only Remove Clean) as Post.
  assert (Final : state_safe program linux call (at_state run finish)).
  { destruct Return as (status & p & m & Found & Parent & Running).
    pose proof (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _
      (execution_reaches_states _ _ _ _ Exec finish)) as Image.
    eapply ProductionSingleProcessSafety.single_process_state_safe;
      [exact (Post finish ltac:(lia))|exact (proj2 (proj2 Image) Distinct)|exact Found|exact Parent|exact Running|].
    left. exists status,p,m. exact (conj Found (conj Parent Running)). }
  destruct Done as [Trace _ _ _ _ _ _ _].
  destruct (collection_final _ _ _ _ _ _ _ _ _ _ _ _ _ Trace) as (_ & te & jm & old & _ & _ & _ & _ & _ & _ & _ & Idle & _).
  pose proof (solo_awake _ _ _ _ _ _ _ Exec Alone Idle) as Awake.
  pose proof (solo_span points program call run last finish Exec Distinct Post
    (or_introl (proj1 (proj1 Free))) Awake Final) as SafePost.
  assert (Start : state_safe program linux call (at_state run start)).
  { destruct (Nat.eq_dec start last) as [E|Ne]; [apply SafePost|apply Mid]; lia. }
  intro n. destruct (Nat.lt_ge_cases n start) as [Early|Late].
  - destruct (proj1 Exec) as [_ (globals & m & main & fn & argv & ep & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & Unmapped & _ & _ & Empty & _)].
    exact (solo_span points program call run 0 start Exec Distinct (startup_only _ _ _ _ Exec Startup)
      (or_intror Unmapped) Empty Start n ltac:(lia)).
  - destruct (Nat.lt_ge_cases n last); [apply Mid;lia|].
    destruct (Nat.le_ge_cases n finish) as [Near|Far]; [apply SafePost; lia|].
    now rewrite (returned_state_persists _ _ _ _ _ _ _ Exec eq_refl Return Far).
Qed.
