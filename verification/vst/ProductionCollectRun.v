From SemFlow Require Import ProductionActionSpan.
From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainReapTable ProcessCore ProcessSleep ProductionCollectLoop
  ProductionCollectStart ProductionCollectFinish ProductionExecution ProductionInitialPool ProductionPoolRuns
  ProductionReapSlots ProductionSpawn ProductionWorkerRun.
From SemFlow Require ConfigOwned ConfigReadPrefix ConfigTask Input MainIpcReturn ProductionComposition
  ProductionDiagnostics ProductionMainRead ProgramLink.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The launch witness and the wait event bound the same worker, even when
   its first actions precede the parent's first execution of waitpid. *)
Theorem fair_collect_run points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n le regs fd sid actors tasks ids,
    let b := shared_addr c in let launch := collector_launch call run c actors tasks in
    let replay := collected_worker program call run c start conf records actors tasks in
    let slots := map Some ids in
    caller c = MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program (config_addr c) tasks (pid_addr c) (counts_addr c) (status_addr c) /\
      ProductionSpawn.root_entry call run start (shared_addr c) (caller c) (collector_env c) le
        (run_addr c) (config_addr c) (flag_addr c) fd tasks) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    collector_private c /\ run_addr c <> b /\ counts_addr c <> b /\ flag_addr c <> b /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) /\
    launch_origin program call conf records (at_state run start) b sid (config_addr c) tasks /\
    initial_pool conf records tasks (at_state run start) b sid /\
    4 <= Zlength actors <= 32 /\ Zlength ids = Zlength actors /\ tracks_forks ids slots /\
    launch_history launch start ids finish /\ (finish <= n)%nat /\ launch_projection run (root_pid call) start finish n ids /\
    collect_boundary call run c (map Some ids) (collector_data c sid conf actors tasks (initial_counts conf)) n /\
    (exists i child forked j u t, 0 <= i < Zlength slots /\ Znth i slots = Some child /\
      (start <= forked < finish)%nat /\ launch i child forked /\ collect_events call run n j u t child /\
      report_site call run c slots (collector_data c sid conf actors tasks (initial_counts conf)) i child t /\
      replay i child forked j) /\
    forall (counts : list (option positive) -> list val) effect (inv : loop_guard),
      let payload := fun table => collector_data c sid conf actors tasks (counts table) in
      counts slots = initial_counts conf -> inv slots n -> guard_gap call run c inv ->
      report_resume call run c ids launch start finish payload effect inv ->
      exists order final last mark release,
        collection call run c launch start finish payload
          (fun table i child forked j t v => effect table i child forked j t v /\ replay i child forked j) slots n order final last /\
        Permutation ids order /\ tracks_forks ids final /\ outstanding final = [] /\
        (n <= last <= mark)%nat /\ (mark < release)%nat /\
        action_at run mark = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
        action_at run release = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
        children_returned call run c sid conf actors tasks (S release).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_collect_start _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & le & regs & fd & sid & actors & tasks & ids & Caller & Fd & Result & Prefix & Private &
        Run & Prod & Flag & Text & Unique & Origin & Pool & Bounds & Size & Tracks & History & Later & Quiet & Head & Worker).
  exists c, start, finish, n, le, regs, fd, sid, actors, tasks, ids. cbn zeta.
  refine (conj Caller (conj Fd (conj Result (conj Prefix (conj Private (conj Run (conj Prod (conj Flag
    (conj Text (conj Unique (conj Origin (conj Pool (conj Bounds (conj Size (conj Tracks (conj History (conj Later (conj Quiet (conj Head _))))))))))))))))))).
  pose proof (proj2 (spawn_fills_pid_table ids)) as Filled.
  assert (Count : Zlength ids <= 32) by lia.
  split.
  - assert (More : outstanding (map Some ids) <> []) by
      (rewrite Filled; intro Empty; rewrite Empty, Zlength_nil in Size; lia).
    destruct (fair_collect_report _ _ _ _ _ _ _ _ _ Linked Exec Allowed Healthy Private Count Tracks More Head)
      as (j & u & t & i & child & Events & _ & Range & Entry & Report).
    destruct (slot_launch _ _ _ _ _ _ _ History Tracks Range Entry) as (forked & Time & Launch).
    exists i, child, forked, j, u, t.
    refine (conj Range (conj Entry (conj Time (conj Launch (conj Events (conj Report _)))))).
    destruct Events as (Times & _ & Event & _). rewrite Zlength_map in Range.
    exact (Worker i child forked j Range Time Launch ltac:(lia) Event).
  - intros counts effect inv Initial Seed Gap Resume.
    set (payload := fun table => collector_data c sid conf actors tasks (counts table)).
    set (extended := fun table i child forked j t v => effect table i child forked j t v /\
      collected_worker program call run c start conf records actors tasks i child forked j).
    assert (Next : report_resume call run c ids (collector_launch call run c actors tasks) start finish payload extended inv).
    { intros slots m j u t i child forked Prior Bound Tracked Range Entry Time Launch Events Report.
      destruct (Resume _ _ _ _ _ _ _ _ Prior Bound Tracked Range Entry Time Launch Events Report) as (v & Advance & Done & Back).
      exists v. refine (conj Advance (conj (conj Done _) Back)).
      destruct Events as (Times & _ & Event & _). rewrite (proj1 Tracked) in Range.
      exact (Worker i child forked j Range Time Launch ltac:(lia) Event). }
    assert (Start : collect_boundary call run c (map Some ids) (payload (map Some ids)) n) by (unfold payload; now rewrite Initial).
    destruct (fair_collect_loop _ _ _ _ _ _ _ _ _ _ _ inv Linked Exec Allowed Healthy Private Count History Gap Next _ _ Later Tracks Seed Start)
      as (order & final & last & Trace & Perm & End & Final & Empty & Done).
    rewrite Filled in Perm. assert (Call : is_call_cont (caller c)) by (rewrite Caller; exact I).
    destruct (fair_collect_finish _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec (proj1 Allowed) Healthy Call Private Run Prod Flag Text
      (eq_trans (proj1 Final) Size) Empty Done) as (u & v & Times & Mark & Release & Returned).
    exists order, final, last, u, v. refine (conj Trace (conj Perm (conj Final (conj Empty (conj _ (conj _
      (conj Mark (conj Release Returned)))))))); lia.
Qed.
