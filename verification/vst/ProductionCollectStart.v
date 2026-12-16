From SemFlow Require Import ProductionActionSpan.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainReapTable ProcessCore ProcessSleep ProductionCollectLoop
  ProductionExecution ProductionInitialPool ProductionMutexPool ProductionParent ProductionPoolRuns ProductionReap
  ProductionReapReport ProductionReapSlots ProductionSpawn ProductionWaitFrame ProductionWorkerRun.
From SemFlow Require ConfigOwned ConfigReadPrefix ConfigTask Input MainChildEntry MainIpcReturn MainWait
  ProductionComposition ProductionDiagnostics ProductionMainRead ProgramLink WorkerSpawnResources WritevMemory.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition collector_launch call run c actors tasks :=
  worker_launch call run (collector_errno c) (shared_addr c) (Kseq reap_tail (caller c)) (collector_env c)
    (run_addr c) (config_addr c) (flag_addr c) actors tasks.
Definition collector_data c sid conf actors tasks counts :=
  (parent_payload (run_addr c) (config_addr c) (shared_addr c) sid conf actors tasks (counts_addr c) counts *
    caller_reserve (caller c) (shared_addr c) (collector_errno c) (flag_addr c) (config_addr c) conf actors tasks)%logic.
Definition collected_worker program call run c start conf records actors tasks i child forked j :=
  worker_contract program call run start (collector_errno c) (shared_addr c) (config_addr c) conf tasks child j ->
  finished_worker call run (collector_errno c) (shared_addr c) (config_addr c) actors tasks conf records i child forked j.

(* The bound is the actual successful wait, including when a worker ran
   before the parent stored its pid. No second choice of a spawn history. *)
Theorem fair_collect_start points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n le regs fd sid actors tasks ids,
    let b := shared_addr c in let launch := collector_launch call run c actors tasks in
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
    4 <= Zlength actors <= 32 /\ Zlength ids = Zlength actors /\ tracks_forks ids (map Some ids) /\
    launch_history launch start ids finish /\ (finish <= n)%nat /\ launch_projection run (root_pid call) start finish n ids /\
    collect_boundary call run c (map Some ids) (collector_data c sid conf actors tasks (initial_counts conf)) n /\
    (forall i child forked j, 0 <= i < Zlength ids -> (start <= forked < finish)%nat -> launch i child forked ->
      (finish <= j)%nat -> action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
      collected_worker program call run c start conf records actors tasks i child forked j).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_first_waitpid _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (mapped & created & configured & start & finish & n & eb & eo & le & regs & fd & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & ids & te & base & Order & Later & Time & Mapped & Created & Configured & Prefix & Fd & Result &
        Cfg & Run & Table & Prod & Status & Err & Align & Text & Unique & Bounds & Size & Distinct & History & Quiet & Origin & Inv & Regs & Flag & Frame & Wait).
  set (k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid).
  set (c := collector k rb cfg reaped b children producers status eb eo).
  pose proof (origin_initial_pool _ _ _ tasks _ _ _ Valid (proj1 Origin)) as Pool.
  pose proof (initial_slots ids Distinct (launched_pids_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ History)) as Tracks.
  exists c, start, finish, n, le, regs, fd, sid, actors, tasks, ids. cbn zeta.
  refine (conj eq_refl (conj Fd (conj Result (conj Prefix (conj (conj Table (conj Cfg (conj Err (conj Status Align)))) _))))).
  refine (conj Run (conj Prod (conj Flag (conj Text (conj Unique (conj Origin (conj Pool (conj Bounds (conj Size (conj Tracks (conj History (conj Time (conj Quiet _))))))))))))).
  split.
  - unfold collect_boundary. rewrite (proj2 (spawn_fills_pid_table ids)), Size. split; [exact Inv|].
    exists te, base, Vundef. destruct Regs as (R & C & F & _). split; [exact (conj R (conj C F))|].
    split.
    { intro bytes. apply WorkerSpawnResources.sepcon_private; [apply parent_payload_outside|apply caller_reserve_outside]; assumption. }
    split.
    + unfold collector_frame, collect_frame. rewrite Zlength_map, Size.
      eapply WritevMemory.use_derives; [|exact Frame].
      unfold parent_wait_frame, spawn_frame, table_frame, spawn_private, collector_data.
      cbn [c collector_errno errno_addr errno_offset status_addr pid_addr config_addr run_addr shared_addr counts_addr flag_addr].
      change (MainChildEntry.child_status_uninit status) with (@data_at MainWait.CompSpecs Tsh tint Vundef (Vptr status Ptrofs.zero)). cancel. apply VST.msl.seplog.derives_refl.
    + destruct ids; [rewrite Zlength_nil in Size; lia|exact Wait].
  - intros i child forked j Range Time' Launch Bound Reap (Client & Entries).
    destruct Pool as (Attached & Sem & Lock & _).
    eapply (bounded_worker_run points program call run (Vptr eb eo) b (Kseq reap_tail k)
      (MainChildEntry.child_env children producers status) rb cfg reaped actors tasks i child forked j conf records
      Linked Exec Healthy Prefix eq_refl eq_refl Cfg Text ltac:(lia) ltac:(lia) Launch ltac:(lia) Reap).
    eapply entry_locked_pool; [exact Linked|exact Exec| |exact Entries]. exact (conj Attached (conj Lock Client)).
Qed.
