From SemFlow Require Import ProductionActionSpan ProductionRootSpan ProductionPartialAbort ProductionFailureInput ProductionEmptyClosed.
From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem compcert_rmaps res_predicates.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainForkSchedule ProcessCore ProcessSleep ProductionSpawn ProductionConcurrentFork
  ProductionControl ProductionExecution ProductionFirstFork ProductionLedger ProductionMainChildren ProductionParent
  ProductionRootKernel ProductionStartupFrame ProductionWorkerEntry.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainChildCounts MainChildEntry MainClose
  MainForkReturn MainIpcReturn MainSpawnLoop Observation ProcessFork ProductionComposition ProductionDiagnostics ProductionMainRead
  ProgramLink Protocol SharedInit SharedImportJuicy WorkerSpawnResources WritevMemory.
From SemFlow Require ConfigInit MainReapFinish MainSharedInit ProcessMutex ProductionConfigStorage ProductionTimedFrame ScalarImage.

Import ListNotations.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainIpcReturn.linked_run_children.
Local Notation pid_table := MainSpawnLoop.spawned_pid_table.
#[local] Existing Instance ConfigActors.actor_cell_default.

Definition spawn_outcome points program call conf records run (complete : bool) :=
  exists mapped created configured start eb eo le regs fd rb cfg reaped b sid actors tasks children producers status ids t,
    let pid := root_pid call in let ep := Vptr eb eo in let count := Zlength actors in
    let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid in
    let ve := MainChildEntry.child_env children producers status in
    let R := (spawn_private rb cfg b sid conf actors tasks producers status eb eo * caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic in
    (mapped < created < configured)%nat /\ (configured < start)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction pid (Mapped b SharedInit.shared_size))) /\
    action_at run created = Some (KernelEvent (ProcessAction pid (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction pid (SemaphoreConfigured (Protocol.permits (Input.input_initial conf records))))) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program cfg tasks children producers status /\
      root_entry call run start b k ve le rb cfg reaped fd tasks) /\
    cfg <> b /\ rb <> b /\ children <> b /\ producers <> b /\ status <> b /\ eb <> b /\
    (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) /\
    4 <= count <= 32 /\ reaped <> b /\ launch_origin program call conf records (at_state run start) b sid cfg tasks /\
    private_to b (spawn_private rb cfg b sid conf actors tasks producers status eb eo) /\ private_to b R /\
    fork_report program call run start ep b k children producers status /\
    0 < Zlength ids /\ NoDup ids /\
    launch_history (worker_birth call run ep b (Kseq reap_tail k) ve rb cfg reaped actors tasks) start ids t /\
    launch_projection run pid start t t ids /\
    if complete then Zlength ids = count /\
      spawn_checkpoint call run (Kseq reap_tail k) rb cfg reaped b children producers status eb eo sid conf actors tasks ids t
    else Zlength ids < count /\
      partial_abort points program call run k rb cfg reaped b children producers status eb eo sid conf actors tasks ids t.

Lemma no_empty_denial points program call run k rb cfg reaped b children producers status eb eo sid conf actors tasks start t birth :
  (exists child, action_at run start = Some (KernelEvent (ProcessAction (root_pid call) (Forked child)))) ->
  launch_history birth start [] t ->
  ~ denied_iteration points program call run k rb cfg reaped b children producers status eb eo sid conf actors tasks [] t.
Proof.
  intros (child & First) History (te & jm & _ & _ & _ & j & err & next & Time & Wait & Event & _).
  assert (Eq : start = t).
  { inversion History; subst; [reflexivity|].
    match goal with H : _ ++ [_] = [] |- _ => apply app_eq_nil in H; destruct H as [_ Bad]; discriminate Bad end. }
  destruct (Nat.eq_dec start j) as [->|Other]; [congruence|]. exact (Wait start _ ltac:(lia) First eq_refl).
Qed.

Theorem first_spawn_outcome points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> first_spawn program call conf records run ->
  exists complete, spawn_outcome points program call conf records run complete.
Proof.
  intros Link Exec Fair First. destruct (first_spawn_checkpoint _ _ _ _ _ First)
    as (mapped & created & configured & start & eb & eo & le & regs & fd & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & Order & Later & Mapped & Created & Configured & Prefix & Fd & Result & Cfg & Run &
        Table & Prod & Status & Err & Align & Text & Unique & Bounds & Flag & Initial & Outside & Both & Reports & Born & Start).
  set (count := Zlength actors) in *.
  set (k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid) in *.
  destruct (spawn_loop_choice points program call run (Kseq reap_tail k) rb cfg reaped b children producers status eb eo sid
    conf actors tasks Link Exec Fair (proj2 Bounds) Cfg Table Err Align Outside Both start (Z.to_nat count) [] start
    ltac:(rewrite Zlength_nil, Z2Nat.id by lia;lia) (LaunchStart _ _) ltac:(intros j e Range;lia) Start)
    as (ids & t & History & Projection & Finish).
  assert (Positive : 0 < Zlength ids).
  { destruct ids as [|a rest]; [|rewrite Zlength_cons;pose proof (Zlength_nonneg rest);lia].
    destruct Finish as [(Len & _)|(_ & Denied)]; [rewrite Zlength_nil in Len;lia|].
    exfalso. eapply no_empty_denial; [exact Born|exact History|exact Denied]. }
  exists (Z.eqb (Zlength ids) count),mapped,created,configured,start,eb,eo,le,regs,fd,rb,cfg,reaped,b,sid,actors,tasks,
    children,producers,status,ids,t. cbn zeta. fold count k.
  refine (conj Order (conj Later (conj Mapped (conj Created (conj Configured (conj Prefix (conj Fd (conj Result _)))))))).
  refine (conj Cfg (conj Run (conj Table (conj Prod (conj Status (conj Err (conj Align (conj Text (conj Unique _))))))))).
  refine (conj Bounds (conj Flag (conj Initial (conj Outside (conj Both (conj Reports (conj Positive
    (conj (proj1 (launch_history_index _ _ _ _ History)) (conj History (conj Projection _)))))))))).
  fold count in Finish. destruct Finish as [[Eq All]|[Short Denied]].
  - rewrite (proj2 (Z.eqb_eq _ _) Eq). exact (conj Eq All).
  - rewrite (proj2 (Z.eqb_neq (Zlength ids) count) ltac:(lia)). split; [exact Short|].
    exact (partial_denied_aborts points program call run k rb cfg reaped b children producers status eb eo sid
      conf actors tasks ids t Link Exec Fair eq_refl Table Cfg Err Align Both Denied).
Qed.

Definition spawn_failure_obligation points complete := forall program call conf records run,
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> failure_seen run ->
  ProductionComposition.valid_invocation call conf records -> spawn_outcome points program call conf records run complete ->
  failure_result program (linux points) call run.

Theorem failures_after_spawn_loop points :
  spawn_failure_obligation points false -> spawn_failure_obligation points true ->
  ProductionComposition.semflow_recoverable_failure_safety (linux points).
Proof.
  intros Partial Complete. apply failures_after_first_spawn. intros program call conf records run Link Exec Allowed Fault Valid First.
  destruct (first_spawn_outcome _ _ _ _ _ _ Link Exec (proj1 Allowed) First) as [[] Outcome].
  - exact (Complete _ _ _ _ _ Link Exec Allowed Fault Valid Outcome).
  - exact (Partial _ _ _ _ _ Link Exec Allowed Fault Valid Outcome).
Qed.
