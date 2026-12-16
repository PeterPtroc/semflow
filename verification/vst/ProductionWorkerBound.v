From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl MainClight MainForkEntry ProcessCore ProcessSleep ProductionControl
  ProductionExecution ProductionOrdinary ProductionReap ProductionSpawn ProductionWorkerEntry.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainChildEntry MainIpcReturn
  ProductionComposition ProductionDiagnostics ProductionMainRead ProgramLink WorkerSpawnResources.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
#[local] Existing Instance ConfigActors.actor_cell_default.

From SemFlow Require Export ProductionWorkerBase.
From SemFlow Require Import ProductionPrivateSteps.

Definition entered_worker call run ep b k ve rb cfg reaped actors tasks i child forked stop :=
  exists te jm t,
    let parent := Some (root_pid call) in
    let body := WorkerSpawnResources.worker_body_at k ve te rb cfg i in
    (forked < t < stop)%nat /\ spawn_registers te rb cfg reaped i /\
    worker_snapshot ep b rb cfg actors tasks jm /\
    (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) /\
    at_control child parent ep b (m_dry jm) body (at_state run t) /\
    private_span run child (S forked) t /\ worker_ready child parent ep b body rb cfg actors tasks i (at_state run t).

Theorem reaped_worker_enters_body points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  PTree.get _worker_run ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> bounded_delay (ConfigActors.actor_delay (Znth i actors)) ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  entered_worker call run ep b k ve rb cfg reaped actors tasks i child forked stop.
Proof.
  intros Linked Exec Healthy Local Cfg Text Range Count Delay (_ & _ & _ & te & jm & Regs & Snapshot & Owned & Start & _) Time Reap.
  destruct Regs as (Run & Config & Reaped & Index).
  pose proof (fork_to_worker_body program k ve te rb cfg i Linked Local Run Config Index) as Path.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  destruct (bounded_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Path) Start) as (t & Bounds & Quiet & At).
  exists te, jm, t. cbn zeta. refine (conj Bounds (conj (conj Run (conj Config (conj Reaped Index)))
    (conj Snapshot (conj Owned (conj At (conj Quiet _)))))).
  exact (worker_control_refresh _ _ _ _ _ _ _ _ _ _ _ _ Cfg Text Range Count Delay Owned At).
Qed.

Theorem fair_valid_input_reaped_worker_body points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists forked stop ep b k ve rb cfg reaped actors tasks ids i child,
    let index := Z.of_nat i in
    (forked < stop)%nat /\ nth_error ids i = Some child /\ Zlength ids = Zlength actors /\ NoDup ids /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    0 <= index < Zlength actors /\ 4 <= Zlength actors <= 32 /\ bounded_delay (ConfigActors.actor_delay (Znth index actors)) /\
    worker_launch call run ep b k ve rb cfg reaped actors tasks index child forked /\
    entered_worker call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_reaps_worker _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (start & finish & forked & stop & t & eb & eo & le & regs & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & ids & te & jm & i & child & Time & Bound & At & Launch & Reap & Prefix &
        Cfg & _ & _ & _ & _ & _ & _ & Text & _ & Count & Size & Distinct & _).
  assert (Range : 0 <= Z.of_nat i < Zlength actors).
  { rewrite <- Size, Zlength_correct. assert ((i < length ids)%nat) by (apply nth_error_Some; congruence). lia. }
  pose proof (parsed_delays_in_range _ _ _ _ _ _ Prefix Range) as Delay.
  set (k := Kseq reap_tail (MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b
    (Input.capacity conf) sid)) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  assert (Order : (forked < stop)%nat) by lia.
  exists forked, stop, (Vptr eb eo), b, k, ve, rb, cfg, reaped, actors, tasks, ids, i, child. cbn zeta.
  refine (conj Order (conj At (conj Size (conj Distinct (conj Prefix (conj Cfg (conj Text _))))))).
  refine (conj Range (conj Count (conj Delay (conj Launch (conj _ Reap))))).
  exact (reaped_worker_enters_body points program call run _ _ k ve _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    eq_refl Cfg Text Range (proj2 Count) Delay Launch Order Reap).
Qed.
