From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainForkEntry ProcessCore ProcessSleep ProductionConsumerRequest ProductionControl
  ProductionExecution ProductionParent ProductionProducerRequest ProductionReap ProductionRoleEntry ProductionRoleHead
  ProductionSpawn ProductionTaskLoads ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerStartup.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainChildEntry MainForkReturn MainIpcReturn
  ProductionComposition ProductionDiagnostics ProductionMainRead ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation delay := WorkerActorResources.actor_start.

Definition first_action call run ep b k ve rb cfg reaped actors tasks owners i child forked stop :=
  exists te stack slot n,
    let parent := Some (root_pid call) in let a := Znth i actors in let cont := MainForkReturn.worker_cont k ve te in
    (forked < n < stop)%nat /\ spawn_registers te rb cfg reaped i /\ role_slot b (role a) slot /\
    role_snapshot ep b rb cfg actors tasks slot stack /\ role_fields cfg i a (m_dry stack) /\
    at_control child parent ep b (m_dry stack) (role_head cont rb cfg i a child slot) (at_state run n) /\
    match slot with
    | Some x => request_acquired run n stop child parent ep b cont rb cfg i a x actors tasks
    | None => producer_first run n stop child parent ep b stack cont rb cfg i (delay a) actors tasks owners
    end.

Theorem launched_worker_first_action points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  first_action call run ep b k ve rb cfg reaped actors tasks (assignments conf records) i child forked stop.
Proof.
  intros Linked Exec Healthy Prefix Symbol Cfg Text Index Size Launch Before Reap.
  pose proof (parsed_delays_in_range _ _ _ _ _ _ Prefix Index) as Delay.
  pose proof (reaped_worker_enters_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Symbol Cfg Text Index Size Delay Launch Before Reap) as Body.
  pose proof (reaped_worker_calls_delay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Cfg Index Size Delay Body Reap) as Startup.
  pose proof (reaped_worker_calls_role _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Cfg Index Size Delay Startup Reap) as Role.
  pose proof (reaped_worker_enters_role _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Role Reap) as Entry.
  pose proof (reaped_worker_reaches_role_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Cfg Index Size Entry Reap) as Head.
  destruct (reaped_worker_first_request _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Head Reap)
    as (te & stack & slot & n & Bound & Regs & Kind & Snapshot & Fields & At & Consumer).
  exists te, stack, slot, n. cbn zeta.
  refine (conj Bound (conj Regs (conj Kind (conj Snapshot (conj Fields (conj At _)))))).
  destruct slot; [exact Consumer|].
  eapply bounded_producer_first; [exact Linked|exact Exec|exact Healthy|lia|
    exact (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap)|exact Cfg|exact I|lia|exact Prefix|exact Snapshot|exact At].
Qed.

Theorem fair_valid_input_worker_actions points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists start finish ep b k ve rb cfg reaped actors tasks ids,
    let launch := worker_launch call run ep b k ve rb cfg reaped actors tasks in
    let first := first_action call run ep b k ve rb cfg reaped actors tasks (assignments conf records) in
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ 4 <= Zlength actors <= 32 /\ Zlength ids = Zlength actors /\ NoDup ids /\
    launch_history launch start ids finish /\
    (forall i child, nth_error ids i = Some child ->
      exists forked, (start <= forked < finish)%nat /\ launch (Z.of_nat i) child forked /\
        forall stop raw, (finish <= stop)%nat ->
          action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
          first (Z.of_nat i) child forked stop) /\
    exists i child forked stop, nth_error ids i = Some child /\ (start <= forked < finish)%nat /\ (finish <= stop)%nat /\
      launch (Z.of_nat i) child forked /\ first (Z.of_nat i) child forked stop /\
      action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_reaps_worker _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (start & finish & forked & stop & t & eb & eo & le & regs & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & ids & te & jm & i & child & Time & Bound & At & Launch & Reap & Prefix &
        Cfg & _ & _ & _ & _ & _ & _ & Text & _ & Count & Size & Distinct & History & _).
  set (k := Kseq reap_tail (MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b
    (Input.capacity conf) sid)) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  exists start, finish, (Vptr eb eo), b, k, ve, rb, cfg, reaped, actors, tasks, ids. cbn zeta.
  refine (conj Prefix (conj Cfg (conj Count (conj Size (conj Distinct (conj History _)))))).
  assert (Range : forall z pid, nth_error ids z = Some pid -> 0 <= Z.of_nat z < Zlength actors).
  { intros z pid Nth. rewrite <- Size, Zlength_correct. assert ((z < length ids)%nat) by (apply nth_error_Some; congruence). lia. }
  split.
  - intros z pid Nth. destruct (proj2 (launch_history_index _ _ _ _ History) z pid Nth) as (j & Order & Launched).
    exists j. refine (conj Order (conj Launched _)). intros u raw U Event.
    exact (launched_worker_first_action _ _ _ _ _ _ k ve _ _ _ _ _ _ _ j u raw _ _ Linked Exec Healthy Prefix
      eq_refl Cfg Text (Range z pid Nth) (proj2 Count) Launched ltac:(lia) Event).
  - exists i, child, forked, stop. refine (conj At (conj Time (conj (proj1 Bound) (conj Launch (conj _ Reap))))).
    exact (launched_worker_first_action _ _ _ _ _ _ k ve _ _ _ _ _ _ _ forked stop Int.zero _ _ Linked Exec Healthy Prefix
      eq_refl Cfg Text (Range i child At) (proj2 Count) Launch ltac:(lia) Reap).
Qed.
