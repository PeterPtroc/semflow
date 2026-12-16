From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainForkEntry ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionMutexEntry ProductionParent ProductionProducerLoop ProductionProducerPlan ProductionProducerRequest ProductionProducerScan ProductionReap
  ProductionRoleEntry ProductionRoleHead ProductionSleepSchedule ProductionSpawn ProductionTaskLoads ProductionWorkerBound ProductionWorkerDispatch
  ProductionWorkerEntry ProductionWorkerExit ProductionWorkerRole ProductionWorkerStartup.
From SemFlow Require ConfigActors ConfigDelayRefinement ConfigOwned ConfigReadPrefix ConfigTask Input MainForkReturn
  MainChildEntry MainIpcReturn Observation ProductionComposition ProductionDiagnostics ProductionMainRead ProductionProgress
  ProgramLink WorkerActorResources WorkerDelay.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation start := WorkerActorResources.actor_start.
Local Notation key := ConfigActors.actor_key.
Local Notation worker := MainForkReturn.worker_cont.

Definition plan_for records a := Input.tasks_for (Input.kind (key a)) (Input.ordinal (key a)) records.

(* The bound is measured from the real fork, including the time spent waiting
   for the first scheduled child step. Keep the same call frame throughout. *)
Theorem producer_head_after_startup points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  0 <= i < 32 -> role (Znth i actors) = true ->
  worker_role_request call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  exists te stack n, (forked < n < stop)%nat /\ no_commit run child (S forked) n /\ spawn_registers te rb cfg reaped i /\
    run_time run forked + Observation.nanos (start (Znth i actors)) <= run_time run n /\
    role_snapshot ep b rb cfg actors tasks None stack /\
    at_control child (Some (root_pid call)) ep b (m_dry stack)
      (producer_head (worker k ve te) rb cfg i (start (Znth i actors)) child) (at_state run n).
Proof.
  intros Linked Exec Healthy Range Producer
    (te & before & after & request & done & identity & dispatch & Times & Later & Limit & Regs & _ & _ & Budget & Saved & _ & _ & Early & _ & At) Reap.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End. rewrite Producer in At.
  destruct (bounded_role_entry _ _ _ _ dispatch stop _ _ _ _ _ (worker k ve te) rb cfg i (start (Znth i actors)) true _ _
    Linked Exec Healthy ltac:(lia) End Saved At) as (j & [x|] & stack & J & Bound & Quiet & Kind & _ & Snapshot & Entry).
  { destruct Kind as (Bad & _). discriminate. }
  destruct (bounded_private_path _ _ _ _ (S j) stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (producer_head_path _ (worker k ve te) rb cfg i (start (Znth i actors)) child Linked Range) Entry) as (n & N & Late & Head).
  exists te, stack, n. split; [lia|]. split.
  { exact (quiet_join _ _ _ _ _ Early (quiet_join _ _ _ _ _ Quiet (quiet_private _ _ _ _ Late))). }
  refine (conj Regs (conj _ (conj Snapshot Head))).
  pose proof (ProductionProgress.execution_clock_monotone _ _ _ _ forked request Exec ltac:(lia)).
  pose proof (ProductionProgress.execution_clock_monotone _ _ _ _ done n Exec ltac:(lia)).
  unfold Observation.nanos, WorkerDelay.ns_ms, run_time in *. lia.
Qed.

Definition finished_producer call run ep records a child forked stop row :=
  let d := Input.effective_delay records (key a) in
  exists n finish exit history,
    (forked < n <= finish)%nat /\ (finish <= exit < stop)%nat /\
    successful_exit run child (Some (root_pid call)) ep exit /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) /\
    producer_steps run child row a n false (plan_for records a) finish history /\
    Observation.producer_history (key a) (Z.pos child) d (run_time run forked + Observation.nanos (Input.startup_ms d))
      (plan_for records a) (history ++ producer_end run child a exit stop).

Definition producer_post (post : nat -> Prop) call run ep records a child forked stop row :=
  let d := Input.effective_delay records (key a) in
  exists n finish exit history,
    (forked < n <= finish)%nat /\ (finish <= exit < stop)%nat /\
    post exit /\ successful_exit run child (Some (root_pid call)) ep exit /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) /\
    producer_steps run child row a n false (plan_for records a) finish history /\
    Observation.producer_history (key a) (Z.pos child) d (run_time run forked + Observation.nanos (Input.startup_ms d))
      (plan_for records a) (history ++ producer_end run child a exit stop).

Theorem dispatched_producer_history points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records row invariant :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get __exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> role (Znth i actors) = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  plan_stable run child forked invariant -> invariant (S forked) (plan_for records (Znth i actors)) ->
  (plan_for records (Znth i actors) <> [] -> forall te, spawn_registers te rb cfg reaped i ->
    put_dispatch run forked stop child (Some (root_pid call)) ep b
      (role_cont (worker k ve te) rb cfg i (start (Znth i actors)) child true) rb cfg i actors tasks conf records row invariant) ->
  producer_post (fun t => invariant t []) call run ep records (Znth i actors) child forked stop row.
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Producer Launch Before Reap Stable Initial Segment.
  pose proof (parsed_delays_in_range _ _ _ _ _ _ Prefix Index) as Delay.
  pose proof (reaped_worker_enters_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Symbol Cfg Text Index Size Delay Launch Before Reap) as Body.
  pose proof (reaped_worker_calls_delay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Cfg Index Size Delay Body Reap) as Startup.
  pose proof (reaped_worker_calls_role _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Cfg Index Size Delay Startup Reap) as Role.
  destruct (producer_head_after_startup _ _ _ _ _ _ _ _ _ _ _ _ _ i _ _ _ _ Linked Exec Healthy ltac:(lia) Producer Role Reap)
    as (te & stack & n & Bound & Quiet & Regs & Budget & Snapshot & Head).
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  set (a := Znth i actors) in *. set (parent := Some (root_pid call)) in *. set (cont := worker k ve te) in *.
  assert (Loop : exists finish after history, (n <= finish < stop)%nat /\
    at_control child parent ep b (m_dry after) (Returnstate (Vint Int.zero) cont) (at_state run finish) /\
    invariant finish [] /\ producer_steps run child row a n false (plan_for records a) finish history).
  { (* An empty plan cannot reach the dispatch contract. Keep its final
       invariant by running the same private scan in both cases. *)
    set (inv := fun t jobs => invariant t jobs /\ (plan_for records a = [] -> jobs = [])).
    assert (Stable' : plan_stable run child forked inv).
    { intros j u jobs Times No [P Empty]. split; [exact (Stable j u jobs Times No P)|exact Empty]. }
    assert (Dispatch : put_dispatch run forked stop child parent ep b
      (role_cont cont rb cfg i (start a) child true) rb cfg i actors tasks conf records row inv).
    { intros q base r job regs prev J Match Job Owner Kept Ptr Time [Due Nonempty] Snap Request.
      assert (SomeJob : plan_for records a <> []) by (intro Eq; specialize (Nonempty Eq); discriminate Nonempty).
      destruct (Segment SomeJob te Regs q base r job regs prev J Match Job Owner Kept Ptr Time Due Snap Request)
        as (sid & lock & req & first & put & publish & na & nb & u & reg & fresh & L & R & P & U & Tail & Rest).
      exists sid,lock,req,first,put,publish,na,nb,u,reg,fresh.
      refine (conj L (conj R (conj P (conj U (conj (conj Tail _) Rest))))). intro Eq. contradiction. }
    destruct (dispatched_producer_loop _ _ _ _ forked stop child parent ep b cont rb cfg i (start a) _ _ _ _ _ row inv
      Linked Exec Healthy End Cfg I Index Size Prefix Stable' Dispatch n stack _ 0 false ltac:(lia)
      ltac:(pose proof (Zlength_nonneg (assignments conf records)); lia)
      ltac:(rewrite (initial_plan _ _ _ _ _ _ Prefix Index Producer); split; [exact (Stable (S forked) n _ ltac:(lia) Quiet Initial)|exact (fun H => H)])
      Snapshot (scan_initial_regs _ _ _ _) Head)
      as (finish & after & history & T & _ & Returned & (Final & _) & Steps).
    rewrite (initial_plan _ _ _ _ _ _ Prefix Index Producer) in Steps.
    exists finish, after, history. exact (conj T (conj Returned (conj Final Steps))). }
  destruct Loop as (finish & after & history & T & Returned & Final & Steps).
  destruct (bounded_worker_exit _ _ _ _ finish stop _ _ _ _ _ k ve te Linked Exec Healthy ltac:(lia) End Free Returned)
    as (exit & Time & No & Exit).
  exists n, finish, exit, history. split; [lia|]. refine (conj Time (conj _ (conj Exit (conj Reap (conj Steps _))))).
  { refine (Stable finish exit [] ltac:(lia) _ Final). intros j batch Range. apply No. lia. }
  destruct Prefix as (_ & _ & Delays & _). unfold ConfigDelayRefinement.current_delays in Delays.
  pose proof ((proj1 (Forall_forall _ _) Delays) _ (Znth_In _ _ Index)) as Eq. fold a in Eq. rewrite <- Eq.
  eapply producer_steps_history; [exact Exec|exact Steps|lia|]. unfold start in Budget. cbn beta iota. lia.
Qed.

Theorem launched_producer_history points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records row :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get __exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> role (Znth i actors) = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  (plan_for records (Znth i actors) <> [] -> forall te, spawn_registers te rb cfg reaped i ->
    put_segment run stop child (Some (root_pid call)) ep b
      (role_cont (worker k ve te) rb cfg i (start (Znth i actors)) child true) rb cfg i actors tasks conf records row) ->
  finished_producer call run ep records (Znth i actors) child forked stop row.
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Producer Launch Before Reap Segment.
  assert (Post : producer_post (fun _ => True) call run ep records (Znth i actors) child forked stop row).
  2: { destruct Post as (n & finish & exit & h & Time & Bound & _ & Rest).
       exists n,finish,exit,h. exact (conj Time (conj Bound Rest)). }
  eapply dispatched_producer_history with (invariant := fun _ _ => True); [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|
    exact Cfg|exact Text|exact Index|exact Size|exact Producer|exact Launch|exact Before|exact Reap|exact (fun _ _ _ _ _ _ => I)|exact I|].
  intros Nonempty te Regs. eapply guard_put_dispatch; [exact Linked|exact Exec|exact Healthy|
    exact (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap)|exact (Segment Nonempty te Regs)].
Qed.

(* An empty assignment uses neither a log row nor a semaphore operation.
   This specialization needs no contract for an unexecuted PUT. *)
Theorem fair_empty_producer_history points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists first finish ep b k ve rb cfg reaped actors tasks ids,
    let launch := worker_launch call run ep b k ve rb cfg reaped actors tasks in
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    Zlength ids = Zlength actors /\ NoDup ids /\ launch_history launch first ids finish /\
    forall i child, nth_error ids i = Some child ->
      exists forked, (first <= forked < finish)%nat /\ launch (Z.of_nat i) child forked /\
        forall stop, (finish <= stop)%nat ->
          action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
          let a := Znth (Z.of_nat i) actors in role a = true -> plan_for records a = [] ->
          exists exit, (forked < exit < stop)%nat /\ successful_exit run child (Some (root_pid call)) ep exit /\
            let d := Input.effective_delay records (key a) in
            Observation.producer_history (key a) (Z.pos child) d
              (run_time run forked + Observation.nanos (Input.startup_ms d)) [] (producer_end run child a exit stop).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_reaps_worker _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (first & finish & _fork & _stop & t & eb & eo & le & regs & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & ids & te & jm & z & pid & Time & Bound & At & Launch & Reap & Prefix &
        Cfg & _ & _ & _ & _ & _ & _ & Text & _ & Count & Size & Distinct & History & _).
  set (k := Kseq reap_tail (MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b
    (Input.capacity conf) sid)) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  exists first, finish, (Vptr eb eo), b, k, ve, rb, cfg, reaped, actors, tasks, ids. cbn zeta.
  refine (conj Prefix (conj Size (conj Distinct (conj History _)))).
  intros i child Nth. destruct (proj2 (launch_history_index _ _ _ _ History) i child Nth) as (j & Order & Launched).
  exists j. refine (conj Order (conj Launched _)). intros stop U Event Producer Empty.
  assert (Range : 0 <= Z.of_nat i < Zlength actors).
  { rewrite <- Size, Zlength_correct. assert ((i < length ids)%nat) by (apply nth_error_Some; congruence). lia. }
  destruct (launched_producer_history _ _ _ _ _ _ k ve _ _ _ _ _ _ _ j stop _ _ (fun _ _ => False)
    Linked Exec Healthy Prefix eq_refl eq_refl Cfg Text Range (proj2 Count) Producer Launched ltac:(lia) Event
    ltac:(contradiction)) as (n & returned & exit & history & N & Exit & Actual & _ & Steps & Hist).
  rewrite Empty in Steps, Hist. inversion Steps; subst. exists exit. split; [lia|]. exact (conj Actual Hist).
Qed.
