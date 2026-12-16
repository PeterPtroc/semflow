From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainForkEntry ProcessCore ProcessSleep ProductionConsumerHistory
  ProductionConsumerRecord ProductionConsumerRun ProductionExecution ProductionLockedPool ProductionParent
  ProductionProducerHistory ProductionProducerRecord ProductionProducerRun ProductionReap ProductionSpawn.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainChildEntry MainIpcReturn
  ProductionComposition ProductionDiagnostics ProductionMainRead ProgramLink WorkerActorResources WorkerClight.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition finished_worker call run ep b cfg actors tasks conf records i child forked stop :=
  let a := Znth i actors in
  if WorkerActorResources.actor_is_producer a then
    finished_producer call run ep records a child forked stop (producer_row run child b cfg i tasks conf)
  else finished_consumer call run ep records a child forked stop (consumer_row run child b cfg i a tasks conf).

Theorem bounded_worker_run points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  locked_pool run stop child (Some (root_pid call)) ep b cfg conf tasks ->
  finished_worker call run ep b cfg actors tasks conf records i child forked stop.
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Launch Before Reap Pool.
  unfold finished_worker. destruct (WorkerActorResources.actor_is_producer (Znth i actors)) eqn:Role.
  - eapply bounded_producer_run; [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|
      exact Cfg|exact Text|exact Index|exact Size|exact Role|exact Launch|exact Before|exact Reap|].
    intro. now apply locked_producer.
  - eapply bounded_consumer_run; [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|
      exact Cfg|exact Text|exact Index|exact Size|exact Role|exact Launch|exact Before|exact Reap|].
    now apply locked_consumer.
Qed.

(* Keep the original PID table, even as the parent removes members of the
   outstanding ledger. The first successful reap is witnessed separately. *)
Theorem fair_valid_input_worker_runs points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists start finish ep b k ve rb cfg reaped actors tasks ids sid,
    let launch := worker_launch call run ep b k ve rb cfg reaped actors tasks in
    let complete := finished_worker call run ep b cfg actors tasks conf records in
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ 4 <= Zlength actors <= 32 /\ Zlength ids = Zlength actors /\ NoDup ids /\
    launch_history launch start ids finish /\ pool_origin call conf records (at_state run start) b sid /\
    (forall i child, nth_error ids i = Some child ->
      exists forked, (start <= forked < finish)%nat /\ launch (Z.of_nat i) child forked /\
        forall stop, (finish <= stop)%nat ->
          action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
          locked_pool run stop child (Some (root_pid call)) ep b cfg conf tasks ->
          complete (Z.of_nat i) child forked stop) /\
    exists i child forked stop, nth_error ids i = Some child /\ (start <= forked < finish)%nat /\ (finish <= stop)%nat /\
      launch (Z.of_nat i) child forked /\
      action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) /\
      (locked_pool run stop child (Some (root_pid call)) ep b cfg conf tasks -> complete (Z.of_nat i) child forked stop).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_reaps_worker _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (start & finish & forked & stop & t & eb & eo & le & regs & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & ids & te & jm & i & child & Time & Bound & At & Launch & Reap & Prefix &
        Cfg & _ & _ & _ & _ & _ & _ & Text & _ & Count & Size & Distinct & History & Origin & _).
  set (k := Kseq reap_tail (MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b
    (Input.capacity conf) sid)) in *.
  set (ve := MainChildEntry.child_env children producers status) in *.
  exists start, finish, (Vptr eb eo), b, k, ve, rb, cfg, reaped, actors, tasks, ids, sid. cbn zeta.
  refine (conj Prefix (conj Cfg (conj Count (conj Size (conj Distinct (conj History (conj Origin _))))))).
  assert (Range : forall z pid, nth_error ids z = Some pid -> 0 <= Z.of_nat z < Zlength actors).
  { intros z pid Nth. rewrite <- Size, Zlength_correct. assert ((z < length ids)%nat) by (apply nth_error_Some; congruence). lia. }
  split.
  - intros z pid Nth. destruct (proj2 (launch_history_index _ _ _ _ History) z pid Nth) as (j & Order & Launched).
    exists j. refine (conj Order (conj Launched _)). intros u U Event.
    exact (bounded_worker_run _ _ _ _ _ _ k ve _ _ _ _ _ _ _ j u _ _ Linked Exec Healthy Prefix
      eq_refl eq_refl Cfg Text (Range z pid Nth) (proj2 Count) Launched ltac:(lia) Event).
  - exists i, child, forked, stop. refine (conj At (conj Time (conj (proj1 Bound) (conj Launch (conj Reap _))))).
    exact (bounded_worker_run _ _ _ _ _ _ k ve _ _ _ _ _ _ _ forked stop _ _ Linked Exec Healthy Prefix
      eq_refl eq_refl Cfg Text (Range i child At) (proj2 Count) Launch ltac:(lia) Reap).
Qed.
