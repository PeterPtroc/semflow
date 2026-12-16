From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionInitialPool ProductionMutexInterval
  ProductionMutexPool ProductionParent ProductionSpawn ProductionWorkerRun.
From SemFlow Require ConfigReadPrefix Input ProductionComposition ProductionDiagnostics ProgramLink.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition worker_contract program call run start ep b cfg conf tasks child stop :=
  client_interval program b run start stop /\
  entry_pool run start stop child (Some (root_pid call)) ep b cfg conf tasks.

(* The parent and all workers share a single initial queue and launch
   history. A successful wait consumes only its own prefix of the run. *)
Theorem fair_pool_runs points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists start finish ep b k ve rb cfg reaped actors tasks ids sid,
    let launch := worker_launch call run ep b k ve rb cfg reaped actors tasks in
    let complete := finished_worker call run ep b cfg actors tasks conf records in
    let reaped_at := fun child t => action_at run t =
      Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) in
    initial_pool conf records tasks (at_state run start) b sid /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ 4 <= Zlength actors <= 32 /\ Zlength ids = Zlength actors /\ NoDup ids /\
    launch_history launch start ids finish /\
    (forall i child, nth_error ids i = Some child ->
      exists forked, (start <= forked < finish)%nat /\ launch (Z.of_nat i) child forked /\
        forall stop, (finish <= stop)%nat -> reaped_at child stop ->
          worker_contract program call run start ep b cfg conf tasks child stop ->
          complete (Z.of_nat i) child forked stop) /\
    exists i child forked stop, nth_error ids i = Some child /\ (start <= forked < finish)%nat /\ (finish <= stop)%nat /\
      launch (Z.of_nat i) child forked /\ reaped_at child stop /\
      (worker_contract program call run start ep b cfg conf tasks child stop -> complete (Z.of_nat i) child forked stop).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_worker_runs _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (start & finish & ep & b & k & ve & rb & cfg & reaped & actors & tasks & ids & sid & Prefix & Cfg & Count &
        Size & Unique & History & Origin & All & i & child & forked & stop & At & Range & Bound & Launch & Reap & End).
  pose proof (origin_initial_pool _ _ _ tasks _ _ _ Valid Origin) as Initial.
  exists start, finish, ep, b, k, ve, rb, cfg, reaped, actors, tasks, ids, sid. cbn zeta.
  refine (conj Initial (conj Prefix (conj Cfg (conj Count (conj Size (conj Unique (conj History _))))))).
  destruct Initial as (Attached & Sem & Lock & _). split.
  - intros z pid Nth. destruct (All _ _ Nth) as (t & Time & Started & Return).
    exists t. refine (conj Time (conj Started _)). intros u Later Event (Client & Entries).
    apply (Return u Later Event). eapply entry_locked_pool; [exact Linked|exact Exec| |exact Entries].
    exact (conj Attached (conj Lock Client)).
  - exists i, child, forked, stop. refine (conj At (conj Range (conj Bound (conj Launch (conj Reap _))))).
    intros (Client & Entries). apply End. eapply entry_locked_pool; [exact Linked|exact Exec| |exact Entries].
    exact (conj Attached (conj Lock Client)).
Qed.
