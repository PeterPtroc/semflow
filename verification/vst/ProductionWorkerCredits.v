From SemFlow Require Import ProductionTransferCount.
From SemFlow Require Import ProductionMutation ProductionProducerHistory ProductionConsumerHistory ProductionProducerRecord ProductionConsumerRecord.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionConsumerCredits ProductionExecution ProductionHeldConsumer ProductionHeldProducer ProductionProducerCredits
  ProductionPublicScan ProductionSpawn ProductionWorkerRun.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainClight ProductionComposition
  ProductionDiagnostics ProgramLink WorkerActorResources WorkerClight.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* A reap can cut across another process's critical section. Its release
   need not have occurred when the child under consideration was reaped. *)
Lemma owner_prefix program run b cfg sid conf records tasks start last plan stop :
  owner_path program run b cfg sid conf records tasks start last plan -> (stop <= last)%nat ->
  owner_path program run b cfg sid conf records tasks start stop plan.
Proof.
  intros Path Bound first pid ac na nb live i q paid Range Acquire Event Steps Free Public Rep Book.
  destruct (Path first pid ac na nb live i q paid ltac:(lia) Acquire Event Steps Free Public Rep Book)
    as [Quiet|(t & rel & xa & xb & out & index & next & T & Member & Release & Section & More)].
  - left. intros j p op B. apply Quiet. lia.
  - destruct (Nat.lt_ge_cases t stop) as [Done|Later].
    + right. exists t,rel,xa,xb,out,index,next. exact (conj Done (conj Member (conj Release (conj Section More)))).
    + left. intros j p op B. apply (proj1 (proj2 Section)). lia.
Qed.

Lemma scan_prefix program run b cfg sid conf records tasks start last stock stop :
  accounted_interval program run b cfg sid conf records tasks start last stock -> (stop <= last)%nat ->
  accounted_interval program run b cfg sid conf records tasks start stop stock.
Proof.
  intros (Initial & Interval & Seed & Idle & Owner) Bound. refine (conj Initial (conj _ (conj Seed (conj _ _)))).
  - eapply ProductionHeldEntry.public_slice; [exact Interval|lia|lia].
  - intros t Range. apply Idle. lia.
  - intros t first pid ac na nb live i Limit. apply Owner. lia.
Qed.

Definition scanned_finish call run ep b cfg actors tasks conf records i child forked stop :=
  let a := Znth i actors in let locate := located_row run child b conf tasks records forked in
  if WorkerActorResources.actor_is_producer a then
    producer_post (fun t => transfers run child t = (transfers run child (S forked) + length (plan_for records a))%nat)
      call run ep records a child forked stop (locate (producer_row run child b cfg i tasks conf))
  else consumer_post (transfers run child) 1%nat call run ep records a child forked stop (locate (consumer_row run child b cfg i a tasks conf)).

Theorem scanned_worker points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records
    start last sid plan :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get WorkerClight._worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (start <= forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  (stop <= last)%nat -> accounted_interval program run b cfg sid conf records tasks start last (balances run start plan) ->
  owner_path program run b cfg sid conf records tasks start last plan -> In child (participants plan) ->
  balance run start plan child (S forked) = worker_grant records (ConfigActors.actor_key (Znth i actors)) ->
  scanned_finish call run ep b cfg actors tasks conf records i child forked stop.
Proof.
  intros Linked Exec Healthy Valid Prefix Symbol Free Cfg Text Index Size Launch Time Reap Bound Scan Owners Member Initial.
  pose proof (scan_prefix _ _ _ _ _ _ _ _ _ _ _ _ Scan Bound) as LocalScan.
  unfold scanned_finish. unfold worker_grant in Initial.
  destruct (WorkerActorResources.actor_is_producer (Znth i actors)) eqn:Role.
  - eapply held_producer_run with (origin := start) (plan := plan);
      [exact Linked|exact Exec|exact Healthy|exact Valid|exact Prefix|exact Symbol|exact Free|
       exact Cfg|exact Text|exact Index|exact Size|exact Role|exact Launch|lia|exact Reap|lia| |].
    + unfold WorkerActorResources.actor_is_producer in Role.
      destruct (Input.role (ConfigActors.actor_key (Znth i actors))); [exact Initial|discriminate Role].
    + intros _ te _. eapply scanned_producer; [exact Linked|exact Exec|exact LocalScan|lia|exact Member].
  - eapply held_consumer_run; [exact Linked|exact Exec|exact Healthy|exact Valid|exact Prefix|exact Symbol|exact Free|
      exact Cfg|exact Text|exact Index|exact Size|exact Role|exact Launch|lia|exact Reap|].
    eapply scanned_consumer; [exact Linked|exact Exec|exact LocalScan|now apply (owner_prefix _ _ _ _ _ _ _ _ _ _ _ _ Owners)|
      lia|exact Member|]. unfold WorkerActorResources.actor_is_producer in Role.
    destruct (Input.role (ConfigActors.actor_key (Znth i actors))); [discriminate Role|exact Initial].
Qed.
