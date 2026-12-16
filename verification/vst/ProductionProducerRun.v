From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionProducerHistory ProductionProducerRecord
  ProductionProducerSegment ProductionPutReturn ProductionSpawn ProductionTaskLoads ProductionWorkerBound WorkerClight.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainClight ProductionComposition
  ProductionDiagnostics ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The loop only needs the locked pool at an actual guard or put entry.
   In particular the empty plan never requires a shared critical section. *)
Theorem bounded_producer_run points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get MainClight.__exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> WorkerActorResources.actor_is_producer (Znth i actors) = true ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  (plan_for records (Znth i actors) <> [] ->
    producer_guard_invariant run stop child (Some (root_pid call)) ep b rb cfg i actors tasks conf records /\
    producer_buffer_invariant run stop child (Some (root_pid call)) ep b rb cfg i actors tasks conf records) ->
  finished_producer call run ep records (Znth i actors) child forked stop (producer_row run child b cfg i tasks conf).
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Producer Launch Before Reap Shared.
  eapply shared_calls_producer_history; [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|exact Cfg|
    exact Text|exact Index|exact Size|exact Producer|exact Launch|exact Before|exact Reap|].
  intros Nonempty. destruct (Shared Nonempty) as (Guard & Buffer).
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  assert (Tasks : Zlength tasks <= 100).
  { destruct (assignment_bounds _ _ _ _ _ Prefix) as (Limit & _ & Match).
    apply (f_equal (@Zlength val)) in Match. rewrite !Zlength_map in Match. lia. }
  split; [eapply bounded_producer_record|eapply bounded_producer_buffer]; eassumption.
Qed.
