From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionSpawn ProductionWorkerBound ProductionWorkerEntry WorkerClight.
From SemFlow Require ClightLocal ConfigActors ConfigReadPrefix ConfigTask Input MainForkEntry MainForkReturn
  MainReapProducer MainReapReport ProductionComposition ProductionDiagnostics ProgramLink ScalarStore TraceRecordWrite
  WorkerActorResources WorkerDelay WorkerEntry WorkerSpawnResources WritevMemory.

#[local] Existing Instance WorkerDelay.CompSpecs.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
From SemFlow Require Import ProductionInterruptible ProductionWorkerDispatch.

Definition startup_cut points program call run ep b k ve rb cfg reaped actors tasks i child forked stop :=
  exists te jm,
    spawn_registers te rb cfg reaped i /\ worker_snapshot ep b rb cfg actors tasks jm /\
    (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) /\
    worker_fields cfg i (Znth i actors) (m_dry jm) /\
    private_cut program (linux points) run child (S forked) stop
      (at_control child (Some (root_pid call)) ep b (m_dry jm)
        (at_startup_delay (MainForkReturn.worker_cont k ve te) rb cfg i (WorkerActorResources.actor_start (Znth i actors)))).

Theorem interruptible_worker_startup points program call run ep b k ve rb cfg reaped actors tasks i child forked stop :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (forked < stop)%nat ->
  PTree.get MainClight._worker_run ve = None -> cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  bounded_delay (ConfigActors.actor_delay (Znth i actors)) ->
  worker_birth call run ep b k ve rb cfg reaped actors tasks i child forked ->
  startup_cut points program call run ep b k ve rb cfg reaped actors tasks i child forked stop.
Proof.
  intros Link Exec Time Local Cfg Range Count [Delay Work] (_ & Other & Fits & te & jm & Regs & Snapshot & Owned & At).
  destruct (WorkerActorResources.selected_worker_owns_entry_fields jm rb cfg actors i _ Range Count Delay Owned)
    as (rest & OK & Split & Cells).
  pose proof (worker_field_loads jm rb cfg actors i _ OK Cells) as Fields.
  pose proof (worker_startup_path program k ve te rb cfg i (Znth i actors) Link ltac:(lia)) as Path.
  pose proof (fork_to_worker_body program k ve te rb cfg i Link Local (proj1 Regs) (proj1 (proj2 Regs))
    (proj2 (proj2 (proj2 Regs)))) as Entry.
  exists te,jm. refine (conj Regs (conj Snapshot (conj Owned (conj Fields _)))).
  eapply cut_bind; [exact (interruptible_path points program call run (S forked) stop _ _ _ _ _ _ _ (fun _ => True)
    Link Exec Time (fun _ _ _ => I) (control_path_guard _ _ _ _ Entry) At)|].
  intros t Bounds Here. exact (interruptible_path points program call run t stop _ _ _ _ _ _ _ _ Link Exec (proj2 Bounds)
    (worker_fields_refresh _ _ _ _ _ Cfg Fields) Path Here).
Qed.

Theorem history_worker_startup points program call run ep b k ve rb cfg reaped actors tasks start ids t conf records i child :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  PTree.get MainClight._worker_run ve = None -> cfg <> b -> Zlength ids <= Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  launch_history (worker_birth call run ep b k ve rb cfg reaped actors tasks) start ids t -> nth_error ids i = Some child ->
  exists forked, (start <= forked < t)%nat /\ worker_birth call run ep b k ve rb cfg reaped actors tasks (Z.of_nat i) child forked /\
    forall stop, (forked < stop)%nat -> startup_cut points program call run ep b k ve rb cfg reaped actors tasks (Z.of_nat i) child forked stop.
Proof.
  intros Link Exec Local Cfg Count Match History Index.
  destruct (proj2 (launch_history_index _ _ _ _ History) i child Index) as (forked & Time & Birth).
  assert (Range : 0 <= Z.of_nat i < Zlength actors).
  { assert ((i < length ids)%nat) by (apply nth_error_Some; rewrite Index; discriminate).
    rewrite Zlength_correct in Count. lia. }
  exists forked. refine (conj Time (conj Birth _)). intros stop Later.
  exact (interruptible_worker_startup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Later Local Cfg Range (proj2 Count)
    (parsed_delays_in_range _ _ _ _ _ _ Match Range) Birth).
Qed.
