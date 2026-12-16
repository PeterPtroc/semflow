From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore MainClight MainForkEntry MainForkReturn ProductionControl ProductionExecution
  ProductionSpawn ProductionStartupCut ProductionWorkerInterval ProductionWorkerFailure ProductionWorkerBase
  ProductionWorkerCut ProductionWorkerEntry ProductionWorkerRole ProductionSavedReport ProductionExitCut.
From SemFlow Require ConfigActors ConfigReadPrefix Input MainChildEntry ProductionDiagnostics ProgramLink WorkerActorResources.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.

Lemma bind_worker_interval program ext run pid n stop P Q :
  worker_cut program ext run pid n stop P ->
  (forall t, (n <= t <= stop)%nat -> worker_interval program ext run pid n t -> P t ->
    worker_cut program ext run pid t stop Q) ->
  worker_cut program ext run pid n stop Q.
Proof.
  intros (t & Range & Trace & Result) Next.
  eapply worker_bind with (P:=fun u => worker_interval program ext run pid n u /\ P u); [|intros u H [T X];exact (Next u H T X)].
  exists t. split; [exact Range|]. split; [exact Trace|]. intuition.
Qed.

Definition boot_result program call run ep b k ve rb cfg reaped actors tasks i child t :=
  exited_at run child Int.one t \/
  (saved_report program call run b child (at_state run t) /\ exists te after,
    spawn_registers te rb cfg reaped i /\ worker_snapshot ep b rb cfg actors tasks after /\
    at_control child (Some (root_pid call)) ep b (m_dry after)
      (at_role_call (worker_cont k ve te) rb cfg i (start (Znth i actors)) child (role (Znth i actors))) (at_state run t)).

Theorem boot_worker points program call run eb eo b k children producers status rb cfg reaped actors tasks i child forked stop :
  let ve := MainChildEntry.child_env children producers status in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  cfg <> b -> eb <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigActors.valid_actor (Znth i actors) -> 0 <= start (Znth i actors) <= 3000 ->
  saved_report program call run b child (at_state run (S forked)) ->
  startup_cut points program call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  worker_cut program (linux points) run child (S forked) stop
    (boot_result program call run ep b k ve rb cfg reaped actors tasks i child).
Proof.
  intros ve ep Link Exec Cfg Err Range Count Valid Delay Saved Start.
  eapply bind_worker_interval; [exact (worker_startup_choice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Link Exec Cfg Range Count Delay Start)|].
  intros t Time Trace (te & after & Regs & Snap & [(Failed & reason & Load)|Role]).
  - pose proof (worker_report_interval _ _ _ _ _ _ _ _ Link Exec (proj1 Time) Trace Saved
      (control_running _ _ _ _ _ _ _ Failed)) as Report.
    pose proof (saved_worker_context _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Returnstate (Vint Int.mone) (worker_cont k ve te)) _ Report Snap Range Count Valid
      ltac:(intro;split;reflexivity) Failed) as Context.
    destruct Regs as (_ & Config & _ & Index).
    eapply worker_bind; [exact (failed_worker_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reason cfg i
      Link Exec (proj2 Time) ltac:(lia) Config Index Err (proj1 Snap) Load Context Failed)|].
    intros u Bounds Exit. apply worker_now; [lia|]. now left.
  - apply worker_now; [lia|]. right. split.
    + exact (worker_report_interval _ _ _ _ _ _ _ _ Link Exec (proj1 Time) Trace Saved (control_running _ _ _ _ _ _ _ Role)).
    + exists te,after. exact (conj Regs (conj Snap Role)).
Qed.

Theorem history_worker_boot points program call run eb eo b k children producers status rb cfg reaped actors tasks
    first ids t conf records i child :
  let ve := MainChildEntry.child_env children producers status in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  cfg <> b -> eb <> b -> Zlength ids <= Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  launch_history (worker_birth call run ep b k ve rb cfg reaped actors tasks) first ids t -> nth_error ids i = Some child ->
  exists forked, (first <= forked < t)%nat /\ worker_birth call run ep b k ve rb cfg reaped actors tasks (Z.of_nat i) child forked /\
    (saved_report program call run b child (at_state run (S forked)) ->
     forall stop, (forked < stop)%nat -> worker_cut program (linux points) run child (S forked) stop
      (boot_result program call run ep b k ve rb cfg reaped actors tasks (Z.of_nat i) child)).
Proof.
  intros ve ep Link Exec Cfg Err Count Match History Index.
  destruct (history_worker_startup points program call run ep b k ve _ _ _ _ _ _ _ _ _ _ _ _ Link Exec eq_refl Cfg Count Match History Index)
    as (forked & Time & Birth & Cut).
  exists forked. refine (conj Time (conj Birth _)). intros Saved stop Later.
  assert (Range : 0 <= Z.of_nat i < Zlength actors).
  { assert ((i < length ids)%nat) by (apply nth_error_Some; rewrite Index;discriminate).
    rewrite Zlength_correct in Count. lia. }
  destruct (parsed_delays_in_range _ _ _ _ _ _ Match Range) as [Delay _].
  destruct Match as (Tokens & Listed & _ & Order & _).
  destruct (ConfigReadPrefix.configuration_bounds _ _ _ Tokens) as [Bounds _].
  destruct (ConfigReadPrefix.ordered_actors_fit _ _ Bounds Listed Order) as [_ Valid].
  exact (boot_worker points program call run eb eo b k children producers status rb cfg reaped actors tasks _ _ _ _ Link Exec Cfg Err Range (proj2 Count)
    ltac:(now apply Forall_Znth) Delay Saved (Cut _ Later)).
Qed.
