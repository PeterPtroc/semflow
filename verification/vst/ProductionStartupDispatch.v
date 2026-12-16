From Coq Require Import Lia List ZArith.
From VST.veric Require Import juicy_base juicy_mem.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Integers Memory Values.
From SemFlow Require Import ClightControl MainForkEntry MainForkReturn ProcessCore ProductionControl
  ProductionExecution ProductionForkReport ProductionLaunchBoot ProductionSavedReport ProductionSpawn
  ProductionStartupCut ProductionStartupPreservation ProductionWorkerBase ProductionWorkerCut
  ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerFailure ProductionWorkerRole
  ProductionWorkerStartup.
From SemFlow Require ConfigActors ConfigReadPrefix Input MainChildEntry MainIpcReturn ProductionDiagnostics
  ProductionMainRead ProgramLink WorkerActorResources.
Import ListNotations.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.

(* Both continuations use the same refreshed memory for the actor fields,
   report arguments and the control that the scheduler can resume. *)
Definition dispatch_resources program call run eb eo b k ve rb cfg reaped actors tasks i child t :=
  let ep := Vptr eb eo in let a := Znth i actors in let parent := Some (root_pid call) in
  exists te ready, let cont := worker_cont k ve te in
    spawn_registers te rb cfg reaped i /\ worker_snapshot ep b rb cfg actors tasks ready /\
    worker_fields cfg i a (m_dry ready) /\ report_context program call run eb eo b cfg i (m_dry ready) /\
    ((synced_control child parent ep b ready (Returnstate (Vint Int.mone) cont) (at_state run t) /\
      exists err, Mem.loadv Mint32 (m_dry ready) ep = Some (Vint err)) \/
     synced_control child parent ep b ready (at_role_call cont rb cfg i (start a) child (role a)) (at_state run t)).

Lemma sync_dispatch program call run eb eo b rb cfg actors tasks i child t jm c :
  let ep := Vptr eb eo in let parent := Some (root_pid call) in
  0 <= i < Zlength actors -> Zlength actors <= 32 -> ConfigActors.valid_actor (Znth i actors) ->
  0 <= start (Znth i actors) <= 3000 -> saved_report program call run b child (at_state run t) ->
  worker_snapshot ep b rb cfg actors tasks jm -> memory_parametric c ->
  at_control child parent ep b (m_dry jm) c (at_state run t) ->
  exists ready, worker_snapshot ep b rb cfg actors tasks ready /\
    worker_fields cfg i (Znth i actors) (m_dry ready) /\ report_context program call run eb eo b cfg i (m_dry ready) /\
    synced_control child parent ep b ready c (at_state run t) /\
    Mem.loadv Mint32 (m_dry ready) ep = Mem.loadv Mint32 (m_dry jm) ep.
Proof.
  intros ep parent Range Count Valid Delay Saved Snap Param At.
  destruct (worker_snapshot_sync _ _ _ _ _ _ _ _ _ _ _ Snap At) as (ready & New & Sync & Load).
  exists ready. split; [exact New|]. split.
  - exact (worker_snapshot_fields _ _ _ _ _ _ _ i New Range Count Delay).
  - split; [|exact (conj Sync Load)].
    exact (saved_worker_context _ _ _ _ _ _ _ _ _ _ _ _ _ _ c _ Saved New Range Count Valid Param (proj1 Sync)).
Qed.

Theorem startup_dispatch_resources points program call run eb eo b k ve rb cfg reaped actors tasks i child forked stop :
  let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 -> ConfigActors.valid_actor (Znth i actors) ->
  0 <= start (Znth i actors) <= 3000 -> saved_report program call run b child (at_state run (S forked)) ->
  startup_cut points program call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  reporting_cut program (linux points) call run b child (S forked) stop
    (dispatch_resources program call run eb eo b k ve rb cfg reaped actors tasks i child).
Proof.
  intros ep Link Exec Cfg Range Count Valid Delay Saved Start.
  eapply protect_worker_cut; [exact Link|exact Exec|exact Saved|
    exact (worker_startup_choice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Cfg Range Count Delay Start)| |].
  - intros t (te & jm & _ & _ & [[Here _]|Here]); exact (control_running _ _ _ _ _ _ _ Here).
  - intros t Report (te & jm & Regs & Snap & [[Failed Error]|Role]).
    + destruct (sync_dispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Returnstate (Vint Int.mone) (worker_cont k ve te))
        Range Count Valid Delay Report Snap ltac:(intro;split;reflexivity) Failed)
        as (ready & New & Fields & Context & Here & Load).
      exists te,ready. refine (conj Regs (conj New (conj Fields (conj Context (or_introl (conj Here _)))))).
      rewrite Load. exact Error.
    + destruct (sync_dispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (at_role_call (worker_cont k ve te) rb cfg i (start (Znth i actors)) child (role (Znth i actors)))
        Range Count Valid Delay Report Snap ltac:(intro;split;reflexivity) Role)
        as (ready & New & Fields & Context & Here & _).
      exists te,ready. exact (conj Regs (conj New (conj Fields (conj Context (or_intror Here))))).
Qed.

(* The same witnesses are available in the partial and complete spawn
   outcomes. The report at birth is derived from the actual fork event. *)
Theorem launch_startup_resources points program call run eb eo b le regs sid children producers status rb cfg reaped
    actors tasks first ids t conf records i child :
  let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid in
  let cont := Kseq reap_tail k in
  let ve := MainChildEntry.child_env children producers status in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> failure_seen run ->
  cfg <> b -> Zlength ids <= Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  fork_report program call run first ep b k children producers status ->
  launch_history (worker_birth call run ep b cont ve rb cfg reaped actors tasks) first ids t ->
  launch_projection run (root_pid call) first t t ids -> nth_error ids i = Some child ->
  exists forked, (first <= forked < t)%nat /\ worker_birth call run ep b cont ve rb cfg reaped actors tasks (Z.of_nat i) child forked /\
    forall stop, (forked < stop)%nat -> reporting_cut program (linux points) call run b child (S forked) stop
      (dispatch_resources program call run eb eo b cont ve rb cfg reaped actors tasks (Z.of_nat i) child).
Proof.
  intros k cont ve ep Link Exec Failed Cfg Counts Parsed Reports History Projection Index.
  destruct (history_worker_startup points program call run ep b cont ve _ _ _ _ _ _ _ _ _ _ _ _
    Link Exec eq_refl Cfg Counts Parsed History Index) as (forked & Time & Born & Cut).
  destruct (initial_report _ _ _ _ _ _ _ _ _ _ _ _ _ Failed Reports) as (Live & Saved).
  pose proof (launch_report _ _ _ _ _ _ _ _ _ _ _ Link Exec Projection Time Live Saved (proj1 Born)) as Report.
  assert (Range : 0 <= Z.of_nat i < Zlength actors).
  { assert ((i < length ids)%nat) by (apply nth_error_Some; rewrite Index;discriminate).
    rewrite Zlength_correct in Counts. lia. }
  destruct (parsed_delays_in_range _ _ _ _ _ _ Parsed Range) as [Delay _].
  destruct Parsed as (Tokens & Listed & _ & Order & _).
  destruct (ConfigReadPrefix.configuration_bounds _ _ _ Tokens) as [Bounds _].
  destruct (ConfigReadPrefix.ordered_actors_fit _ _ Bounds Listed Order) as [_ Valid].
  exists forked. refine (conj Time (conj Born _)). intros stop Later.
  eapply startup_dispatch_resources; [exact Link|exact Exec|exact Cfg|exact Range|exact (proj2 Counts)|
    now apply Forall_Znth|exact Delay|exact Report|exact (Cut _ Later)].
Qed.
