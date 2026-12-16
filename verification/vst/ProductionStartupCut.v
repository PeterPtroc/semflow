From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionDelay ProductionDelayStack
  ProductionExecution ProductionParent ProductionReap ProductionSleepSchedule ProductionSpawn ProductionStartupFrame
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerRole.
From SemFlow Require ConfigActors ConfigReadPrefix ConfigTask Input MainForkReturn ProductionComposition
  ProductionDiagnostics ProgramLink WorkerActorResources WorkerDelay WritevMemory.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.
From SemFlow Require Import ClightControl ProductionDelayCut ProductionDelayLoopCut ProductionDelayReply
  ProductionInterruptible ProductionWorkerCut ProductionWorkerIdentity ProductionWorkerInterval ProductionWorkerStartup.
From SemFlow Require ClightLocal.

Lemma startup_failure_path ge k rb cfg i ms : control_path ge
  (Returnstate (Vint Int.mone) (startup_cont k rb cfg i ms)) (Returnstate (Vint Int.mone) (call_cont k)).
Proof.
  unfold startup_cont. next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone);
      [apply eval_Etempvar, Maps.PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
  next_control ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.mone);
    [eapply eval_Eunop; [constructor|reflexivity]|reflexivity|reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem interruptible_snapshot_delay points program call run n stop pid parent ep b rb cfg actors tasks jm k ms :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  0 <= ms <= 3000 -> worker_snapshot ep b rb cfg actors tasks jm ->
  at_control pid parent ep b (m_dry jm) (delay_call k ms) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => exists after (failed : bool),
    worker_snapshot ep b rb cfg actors tasks after /\ at_control pid parent ep b (m_dry after)
      (Returnstate (if failed then Vint Int.mone else Vint Int.zero) (call_cont k)) (at_state run t) /\
    (failed = true -> exists err, Mem.loadv Mint32 (m_dry after) ep = Some (Vint err))).
Proof.
  intros Link Exec Time Range [Valid (eb & eo & sid & conf & producers & status & children & cells &
    -> & Errno & Align & Table & Cfg & Private & Owned)] At.
  pose proof (spawn_frame_outside children cells cfg (Zlength actors) b _ Table Cfg Private) as Outside.
  unfold spawn_private in Owned, Outside. rewrite expose_errno in Owned, Outside.
  eapply worker_bind; [exact (interruptible_delay_ms _ _ _ _ _ _ _ _ _ _ _ _ k ms _ Link Exec Time Valid Range Errno Outside Owned At)|].
  intros t Bounds (after & failed & Live & Frame & Return & Error). apply worker_now; [lia|].
  exists after,failed. split; [split; [exact Live|]|exact (conj Return Error)].
  exists eb, eo, sid, conf, producers, status, children, cells.
  rewrite <- expose_errno in Frame. exact (conj eq_refl (conj Errno (conj Align (conj Table (conj Cfg (conj Private Frame)))))).
Qed.

Definition dispatch_result call run ep b k ve rb cfg reaped actors tasks i child t :=
  exists te after, let a := Znth i actors in let cont := MainForkReturn.worker_cont k ve te in
    spawn_registers te rb cfg reaped i /\ worker_snapshot ep b rb cfg actors tasks after /\
    ((at_control child (Some (root_pid call)) ep b (m_dry after) (Returnstate (Vint Int.mone) cont) (at_state run t) /\
      exists err, Mem.loadv Mint32 (m_dry after) ep = Some (Vint err)) \/
     at_control child (Some (root_pid call)) ep b (m_dry after) (at_role_call cont rb cfg i (start a) child (role a)) (at_state run t)).

Theorem worker_startup_choice points program call run ep b k ve rb cfg reaped actors tasks i child forked stop :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 -> 0 <= start (Znth i actors) <= 3000 ->
  startup_cut points program call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  worker_cut program (linux points) run child (S forked) stop (dispatch_result call run ep b k ve rb cfg reaped actors tasks i child).
Proof.
  intros Link Exec Cfg Range Count Delay (te & jm & Regs & Snapshot & Owned & Fields & Cut).
  set (cont := MainForkReturn.worker_cont k ve te). set (a := Znth i actors).
  eapply worker_bind; [exact (worker_private _ _ _ _ _ _ _ Cut)|]. intros t Bounds Here.
  eapply worker_bind; [exact (interruptible_snapshot_delay _ _ _ _ _ _ child _ _ _ _ _ _ _ _ (startup_cont cont rb cfg i (start a))
    (start a) Link Exec (proj2 Bounds) Delay Snapshot Here)|].
  intros u Time (after & [|] & New & Return & Error).
  - eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Time)
      (startup_failure_path _ cont rb cfg i (start a)) Return)|].
    intros v End Failed. apply worker_now; [lia|]. exists te, after. exact (conj Regs (conj New (or_introl (conj Failed (Error eq_refl))))).
  - eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Time)
      (startup_success_getpid _ cont rb cfg i (start a) Link) Return)|].
    intros v Later Request.
    eapply worker_bind; [exact (interruptible_identity _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Later)
      (getpid_reply _ _ _ _ _) Request)|].
    intros w Reply Identity.
    pose proof (worker_snapshot_fields _ _ _ _ _ _ _ i New Range Count Delay) as Current.
    eapply worker_bind; [apply worker_private; exact (interruptible_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Reply)
      (worker_fields_refresh _ _ _ _ _ Cfg Current) (worker_role_path _ cont rb cfg i a child Link) Identity)|].
    intros x End Role. apply worker_now; [lia|]. exists te,after. exact (conj Regs (conj New (or_intror Role))).
Qed.
