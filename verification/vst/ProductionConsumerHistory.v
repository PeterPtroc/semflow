From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ClightControl MainClight ProcessCore ProcessSleep ProductionConsumerLoop ProductionConsumerRecord
  ProductionConsumerStart ProductionControl ProductionExecution ProductionMutexEntry ProductionParent ProductionProducerLoop
  ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSleepSchedule ProductionSpawn ProductionWorkerBound
  ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerExit ProductionWorkerRole ProductionWorkerStartup SysV.
From SemFlow Require ClightLocal ConfigActors ConfigDelayRefinement ConfigOwned ConfigReadPrefix ConfigTask Input MainForkReturn
  Observation ProductionComposition ProductionDiagnostics ProductionProgress ProgramLink WorkerActorResources WorkerDelay.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation start := WorkerActorResources.actor_start.
Local Notation key := ConfigActors.actor_key.
Local Notation worker := MainForkReturn.worker_cont.

Theorem consumer_done_path ge k rb cfg i ms pid : is_call_cont k ->
  control_path ge (Returnstate (Vint Int.zero) (role_cont k rb cfg i ms pid false)) (Returnstate (Vint Int.zero) k).
Proof.
  intro Call. cbn [role_cont]. next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); eapply eval_Ecast with (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.zero) (v' := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss|reflexivity|reflexivity]).
  assert (Caller : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  rewrite Caller. apply rt1n_refl.
Qed.

Definition finished_consumer call run ep records a child forked stop row :=
  let d := Input.effective_delay records (key a) in
  exists sid lock request unlock n finish exit history,
    (forked < lock < request)%nat /\ (request < unlock < n)%nat /\ (n <= finish)%nat /\ (finish <= exit < stop)%nat /\
    batch_event run lock child sid lock_batch Committed /\ batch_event run unlock child sid unlock_batch Committed /\
    successful_exit run child (Some (root_pid call)) ep exit /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) /\
    consumer_steps run child sid row a request n finish history /\
    Observation.consumer_history (key a) (Z.pos child) d (run_time run forked + Observation.nanos (Input.startup_ms d))
      (history ++ producer_end run child a exit stop).

Definition consumer_post (meter : nat -> nat) (fee : nat) call run ep records a child forked stop row :=
  let d := Input.effective_delay records (key a) in
  exists sid lock request unlock n finish exit history,
    (forked < lock < request)%nat /\ (request < unlock < n)%nat /\ (n <= finish)%nat /\ (finish <= exit < stop)%nat /\
    batch_event run lock child sid lock_batch Committed /\ batch_event run unlock child sid unlock_batch Committed /\
    meter exit = (meter (S forked) + fee * queue_points history)%nat /\
    successful_exit run child (Some (root_pid call)) ep exit /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) /\
    consumer_steps run child sid row a request n finish history /\
    Observation.consumer_history (key a) (Z.pos child) d (run_time run forked + Observation.nanos (Input.startup_ms d))
      (history ++ producer_end run child a exit stop).

Definition consumer_shared call run ep b k ve rb cfg reaped actors tasks i child stop conf :=
  let a := Znth i actors in let parent := Some (root_pid call) in
  forall te x, spawn_registers te rb cfg reaped i -> x <> b ->
    request_invariant run stop child parent ep b (worker k ve te) rb cfg i actors tasks x /\
    forall sid, get_segment run stop child parent ep b (role_cont (worker k ve te) rb cfg i (start a) child false)
      rb cfg i a x actors tasks sid (consumer_row run child b cfg i a tasks conf).

Definition consumer_dispatch (meter : nat -> nat) fee call run ep b k ve rb cfg reaped actors tasks i child forked stop (row : nat -> Observation.Milestone -> Prop) :=
  let a := Znth i actors in let parent := Some (root_pid call) in
  forall te dispatch base, let cont := worker k ve te in let body := role_cont cont rb cfg i (start a) child false in
    (forked < dispatch < stop)%nat -> no_commit run child (S forked) dispatch -> spawn_registers te rb cfg reaped i -> worker_snapshot ep b rb cfg actors tasks base ->
    at_control child parent ep b (m_dry base) (at_role_call cont rb cfg i (start a) child false) (at_state run dispatch) ->
    exists x sid lock request unlock n released regs, (dispatch < lock < request)%nat /\
      (request < unlock < n)%nat /\ (n < stop)%nat /\ batch_event run lock child sid lock_batch Committed /\
      row request Observation.RequestGet /\
      batch_event run unlock child sid unlock_batch Committed /\
      consumer_at run child parent ep b body rb cfg i a x actors tasks sid n released regs /\
      meter n = meter (S forked) /\ get_segment_from meter fee run forked stop child parent ep b body rb cfg i a x actors tasks sid row.

Theorem dispatched_consumer_history (meter : nat -> nat) fee points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records row :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get __exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> role (Znth i actors) = false ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  (forall j u, (j <= u)%nat -> no_commit run child j u -> meter u = meter j) ->
  consumer_dispatch meter fee call run ep b k ve rb cfg reaped actors tasks i child forked stop row ->
  consumer_post meter fee call run ep records (Znth i actors) child forked stop row.
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Consumer Launch Before Reap Stable Shared.
  pose proof (parsed_delays_in_range _ _ _ _ _ _ Prefix Index) as Delay.
  pose proof (reaped_worker_enters_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Symbol Cfg Text Index Size Delay Launch Before Reap) as Body.
  pose proof (reaped_worker_calls_delay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Cfg Index Size Delay Body Reap) as Startup.
  destruct (reaped_worker_calls_role _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy
    Cfg Index Size Delay Startup Reap) as (te & before & after & sleep & done & identity & dispatch & Times & Later & Limit &
      Regs & _ & _ & Budget & Saved & _ & _ & Quiet & _ & At).
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End. rewrite Consumer in At.
  set (a := Znth i actors) in *. set (parent := Some (root_pid call)) in *. set (cont := worker k ve te) in *.
  destruct (Shared te dispatch after ltac:(lia) Quiet Regs Saved At)
    as (x & sid & lock & request & unlock & n & released & regs & Lock & Unlock & N & Acquired & Row & Released & Head & Initial & Segment).
  destruct (consumer_loop_from meter fee _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Segment request n released regs ltac:(lia) ltac:(lia) Row Head)
    as (finish & dry & history & F & Returned & Steps & Total).
  destruct (bounded_private_path _ _ _ _ finish stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (consumer_done_path _ cont rb cfg i (start a) child I) Returned) as (u & U & Tail & Done).
  destruct (bounded_worker_exit _ _ _ _ u stop _ _ _ _ _ k ve te Linked Exec Healthy ltac:(lia) End Free Done)
    as (exit & Time & No & Exit).
  exists sid, lock, request, unlock, n, finish, exit, history. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  refine (conj Acquired (conj Released (conj _ (conj Exit (conj Reap (conj Steps _)))))).
  { rewrite (Stable u exit ltac:(lia) ltac:(intros j batch J; apply No; lia)),
      (Stable finish u ltac:(lia) (quiet_private _ _ _ _ Tail)), Total, Initial. reflexivity. }
  destruct Prefix as (_ & _ & Delays & _). unfold ConfigDelayRefinement.current_delays in Delays.
  pose proof ((proj1 (Forall_forall _ _) Delays) _ (Znth_In _ _ Index)) as Eq. fold a in Eq. rewrite <- Eq.
  eapply consumer_steps_history; [exact Exec|exact Steps|].
  pose proof (ProductionProgress.execution_clock_monotone _ _ _ _ forked sleep Exec ltac:(lia)).
  pose proof (ProductionProgress.execution_clock_monotone _ _ _ _ done request Exec ltac:(lia)).
  unfold Observation.nanos, WorkerDelay.ns_ms, run_time, start in *. lia.
Qed.

Theorem launched_consumer_history points program call run ep b k ve rb cfg reaped actors tasks i child forked stop conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  PTree.get _worker_run ve = None -> PTree.get __exit ve = None -> cfg <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> role (Znth i actors) = false ->
  worker_launch call run ep b k ve rb cfg reaped actors tasks i child forked -> (forked < stop)%nat ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))) ->
  consumer_shared call run ep b k ve rb cfg reaped actors tasks i child stop conf ->
  finished_consumer call run ep records (Znth i actors) child forked stop (consumer_row run child b cfg i (Znth i actors) tasks conf).
Proof.
  intros Linked Exec Healthy Prefix Symbol Free Cfg Text Index Size Consumer Launch Before Reap Shared.
  assert (Post : consumer_post (fun _ => 0%nat) 0%nat call run ep records (Znth i actors) child forked stop
      (consumer_row run child b cfg i (Znth i actors) tasks conf)).
  2: { destruct Post as (sid & lock & request & unlock & n & finish & exit & h & L & R & N & E & A & B & _ & Rest).
       exists sid,lock,request,unlock,n,finish,exit,h. exact (conj L (conj R (conj N (conj E (conj A (conj B Rest)))))). }
  eapply dispatched_consumer_history; [exact Linked|exact Exec|exact Healthy|exact Prefix|exact Symbol|exact Free|
    exact Cfg|exact Text|exact Index|exact Size|exact Consumer|exact Launch|exact Before|exact Reap|intros; reflexivity|].
  cbv beta iota zeta delta [consumer_dispatch]. intros te dispatch base Time _ Regs Saved At.
  set (a := Znth i actors) in *. set (parent := Some (root_pid call)) in *. set (cont := worker k ve te) in *.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  destruct (bounded_role_entry _ _ _ _ dispatch stop _ _ _ _ _ cont rb cfg i (start a) false _ _
    Linked Exec Healthy ltac:(lia) End Saved At) as (j & [x|] & stack & J & Bound & _ & Kind & _ & Snapshot & Entry).
  2: discriminate Kind.
  destruct Kind as (_ & Slot). destruct (Shared te x Regs Slot) as (Guard & Segment).
  pose proof (role_field_loads _ _ _ _ _ _ _ _ i Snapshot Index Size) as Fields.
  destruct (bounded_guarded_path _ _ _ _ (S j) stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (role_fields_refresh _ _ _ _ _ Cfg Fields) (consumer_request_path _ cont rb cfg i a child x Linked) Entry)
    as (t & T & Log).
  destruct (bounded_consumer_start _ _ _ _ t stop child parent ep b stack cont rb cfg i x actors tasks conf
    Linked Exec Healthy ltac:(lia) End Slot Index Size Guard Snapshot Log)
    as (sid & lock & request & unlock & n & released & regs & Lock & Unlock & N & Acquired & Row & Released & Head).
  exists x,sid,lock,request,unlock,n,released,regs. split; [lia|].
  refine (conj Unlock (conj N (conj Acquired (conj Row (conj Released (conj Head _)))))).
  split; [reflexivity|]. intros u m env Range. exact (Segment sid u m env (proj2 Range)).
Qed.
