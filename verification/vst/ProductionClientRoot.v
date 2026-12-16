From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps.
From SemFlow Require Import MainReapTable ProcessCore ProcessSleep ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionClientFrame ProductionClientInduction ProductionClientMemory ProductionClientPrefix ProductionCollectLoop
  ProductionCollectResume ProductionCollectStart ProductionExecution ProductionPrivateReply ProductionRootActions
  ProductionRootSpan ProductionWriteSites
  ProductionFairClose ProductionFairCollection ProductionFairEvent ProductionGetLabels ProductionLifetime
  ProductionMutexSchedule ProductionPrivateSchedule ProductionMutexInterval ProductionOwnerInduction ProductionParentAdmission ProductionParentFrame ProductionParentHistory
  ProductionParentOwners ProductionParentPrefix ProductionPermitInterval ProductionPrivateSteps ProductionPublicImage ProductionPublicScan
  ProductionReapSlots ProductionRootKernel ProductionSemop ProductionSpawn ProductionWorkerBase SysV.
From SemFlow Require ConfigActors ConfigTask Input ProcessWritev ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Section Frames.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let cut := cut_state program call run conf records c start sid actors tasks ids.
Let protect j := protected program b cfg tasks (at_state run j).
Let writes j who op := forall a, protect j who a -> write_site program a (at_state run j) op.
Let window := root_window program call run conf records c start finish n sid actors tasks ids.

Let status := status_addr c.
Let acts := root_actions run pid status.

Lemma collection_actions order final last mark release :
  collected program call run conf records c start finish n sid actors tasks ids order final last mark release -> acts n last.
Proof.
  intros [Trace _ _ _ _ _ _ _].
  induction Trace as [slots m Empty Head|slots m j u t v i child forked rest final last Range Entry Time Launch Events
    Gap Site Later Effect Tail IH].
  - intros j event B. lia.
  - destruct Effect as [(s & Window & (_ & Report & _) & Branch) _].
    eapply root_actions_join; [exact (proj2 Gap)|].
    eapply root_actions_join; [exact (root_parent_actions _ _ _ _ _ Report)|].
    eapply root_actions_join; [|exact IH].
    destruct Branch as [[_ Quiet]|[_ (r & w & Bounds & Until & Before & (_ & Close & _) & After)]].
    + exact (proj2 (root_gap_local _ _ _ _ _ Quiet)).
    + eapply root_actions_join; [exact (proj2 (root_gap_local _ _ _ _ _ Before))|].
      eapply root_actions_join; [exact (root_parent_actions _ _ _ _ _ Close)|].
      exact (proj2 (root_gap_local _ _ _ _ _ After)).
Qed.

Context (Launch : launched program call run conf records c start finish n sid actors tasks ids).

Theorem window_actions stop : window stop -> acts start stop.
Proof.
  intros Window. destruct Window as [slots t u Prior Tracks Site Time Span|
    slots t first u Prior Tracks Site Time Span Lock Bound Held Acts|order final last mark release Done].
  - destruct Prior as (done & _ & _ & Before).
    exact (root_actions_join _ _ _ _ _ _ Before (proj2 (root_gap_private _ _ _ _ _ Span))).
  - destruct Prior as (done & _ & _ & Before).
    eapply root_actions_join; [exact Before|]. apply root_parent_actions.
    eapply ProductionParentFrame.parent_join; [apply parent_private; exact Span|].
    eapply ProductionParentFrame.parent_join; [eapply parent_batch; exact Lock|exact Acts].
  - destruct Launch as [_ _ _ _ _ _ _ _ _ _ _ _ Trace _].
    exact (root_actions_join _ _ _ _ _ _ (proj2 (root_gap_launch _ _ _ _ _ _ _ Trace))
      (collection_actions _ _ _ _ _ Done)).
Qed.

Theorem window_control : root_control program call run conf records c start finish n sid actors tasks ids.
Proof.
  intros stop j event done rest picked Window Range Act Actor Live Cut.
  pose proof Launch as [_ _ _ _ _ _ _ _ _ _ History Later _ _].
  assert (Time : (start <= finish)%nat) by (clear -History; induction History; lia).
  pose proof (window_actions stop Window j event ltac:(lia) Act Actor) as Legal.
  destruct event as [op| | |]; try contradiction. exists op. split; [reflexivity|].
  destruct op as [|who op| |]; try contradiction. change (Some who = Some pid) in Actor. injection Actor as ->.
  destruct op; try contradiction; split; try exact I; try exact Legal; exact (proj1 Legal).
Qed.

Definition root_csteps := forall stop j done rest picked, window stop -> (start <= j < stop)%nat ->
  action_at run j = Some (KernelEvent (ProcessAction pid CStep)) -> live_through run pid start j ->
  cut j done rest picked -> writes j pid (ProcessAction pid CStep).

Theorem root_csteps_writes : root_csteps -> root_writes program call run conf records c start finish n sid actors tasks ids.
Proof.
  intro Steps. split; [exact window_control|].
  intros stop j op done rest picked Window Range Act Actor Live Cut Client Cases.
  pose proof (window_actions stop Window j _ Range Act Actor) as Legal.
  destruct Cases as [->|[(child & raw & ->)|(wake & ->)]]; [exact (Steps stop j done rest picked Window Range Act Live Cut)| |contradiction].
  intros a Protect p st Found Running. destruct (proj2 Legal p st Found Running) as (fd & arg & args & k & m & ->).
  exact (not_eq_sym (proj2 (proj2 (collector_slots_private _ _ _ _ _ _ _ _ _ _ _ _ _ Launch j pid a Protect)))).
Qed.
End Frames.

Theorem root_collection points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists c start finish n sid actors tasks ids,
    let interval := public_interval program (shared_addr c) (config_addr c) tasks run start in
    launched program call run conf records c start finish n sid actors tasks ids /\
    launch_origin program call conf records (at_state run start) (shared_addr c) sid (config_addr c) tasks /\
    (root_csteps program call run conf records c start finish n sid actors tasks ids ->
     worker_writes program call run conf records c start finish sid actors tasks ids ->
     exists order final last mark release,
       collected program call run conf records c start finish n sid actors tasks ids order final last mark release /\
       (interval last /\ replayed program call run conf records c start finish n sid actors tasks ids order last /\
         exists st, root_alone call (collector_errno c) st (host_of (at_state run last)))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (memory_collection _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (c & start & finish & n & sid & actors & tasks & ids & Launch & Origin & Loop).
  exists c,start,finish,n,sid,actors,tasks,ids. split; [exact Launch|]. split; [exact Origin|]. intros Root.
  exact (Loop (root_csteps_writes _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Root)).
Qed.
