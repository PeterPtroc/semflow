From Coq Require Import Arith Lia List PArith.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightStackPrivate ProcessCore ProcessSleep ProductionControl ProductionExecution ProductionPeer
  ProductionWorkerInterval ProductionWorkerBase ProductionPrivateReply ProductionPrivateSteps ProductionStackPrivate
  ProductionWorkerStatic ProductionSavedReport ProductionConcurrentFork ProductionRuntimeInvariant ProductionSpawn.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma action_attached points program s pid op after :
  ProgramLink.linked = Some program -> uses_shared_view s (Some pid) = true ->
  production_step program (linux points) s (KernelEvent (ProcessAction pid op)) after ->
  exists w, schedule MmapGuard.linux_step (globalenv program) (host_of s) pid op w /\
    after = projected_action (linux points) s pid op w.
Proof.
  intros Link Uses Move. inversion Move as [before event next Tick| | |]; subst.
  cbn [timed_actor] in Tick. unfold runtime_for in Tick. rewrite Uses in Tick. inversion Tick;subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ =>
    destruct H as (prog & L & Schedule); assert (prog=program) as -> by congruence end.
  unfold projected_action,host_of. rewrite <- H. do 1 eexists. exact (conj Schedule eq_refl).
Qed.

Lemma parent_cstep_live points program s pid after :
  ProgramLink.linked = Some program -> uses_shared_view s (Some pid) = true ->
  production_step program (linux points) s (KernelEvent (ProcessAction pid CStep)) after ->
  running_at pid after.
Proof.
  intros Link Uses Step. destruct (action_attached _ _ _ _ _ _ Link Uses Step) as (w & Schedule & ->).
  inversion Schedule as [before reduced self proc source m action result view Found Active Read Move Export]; subst.
  assert (exists st, result = Running st) as [st ->] by (inversion Move;subst;eexists;reflexivity).
  do 2 eexists. split; [apply PTree.gss|reflexivity].
Qed.

Local Lemma install_static s pid a b original bytes parent ep st :
  current_process s pid = Some (process parent ep (Running st)) ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  visible_mapping s (Some pid) = Some (shared_view b bytes) ->
  apart_stack below_main a st -> Mem.valid_block (state_mem st) a -> away a ep ->
  keeps_block a original (state_mem st) -> running_at pid s /\ saved_block pid a b original s.
Proof.
  intros At Idle Map Stack Valid Err Kept. split; [eexists _,_;exact (conj At eq_refl)|].
  split; [now exists bytes|]. split.
  - split.
    + intros p c Found Live. change (current_process s pid = Some p) in Found.
      rewrite At in Found. injection Found as <-. injection Live as <-. exact Stack.
    + intros req Wait. rewrite Idle in Wait. discriminate.
  - intros p c Found Live. rewrite At in Found. injection Found as <-. injection Live as <-. now split.
Qed.

Theorem fork_static points program call s pid a b original child after :
  ProgramLink.linked = Some program -> reachable program (linux points) call s ->
  pid = root_pid (launch s) -> a <> b ->
  production_step program (linux points) s (KernelEvent (ProcessAction pid (Forked child))) after ->
  saved_block pid a b original s ->
  running_at pid after /\ saved_block pid a b original after /\ saved_block child a b original after.
Proof.
  intros Link Reach Owner Apart Step [(bytes & Visible) [[Stack Timers] Protected]].
  pose proof Visible as Map. unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses;[|discriminate].
  assert (Attached : root_mapping_detached s = false).
  { unfold uses_shared_view in Uses. rewrite Owner,Pos.eqb_refl in Uses. now destruct (root_mapping_detached s). }
  destruct (action_attached _ _ _ _ _ _ Link Uses Step) as (w & Schedule & ->).
  assert (Idle : PTree.get pid (pending_sleeps (runtime s)) = None).
  { inversion Step as [before event next Tick| | |];subst. cbn [timed_actor] in Tick.
    unfold runtime_for in Tick. rewrite Uses in Tick. inversion Tick; subst.
    cbn [pending_sleeps]. assumption. }
  clear Step Owner. inversion Schedule as [before reduced self proc source m action result view Found Active Read Move Export]; subst.
  destruct (Protected _ _ Found Active) as (Valid & Err & Old).
  specialize (Stack _ _ Found Active). rewrite Map in Read.
  pose proof (imported_static _ _ _ _ _ Apart Read) as Refresh.
  pose proof (Mem.valid_block_unchanged_on _ _ _ _ Refresh Valid) as New.
  pose proof (Mem.unchanged_on_trans _ _ _ _ Old Refresh) as Frame.
  inversion Move; subst.
  match goal with F : PTree.get child (processes (host_of s)) = None |- _ => rename F into Vacant end.
  assert (Different : child <> pid) by congruence.
  assert (Free : PTree.get child (pending_sleeps (runtime s)) = None).
  { destruct (PTree.get child (pending_sleeps (runtime s))) as [req|] eqn:Wait; [|reflexivity].
    destruct (linux_reachable_sleepers_live _ _ _ _ Reach _ _ Wait) as (_ & p & st & At & Live).
    unfold host_of in Vacant. congruence. }
  match goal with H : syscall _ _ _ _ _ _ ?k ?synced = with_mem source m |- _ =>
    assert (synced = m) as -> by (apply (f_equal state_mem) in H;destruct source;exact H);
    assert (Safe : apart_cont below_main a k) by (destruct source; inversion H; subst;exact Stack)
  end.
  cbn [reconcile state_mem after_fork mapping] in Export. rewrite Map,(shared_snapshot_round_trip _ _ _ Read) in Export.
  injection Export as <-.
  split.
  - do 2 eexists. split; [apply PTree.gss|reflexivity].
  - split; refine (proj2 (install_static _ _ _ _ original bytes _ (errno_cell proc) _ _ _ _ _ _ _ _)).
    all: try solve [apply PTree.gss|rewrite PTree.gso by exact Different;apply PTree.gss|exact Free|exact Idle|
      exact Safe|exact New|exact Err|exact Frame|unfold visible_mapping,uses_shared_view,host_of,projected_action,project_kernel,merge_runtime;
      cbn [timed_actor root_mapping_detached runtime];rewrite Attached; reflexivity].
    unfold current_process,host_of. cbn [projected_action project_kernel runtime merge_runtime timed_process_host host_mapping
      update_life replace_processes processes after_fork]. rewrite PTree.gso by exact Different. apply PTree.gss.
    all: first [exact Safe|exact New|exact Frame].
Qed.

Lemma launch_static points program call run start finish stop ids target a b original :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> a <> b ->
  launch_projection run pid start finish stop ids -> start <= target <= stop ->
  running_at pid (at_state run start) -> saved_block pid a b original (at_state run start) ->
  running_at pid (at_state run target) /\ saved_block pid a b original (at_state run target).
Proof.
  intros pid Link Exec Apart Actions [Lower Upper] Running Start.
  induction Lower as [|j Lower IH]; [exact (conj Running Start)|].
  destruct (IH ltac:(lia)) as (Active & Saved).
  pose proof (proj2 Exec j) as Step. destruct (action_at run j) as [e|] eqn:Act.
  2: { rewrite (proj1 Step). now split. }
  destruct Step as [_ Step].
  destruct (Classical_Prop.classic (event_process e = Some pid)) as [Sel|Other].
  - destruct (Actions j e ltac:(lia) Act Sel) as [(-> & Ticket)|(child & _ & _ & -> & _)].
    + assert (Uses : uses_shared_view (at_state run j) (Some pid) = true).
      { destruct (proj1 Saved) as (bytes & Map). unfold visible_mapping in Map. now destruct uses_shared_view. }
      pose proof (parent_cstep_live _ _ _ _ _ Link Uses Step) as Live.
      split; [exact Live|exact (worker_kernel_static _ _ _ _ _ _ _ _ _ Link Apart Step eq_refl Ticket Live Saved)].
    + pose proof (execution_reaches_states _ _ _ _ Exec j) as Reach.
      pose proof (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _ Reach)) as Launch.
      destruct (fork_static _ _ _ _ pid _ _ _ _ _ Link Reach ltac:(now rewrite Launch) Apart Step Saved)
        as (Live & Next & _). now split.
  - destruct Active as (p & st & Found & Live).
    destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Other Found Live) as (At & Sleep).
    split; [exists p,st;now split|]. destruct Saved as ((bytes & Map) & [Stack Timer] & Old).
    destruct (linux_step_frames_peer_backing _ _ _ _ _ _ _ _ Step Other Found Live _ _ Map) as (data & View & _).
    split; [now exists data|]. split.
    + split; [|intros req Pending;rewrite Sleep in Pending;now apply Timer].
      intros q c Lookup Life. change (current_process (at_state run (S j)) pid = Some q) in Lookup.
      rewrite At in Lookup. injection Lookup as <-. exact (Stack _ _ Found Life).
    + intros q c Lookup Life. rewrite At in Lookup. injection Lookup as <-. exact (Old _ _ Found Life).
Qed.

Theorem launch_report points program call run start finish stop ids b child j :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  launch_projection run pid start finish stop ids -> start <= j < stop ->
  running_at pid (at_state run start) -> saved_report program call run b pid (at_state run start) ->
  action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) ->
  saved_report program call run b child (at_state run (S j)).
Proof.
  intros pid Link Exec Actions Time Live (cell & stream & fmt & original & Image & Saved) Fork.
  exists cell,stream,fmt,original. split; [exact Image|]. intros a Which.
  assert (Apart : a <> b).
  { destruct Image as (_ & _ & _ & S & C & F & _). destruct Which as [->|[-> | ->]];assumption. }
  pose proof (execution_reaches_states _ _ _ _ Exec j) as Reach.
  pose proof (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _ Reach)) as Launch.
  pose proof (proj2 Exec j) as Step. rewrite Fork in Step.
  destruct (launch_static _ _ _ _ _ _ _ _ j _ _ _ Link Exec Apart Actions ltac:(lia) Live (Saved _ Which)) as [_ At].
  exact (proj2 (proj2 (fork_static _ _ _ _ pid _ _ _ _ _ Link Reach ltac:(now rewrite Launch) Apart (proj2 Step) At))).
Qed.
