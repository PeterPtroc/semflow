From Coq Require Import Lia PArith.
From compcert Require Import Clight Maps Memory.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionCFrame
  ProductionConcurrentFork ProductionExecution ProductionLockedView ProductionMutexInterval
  ProductionMutexSchedule ProductionPrivateSteps ProductionReplayPeer ProductionTimedFrame.
From SemFlow Require MmapGuard ProductionDiagnostics ProductionRuntimeInvariant ProgramLink SharedProjection.
Local Notation linux := ProductionDiagnostics.linux_integration.

Local Lemma selected_move program ext s pid action after :
  production_step program ext s (KernelEvent (ProcessAction pid action)) after ->
  root_mapping_detached s = false ->
  PTree.get pid (pending_sleeps (runtime s)) = None /\
  exists next, production_fragment_step MmapGuard.linux_step (host_of s) pid action next.
Proof.
  intros Step Attached. inversion Step as [before event next Timed| | |]; subst.
  unfold runtime_for,uses_shared_view in Timed. cbn [timed_actor] in Timed. rewrite Attached in Timed.
  clear Step. unfold host_of. destruct (runtime s). inversion Timed; subst. split; [assumption|eexists; eassumption].
Qed.

Local Lemma replay_c ge w pid next old :
  schedule MmapGuard.linux_step ge w pid CStep next ->
  PTree.get pid (processes old) = PTree.get pid (processes w) -> mapping w = mapping old ->
  exists after, schedule MmapGuard.linux_step ge old pid CStep after.
Proof.
  intros Step Proc Map. inversion Step as [h h' who p st fresh op l region Found Run Read Red Export]; subst.
  assert (Same : h' = w) by (inversion Red; reflexivity). subst h'.
  eexists. eapply Scheduled with (p:=p) (original:=st) (synchronized:=fresh) (w':=old) (l:=l) (region:=region).
  - now rewrite Proc.
  - exact Run.
  - now rewrite <- Map.
  - inversion Red; subst; econstructor; eassumption.
  - destruct l; cbn [reconcile] in *; now rewrite <- Map.
Qed.

Local Lemma replay_exit ge w pid code next old :
  schedule MmapGuard.linux_step ge w pid (Exited code) next ->
  PTree.get pid (processes old) = PTree.get pid (processes w) ->
  ProductionPeer.backing_frame (mapping w) (mapping old) -> mapping w <> None ->
  exists after, schedule MmapGuard.linux_step ge old pid (Exited code) after.
Proof.
  intros Step Proc Back Nonempty. inversion Step as [h h' who p st fresh op l region Found Run Read Red Export]; subst.
  destruct (mapping w) as [[b bytes]|] eqn:Map; [|contradiction].
  destruct (Back _ _ eq_refl) as (now & View & Len).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Len Read) as (m & Direct & Refresh).
  eexists. eapply Scheduled with (p:=p) (original:=st) (synchronized:=m) (w':=exit_semantics old pid)
    (l:=Zombie (encoded_exit_status code)) (region:=mapping old).
  - now rewrite Proc.
  - exact Run.
  - now rewrite View.
  - destruct st; inversion Red; subst. constructor.
  - reflexivity.
Qed.

Theorem next_action_safe points program call run i j pid p st b n sid owner op :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> i <= j ->
  attached_backing (at_state run i) b n -> live_mutex (host_of (at_state run i)) sid owner ->
  client_interval program b run i (S j) -> not_selected run pid i j ->
  current_process (at_state run i) pid = Some p -> life p = Running st ->
  replay_context (at_state run j) pid (at_state run i) -> aligned_errno (at_state run j) pid ->
  action_at run j = Some (KernelEvent op) -> event_process (KernelEvent op) = Some pid ->
  pid_enabled program (linux points) pid (at_state run i) \/ kernel_waiting (at_state run i) pid p st.
Proof.
  intros Link Exec Bound Back Live Client Wait Present Running Context Aligned Act Actor.
  destruct (Client j _ ltac:(lia) Act) as (ev & Eq & [_ Replay] & _). injection Eq as <-.
  assert (Prefix : client_interval program b run i j) by (intros k e Range; apply Client; lia).
  pose proof (ProductionAttachedPool.attached_interval_backing _ _ _ _ _ _ _ _ Exec Bound Back
    ltac:(intros t e Range A; destruct (Prefix t e Range A) as (x & -> & _); now exists x)) as Last.
  assert (Uses : uses_shared_view (at_state run i) (Some pid) = true) by
    (unfold uses_shared_view; now rewrite (proj1 Back)).
  assert (Later : uses_shared_view (at_state run j) (Some pid) = true) by
    (unfold uses_shared_view; now rewrite (proj1 Last)).
  pose proof (proj2 Exec j) as Step. rewrite Act in Step.
  destruct op as [|who action|who|who wake]; try discriminate Actor; injection Actor as ->.
  - left. destruct (selected_move _ _ _ _ _ _ (proj2 Step) (proj1 Last)) as (Idle & next & prog & Linked & Move).
    assert (prog = program) as -> by congruence.
    pose proof Context as (Proc & Pending & Frame). rewrite Idle in Pending.
    unfold visible_mapping in Frame. rewrite Uses,Later in Frame.
    destruct action; try contradiction; try solve [exact (Replay _ _ _ Link Context)].
    + destruct (proj2 Replay) as [Held|Private]; [|exact (Private _ _ _ Link Context)].
      pose proof (unselected_view _ _ _ _ _ _ _ _ _ _ _ Link Exec Bound Back Live Prefix Wait Held) as Same.
      unfold visible_mapping in Same. rewrite Uses,Later in Same.
      destruct (replay_c _ _ _ _ (host_of (at_state run i)) Move Proc Same) as (after & Schedule).
      exact (attached_schedule_enabled _ _ _ _ _ _ Link Uses Pending Schedule).
    + destruct Last as (_ & (bytes & Map & _) & _).
      destruct (replay_exit _ _ _ _ _ (host_of (at_state run i)) Move Proc Frame ltac:(congruence)) as (after & Schedule).
      exact (attached_schedule_enabled _ _ _ _ _ _ Link Uses Pending Schedule).
    + apply (Replay _ _ _ Link Context Aligned). intros actual values SetNow.
      destruct (interval_live_mutex _ _ _ _ _ _ _ _ _ Exec Bound Live Prefix) as (final & ((vs & SetThen & _) & _) & _).
      rewrite SetThen in SetNow. injection SetNow as <- <-. destruct (proj1 Live) as (old & SetOld & _). now exists old.
  - left. exact (Replay _ _ _ Link Context).
  - right. assert (Pending : exists req, PTree.get pid (pending_sleeps (runtime (at_state run j))) = Some req).
    { pose proof (proj2 Step) as Move. inversion Move as [s event next Timed| | |]; subst. unfold runtime_for in Timed.
      cbn [timed_actor] in Timed. rewrite Later in Timed. inversion Timed; subst. eexists. eassumption. }
    destruct Pending as (req & At). apply (Replay req At _ _ _ Context Present Running).
    rewrite <- (proj1 (proj2 Context)) in At.
    exact (proj1 (ProductionRuntimeInvariant.linux_reachable_sleepers_live _ _ _ _
      (execution_reaches_states _ _ _ _ Exec i) pid req At)).
Qed.
