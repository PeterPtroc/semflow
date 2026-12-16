From Coq Require Import Lia List ZArith.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionAttachedPool ProductionCollectLoop ProductionCollectStart
  ProductionDecodeFrame ProductionDecodeSnapshot ProductionDecodeTasks ProductionExecution ProductionFairCollection
  ProductionLaunchLedger ProductionLifetime ProductionPublicImage ProductionSpawn ProductionTimedFrame.
From SemFlow Require ConfigActors ConfigTask Input Observation ProcessFork ProductionComposition ProductionDiagnostics ProgramLink SharedInit.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Lemma copied_reads points program s after pid child cfg actors tasks conf :
  production_step program (linux points) s (KernelEvent (ProcessAction pid (Forked child))) after ->
  (exists p st, current_process after child = Some p /\ life p = Running st /\ config_reads (state_mem st) cfg actors tasks conf) ->
  readable_process (host_of after) pid cfg actors tasks conf /\ readable_process (host_of after) child cfg actors tasks conf.
Proof.
  intros Move (p & st & Found & Live & Reads). inversion Move as [before event next Step| | |]; subst.
  inversion Step as [|w now requests prod self dest Idle (prog & Link & Schedule)| |]; subst.
  inversion Schedule as [w0 reduced self proc old synced op result region Here Active Import Reduce Export]; subst.
  destruct (ProcessFork.scheduled_fork_copies_snapshot _ _ _ _ _ _ _ _ Schedule Here Active)
    as (k & m & _ & Parent & Child & _).
  unfold current_process in Found. cbn [project_kernel host_of merge_runtime runtime timed_process_host host_mapping processes] in Found.
  rewrite Child in Found. injection Found as <-. cbn [life] in Live. injection Live as <-.
  split; intros q state Lookup RunningNow;
    cbn [project_kernel host_of merge_runtime runtime timed_process_host host_mapping processes] in Lookup;
    [rewrite Parent in Lookup|rewrite Child in Lookup]; injection Lookup as <-; cbn [life] in RunningNow;
    injection RunningNow as <-; exact Reads.
Qed.

Section Interval.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat)
  (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let reads t who := readable_process (host_of (at_state run t)) who cfg actors tasks conf.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Healthy : ProductionComposition.fault_free run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Public : public_interval program b cfg tasks run start last.
Let Client := proj1 Public.
Let Private : inputs_private b cfg tasks := conj (proj1 (proj2 (private_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Launch)))
  (private_text _ _ _ _ _ _ _ _ _ _ _ _ _ Launch).

Lemma actual_birth j parent child : start <= j < last ->
  action_at run j = Some (KernelEvent (ProcessAction parent (Forked child))) ->
  parent = pid /\ j < n /\ exists cell, nth_error ids cell = Some child /\
    collector_launch call run c actors tasks (Z.of_nat cell) child j.
Proof.
  intros Range Created. pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client) as Window.
  destruct (Window j parent child ltac:(lia) Created) as [-> Bound]. split; [reflexivity|]. split; [exact Bound|].
  pose proof Launch as [_ _ _ _ _ _ Origin _ _ _ History Later Trace _].
  destruct (Trace j _ ltac:(lia) Created eq_refl) as [[Bad _]|(p & Early & Member & Eq & _)]; [discriminate Bad|].
  injection Eq as <-. destruct (In_nth_error _ _ Member) as (cell & At).
  destruct (proj2 (launch_history_index _ _ _ _ History) cell child At) as (forked & Time & Birth).
  assert (j = forked) as Same by (eapply launch_unique; [exact Exec|exact Origin|exact Trace|lia|lia|exact Created|exact (proj1 Birth)]).
  subst forked. exists cell. now split.
Qed.

Lemma fork_reads j child : start <= j < last ->
  action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) -> reads (S j) pid /\ reads (S j) child.
Proof.
  intros Range Fork. destruct (actual_birth _ _ _ Range Fork) as (_ & _ & i & _ & _ & _ & _ & te & jm & _ & Snapshot & Fields & Control & _).
  destruct Control as (old & current & archived & Lookup & _ & _ & _ & Import).
  pose proof (proj2 Exec j) as Step. rewrite Fork in Step. eapply copied_reads; [exact (proj2 Step)|].
  eexists; eexists. split; [exact Lookup|]. split; [reflexivity|]. cbn [state_mem].
  eapply (imported_reads program); [exact Private| |exact Import].
  eapply snapshot_reads; [exact (parsed _ _ _ _ _ _ _ _ _ _ _ _ _ Launch)|exact Snapshot|exact Fields].
Qed.

Lemma interval_backing t : start <= t <= last -> attached_backing (at_state run t) b SharedInit.shared_size.
Proof.
  intro Range. eapply attached_interval_backing; [exact Exec| |exact (proj1 (initial_pool _ _ _ _ _ _ _ _ _ _ _ _ _ Launch))|]; [lia|].
  intros j event R E. destruct (Client j event ltac:(lia) E) as (op & -> & _). now exists op.
Qed.

Theorem interval_reads j child t who : start <= j < t -> t <= last ->
  action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) ->
  (who = pid \/ who = child) -> reads t who.
Proof.
  intros [Lo Le] End Fork Which. induction Le as [|u Le IH].
  - destruct (fork_reads j child ltac:(lia) Fork) as [Root Worker]. destruct Which as [->| ->]; assumption.
  - specialize (IH ltac:(lia)). pose proof (proj2 Exec u) as Step. unfold reads.
    destruct (action_at run u) as [event|] eqn:At; [|rewrite (proj1 Step); exact IH].
    destruct (Client u _ ltac:(lia) At) as (op & -> & _). destruct Step as [_ Move].
    destruct (interval_backing u ltac:(lia)) as (Attached & (bytes & Map & _) & _).
    inversion Move as [before event next Timer| | |]; subst.
    assert (Visible : uses_shared_view (at_state run u) (timed_actor op) = true)
      by (unfold uses_shared_view; destruct timed_actor; now rewrite ?Attached).
    unfold runtime_for in Timer. rewrite Visible in Timer.
    change (readable_process (timed_process_host next) who cfg actors tasks conf).
    eapply timer_reads; [exact Private|exact Linked|exact Timer|exact Map|exact (proj2 Public u op ltac:(lia) At)| |exact IH].
    intros parent Eq. subst op. destruct (actual_birth u parent who ltac:(lia) At) as [-> [Before (cell & _ & _ & Different & _) ]].
    destruct Which as [Same|Same]; [exact (Different Same)|]. subst who.
    destruct (actual_birth j _ _ ltac:(lia) Fork) as (_ & Early & _).
    pose proof Launch as [_ _ _ _ _ _ Origin _ _ _ _ _ Trace _].
    assert (j = u) by (eapply launch_unique; [exact Exec|exact Origin|exact Trace|lia|lia|exact Fork|exact At]). lia.
Qed.
End Interval.
