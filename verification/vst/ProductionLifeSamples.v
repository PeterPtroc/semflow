From Coq Require Import Lia List PArith String ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionAllocation ProductionCast
  ProductionChangeOrder ProductionCollectLoop ProductionDrain ProductionEmitter ProductionExecution ProductionFairCollection
  ProductionLaunchLedger ProductionLifetime ProductionMutexInterval ProductionObservedTimeline ProductionResults
  ProductionRootKernel ProductionWorkerBase ProductionSleepSchedule ProductionTimeline ProductionWorkerLog.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Local Lemma self_cast ids key child : NoDup (map (fun p => Input.actor_name (key p)) ids) ->
  In child ids -> cast_pid ids key (key child) = Z.pos child.
Proof.
  unfold cast_pid, Input.actor_key_eqb. induction ids as [|p ids IH]; [contradiction|].
  intros Unique [<-|InList]; cbn [find].
  - now rewrite String.eqb_refl.
  - inversion Unique as [|? ? Fresh Rest]. destruct (String.eqb_spec (Input.actor_name (key p)) (Input.actor_name (key child))) as [Eq|Ne].
    + exfalso. apply Fresh. rewrite Eq. exact (in_map (fun q => Input.actor_name (key q)) ids child InList).
    + exact (IH Rest InList).
Qed.

Local Lemma life_marks records a pid events : Observation.actor_history records a pid events ->
  (exists tm, In (Observation.stamp a pid tm Observation.Spawn) events) /\
  (exists tm, In (Observation.stamp a pid tm (Observation.Exit 0)) events).
Proof.
  intros (tm & rest & E & History).
  assert (Member : forall e, In e (Observation.stamp a pid tm Observation.Spawn :: rest) -> In e events).
  { intros e. rewrite <- E. intro H. exact (proj1 (proj1 (filter_In _ _ _) H)). }
  split; [exists tm; apply Member; now left|].
  enough (Done : exists t, In (Observation.stamp a pid t (Observation.Exit 0)) rest)
    by (destruct Done as [t InTail]; exists t; apply Member; now right).
  clear Member E. destruct (Input.role a); induction History;
    try (exists exit; cbn [In]; tauto); destruct IHHistory as [t InTail]; exists t; cbn [In]; tauto.
Qed.

Local Lemma occurrence_life program call run c actors tasks conf i child start records t op :
  occurrence program call run c actors tasks conf i child start records t op ->
  match op with
  | Observation.Spawn => action_at run t = Some (KernelEvent (ProcessAction (root_pid call) (Forked child)))
  | Observation.Exit _ => action_at run t = Some (KernelEvent (ProcessAction child (Exited Int.zero)))
  | _ => True end.
Proof.
  destruct 1 as [t Launch|t op [Put _]|t op [Get _]|t sid job Commit|t sid Commit|t Exit Empty|t j jm index na nb Time Wait Row];
    try exact I; [exact (proj1 Launch)| | |exact (proj1 Exit)].
  - destruct Put as (r & job & [] & index & jm & na & nb & _ & _ & _ & -> & _); exact I.
  - destruct Get as (index & jm & na & nb & [(-> & _)|(r & job & x & _ & _ & _ & [(-> & _)|(-> & _)])]); exact I.
Qed.

Section Collection.
Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point) (program : Clight.program)
  (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration) (records : list Input.InputRecord)
  (c : Collector) (start finish n : nat) (sid : int) (actors : list ConfigActors.ActorCell)
  (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat) (f : Samples).
Let actor := worker_key ids actors.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Valid : ProductionComposition.valid_invocation call conf records.
Hypothesis Healthy : ProductionComposition.fault_free run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Client : client_interval program (shared_addr c) run start last.
Hypothesis Observed : observed_timeline program call run conf records c start actors tasks ids last f.
Let Window := actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client.
Let point child t := Observation.stamp (actor child) (Z.pos child) (run_time run t).

Local Lemma observed_life child : In child ids ->
  (exists t, start <= t < last /\ f t = [point child t Observation.Spawn] /\
    action_at run t = Some (KernelEvent (ProcessAction (root_pid call) (Forked child)))) /\
  (exists t, start <= t < last /\ f t = [point child t (Observation.Exit 0)] /\
    action_at run t = Some (KernelEvent (ProcessAction child (Exited Int.zero)))).
Proof.
  intro Member. pose proof (assigned_actors _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Table. fold actor in Table.
  assert (Exists : Input.actor_exists conf (actor child)) by (apply roster_spec; rewrite <- Table; now apply in_map).
  assert (Unique : NoDup (map (fun p => Input.actor_name (actor p)) ids)) by
    (rewrite <- map_map, Table; exact (roster_names _ _ _ Valid)).
  pose proof (one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed) as One.
  destruct Observed as (Source & _ & _ & _ & All & _).
  pose proof (proj2 (All _ Exists)) as Life. fold actor in Life. rewrite (self_cast ids actor child Unique Member) in Life.
  destruct (life_marks _ _ _ _ Life) as [[birth Birth] [exit Exit]].
  split; [rename Birth into Mark|rename Exit into Mark].
  all:
    apply interval_members in Mark as (t & T & Here);
    destruct (Source t _ Here) as (_ & Time & p & _ & _ & P & i & _ & _ & Occ);
    cbn [Observation.stamp Observation.at_ns Observation.pid] in Time, P; injection P as <-;
    exists t; split; [exact T|]; split; [rewrite (single_point f t _ One Here), Time; reflexivity|
      exact (occurrence_life _ _ _ _ _ _ _ _ _ _ _ _ _ Occ)].
Qed.

Theorem fork_sample t pid child : start <= t < last ->
  action_at run t = Some (KernelEvent (ProcessAction pid (Forked child))) ->
  pid = root_pid call /\ In child ids /\ f t = [point child t Observation.Spawn].
Proof.
  intros T Act. destruct (Window t pid child ltac:(lia) Act) as [-> Early].
  pose proof Launch as [_ _ _ _ _ _ Origin _ _ _ _ _ Trace _].
  destruct (Trace t _ ltac:(lia) Act eq_refl) as [[Bad _]|(p & _ & Member & Eq & _)]; [discriminate Bad|].
  injection Eq as <-. destruct (proj1 (observed_life child Member)) as (j & J & Sample & Fork).
  pose proof (proj2 (Window j _ _ ltac:(lia) Fork)) as Before.
  pose proof (launch_unique _ _ _ _ _ _ _ _ _ _ _ _ _ t j Exec Origin Trace ltac:(lia) ltac:(lia) Act Fork) as ->.
  exact (conj eq_refl (conj Member Sample)).
Qed.

Local Lemma through_exit t child code : start <= t < last -> child <> root_pid call ->
  action_at run t = Some (KernelEvent (ProcessAction child (Exited code))) ->
  In child ids /\ exists birth, start <= birth < n /\ birth < t /\
    action_at run birth = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))) /\
    live_through run child (S birth) t.
Proof.
  intros T Ne Act. pose proof (action_running _ _ _ _ _ _ _ Exec Act) as Live.
  destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ t child Exec Launch (proj1 T)
    ltac:(intros z ev Z; apply Client; lia) ltac:(intros z p q Z; apply Window; lia) Live)
    as [(Eq & _)|(k & birth & At & Early & Less & Fork & Alive)]; [contradiction|].
  pose proof (proj2 (Window birth _ _ ltac:(lia) (proj1 Fork))) as Before.
  split; [eapply nth_error_In; exact At|]. exists birth. split; [lia|exact (conj Less (conj (proj1 Fork) Alive))].
Qed.

Theorem exit_sample t child code ep st : root_alone call ep st (host_of (at_state run last)) ->
  start <= t < last -> action_at run t = Some (KernelEvent (ProcessAction child (Exited code))) ->
  In child ids /\ code = Int.zero /\ f t = [point child t (Observation.Exit 0)].
Proof.
  intros Alone T Act.
  assert (Ne : child <> root_pid call).
  { intro Eq. subst child.
    assert (Live : running_at (root_pid call) (at_state run last)).
    { exists (process None ep (Running st)),st. split; [unfold current_process, root_alone in *; rewrite Alone; apply PTree.gss|reflexivity]. }
    destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ Exec Launch ltac:(lia) Client
      ltac:(intros z p q Z; apply Window; lia) Live) as [(_ & Alive)|(k & birth & At & Early & Less & Fork & Alive)].
    - exact (deadline_exit _ _ _ _ _ _ _ Exec Act (Alive (S t) ltac:(lia))).
    - exact ((proj1 (proj2 Fork)) eq_refl). }
  destruct (through_exit t child _ T Ne Act) as (Member & birth & Early & B & Fork & Alive).
  destruct (proj2 (observed_life child Member)) as (j & J & Sample & Exit).
  destruct (through_exit j child _ J Ne Exit) as (_ & other & Earlier & O & Other & Live).
  pose proof Launch as [_ _ _ _ _ _ Origin _ _ _ _ _ Trace _].
  pose proof (launch_unique _ _ _ _ _ _ _ _ _ _ _ _ _ birth other Exec Origin Trace Early Earlier Fork Other) as Eq.
  subst other. destruct (Nat.lt_trichotomy t j) as [Before|[Same|After]].
  - exfalso. apply (deadline_exit _ _ _ _ _ _ _ Exec Act). apply Live. lia.
  - subst j. rewrite Act in Exit. injection Exit as ->. exact (conj Member (conj eq_refl Sample)).
  - exfalso. apply (deadline_exit _ _ _ _ _ _ _ Exec Exit). apply Alive. lia.
Qed.
End Collection.
