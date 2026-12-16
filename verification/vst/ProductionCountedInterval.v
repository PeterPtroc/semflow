From Coq Require Import Lia List PArith String ZArith.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionAllocation ProductionCollectLoop
  ProductionConsumerLoop ProductionExecution ProductionFairCollection ProductionLaunchLedger ProductionLifetime
  ProductionMutexInterval ProductionObservedTimeline ProductionReplaySpan ProductionResults ProductionTimeline
  ProductionTransferCount ProductionWorkerLog SysV.
From SemFlow Require Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition seen f a lo hi := queue_points (track (interval f lo hi) a).

Lemma seen_split f a lo mid hi : lo <= mid <= hi -> seen f a lo hi = seen f a lo mid + seen f a mid hi.
Proof.
  intro Range. unfold seen, queue_points, track. rewrite (interval_split _ _ _ _ Range), !filter_app, app_length. reflexivity.
Qed.

Lemma seen_quiet f a lo hi : unchanged f lo hi -> seen f a lo hi = 0.
Proof.
  intro Quiet. unfold seen, queue_points, track.
  match goal with |- List.length ?xs = 0 => assert (Empty : forall e, ~ In e xs) end.
  { intros e Present. apply filter_In in Present as (Member & Op). apply filter_In in Member as (Here & _).
    apply interval_members in Here as (t & Time & Found). apply (Quiet t e Time Found).
    destruct (Observation.event e); first [exact I|discriminate Op]. }
  destruct (filter _ (filter _ _)) as [|e es]; [reflexivity|exfalso; apply (Empty e); now left].
Qed.

Lemma transfers_mono run pid lo hi : lo <= hi -> transfers run pid lo <= transfers run pid hi.
Proof. induction 1; [reflexivity|cbn [transfers]; lia]. Qed.

(* The PID of each reported worker has only one incarnation in the
   collection interval. Thus the local count also covers both margins. *)
Theorem counted_interval points program call run conf records c start finish n sid actors tasks ids last f :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  launched program call run conf records c start finish n sid actors tasks ids ->
  client_interval program (shared_addr c) run start last -> counted_timeline call run start actors ids last f ->
  forall child, In child ids ->
  transfers run child last = transfers run child start + seen f (worker_key ids actors child) start last.
Proof.
  intros Linked Exec Healthy Launch Client Count child Member.
  destruct (Count child Member) as (forked & exit & Bounds & Limit & Birth & Exit & Meter).
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client) as Window.
  pose proof (proj2 (Window forked _ _ ltac:(lia) Birth)) as Born.
  pose proof Launch as [_ _ _ _ _ _ Origin _ _ _ History Later Trace _].
  destruct (In_nth_error _ _ Member) as (cell & At).
  destruct (proj2 (ProductionSpawn.launch_history_index _ _ _ _ History) cell child At) as (j & Time & _ & Apart & _).
  assert (Range : forall t batch, start <= t < last ->
    action_at run t = Some (KernelEvent (ProcessAction child (SemopEnded batch Committed))) -> forked < t < exit).
  { intros t batch T Act. pose proof (action_running _ _ _ _ _ _ _ Exec Act) as Live.
    destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ t child Exec Launch (proj1 T)
      ltac:(intros z ev Z; apply Client; lia) ltac:(intros z p q Z; apply Window; lia) Live)
      as [(Eq & _)|(k & birth & _ & Early & Less & Fork & Alive)]; [contradiction|].
    pose proof (launch_unique _ _ _ _ _ _ _ _ _ _ _ _ _ forked birth Exec Origin Trace ltac:(lia) ltac:(lia)
      Birth (proj1 Fork)) as Eq. subst birth. split; [exact Less|].
    destruct (Nat.lt_trichotomy t exit) as [Lt|[Same|Gt]]; [exact Lt|subst t; congruence|].
    exfalso. exact (deadline_exit _ _ _ _ _ _ _ Exec Exit (Alive (S exit) ltac:(lia))). }
  assert (Before : no_commit run child start (S forked)) by
    (intros t batch T Act; pose proof (Range t batch ltac:(lia) Act); lia).
  assert (After : no_commit run child exit last) by
    (intros t batch T Act; pose proof (Range t batch ltac:(lia) Act); lia).
  rewrite (transfer_quiet _ _ exit last ltac:(lia) After), Meter, (transfer_quiet _ _ start (S forked) ltac:(lia) Before).
  reflexivity.
Qed.
