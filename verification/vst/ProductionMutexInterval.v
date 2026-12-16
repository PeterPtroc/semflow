From Coq Require Import Arith Lia PArith.
From compcert Require Import Maps.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionExecution ProductionLockedView
  ProductionPrivateSteps ProductionAttachedPool ProductionMutexSchedule ProductionPrivateSchedule ProductionTimedFrame.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).

Definition timer_client w op := match op with
  | ProcessAction pid action => mutex_request w pid action
  | _ => True end.

Definition replay_op s op := match op with
  | ProcessAction who CStep => c_ticket s who
  | ProcessAction who (Forked _ | WaitFailed _ | Reaped _ _) => can_replay s who
  | ProcessAction who (SemopEnded _ _) => batch_replay s who
  | ProcessAction _ (Exited _) | Tick => True
  | EnteredSleep who => can_replay s who
  | LeftSleep who _ => forall req, PTree.get who (pending_sleeps (runtime s)) = Some req -> sleep_replay s who req
  | _ => False end.

Definition client_interval program b run start stop := forall t event,
  start <= t < stop -> action_at run t = Some event ->
  exists op, event = KernelEvent op /\ (timer_client (host run t) op /\ replay_op (at_state run t) op) /\
  (forall who, timed_actor op = Some who -> ~ holds (host run t) who ->
    private_timer program b (runtime (at_state run t)) op).

Lemma timed_live_mutex rt op rt' sid owner :
  timed_step MmapGuard.linux_step rt op rt' -> live_mutex (timed_process_host rt) sid owner ->
  timer_client (timed_process_host rt) op ->
  exists next, live_mutex (timed_process_host rt') sid next /\
    (forall who, owner = Some who -> (timed_actor op = Some who -> op = ProcessAction who CStep) -> next = Some who).
Proof.
  destruct 1 as [m now requests future Later
    |m now requests action pid next Idle Schedule
    |m now requests pid p s memory req Idle Lookup Active Import Enter
    |m now requests pid p s memory req wake next region Waiting Lookup Active Import Wake Export];
    cbn [timed_process_host timer_client timed_actor]; intros Live Client.
  - exists owner. auto.
  - destruct (scheduled_live_mutex _ _ _ _ _ _ Schedule Live Client) as (new & Refines & Keep).
    exists new. split; [exact Refines|]. intros who Eq Local. apply Keep; [exact Eq|].
    destruct (Pos.eq_dec who pid) as [->|Other]; [specialize (Local eq_refl); right; congruence|now left].
  - exists owner. auto.
  - exists owner. split; [split; [exact (proj1 Live)|]|auto].
    intros who Eq. cbn [update_life replace_processes processes]. destruct (Pos.eq_dec who pid) as [->|Other].
    + rewrite PTree.gss. eexists _, _. now split.
    + rewrite PTree.gso by exact Other. exact (proj2 Live who Eq).
Qed.

Lemma kernel_live_mutex points program s op after sid owner :
  production_step program (linux points) s (KernelEvent op) after -> live_mutex (host_of s) sid owner ->
  timer_client (host_of s) op -> exists next, live_mutex (host_of after) sid next /\
    (forall who, owner = Some who -> (event_process (KernelEvent op) = Some who ->
      KernelEvent op = KernelEvent (ProcessAction who CStep)) -> next = Some who).
Proof.
  intros Move Live Client. inversion Move as [before event next Step| | |]; subst.
  unfold runtime_for in Step. destruct (uses_shared_view s (timed_actor op));
    destruct (timed_live_mutex _ _ _ _ _ Step Live Client) as (new & Mutex & Keep);
    exists new; split; try exact Mutex.
  all: intros who Eq Local; apply Keep; [exact Eq|]; intros At;
    assert (Actor : event_process (KernelEvent op) = Some who) by (destruct op; exact At);
    specialize (Local Actor); congruence.
Qed.

(* The same induction gives a live owner at every prefix and preserves
   the original owner while its own actions remain ordinary C steps. *)
Theorem interval_live_mutex points program call run start stop b sid owner :
  execution program (linux points) call run -> start <= stop -> live_mutex (host run start) sid owner ->
  client_interval program b run start stop ->
  exists next, live_mutex (host run stop) sid next /\
    (forall who, owner = Some who -> local_interval run who start stop -> next = Some who).
Proof.
  intros Exec Le First. induction Le as [|t Le IH]; intros Client; [exists owner; auto|].
  destruct IH as (old & Before & Stable); [intros i e Bound; apply Client; lia|].
  pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
  - assert (Time : start <= t < S t) by lia. destruct (Client _ _ Time Action) as (op & -> & [Request _] & _).
    destruct (kernel_live_mutex _ _ _ _ _ _ _ (proj2 Step) Before Request) as (new & Live & Keep).
    exists new. split; [exact Live|]. intros who Eq Local. apply Keep.
    + apply Stable; [exact Eq|intros i e Bound; apply Local; lia].
    + intro Sel. exact (proj1 (Local t _ Time Action Sel)).
  - rewrite (proj1 Step). exists old. split; [exact Before|]. intros who Eq Local.
    apply Stable; [exact Eq|intros i e Bound; apply Local; lia].
Qed.

Theorem owner_protected_view points program call run start stop b n sid pid :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  attached_backing (at_state run start) b n -> live_mutex (host run start) sid (Some pid) ->
  client_interval program b run start stop -> protected_view run pid start stop.
Proof.
  intros Linked Exec Attached First Client. split.
  { intros j Time Limit Local.
    destruct (interval_live_mutex _ _ _ _ _ _ _ _ _ Exec Time First ltac:(intros i e R; apply Client; lia))
      as (owner & Live & Stable). exact (proj2 (holds_iff _ _ _ _ (proj1 Live)) (Stable pid eq_refl Local)). }
  intros t event Time Local Action Other.
  destruct (Client _ _ Time Action) as (op & -> & _ & Private).
  assert (Prefix : client_interval program b run start t) by (intros i e Bound; apply Client; lia).
  destruct (interval_live_mutex _ _ _ _ _ _ _ _ _ Exec (proj1 Time) First Prefix) as (owner & Live & Stable).
  specialize (Stable pid eq_refl Local). subst owner.
  destruct (attached_interval_backing _ _ _ _ _ _ _ _ Exec (proj1 Time) Attached)
    as (Active & (bytes & Map & _) & _).
  { intros i e Bound Act. destruct (Prefix _ _ Bound Act) as (ev & -> & _). now exists ev. }
  pose proof (proj2 Exec t) as Step. rewrite Action in Step.
  eapply private_kernel_view; [exact Linked|exact (proj2 Step)|exact Active|exact Map|].
  destruct (timed_actor op) as [who|] eqn:Actor.
  - apply (Private who eq_refl). intro Held.
    apply (holds_iff _ _ _ _ (proj1 Live)) in Held. injection Held as <-.
    apply Other. destruct op; exact Actor.
  - destruct op; cbn [timed_actor] in Actor; try discriminate Actor; exact I.
Qed.
