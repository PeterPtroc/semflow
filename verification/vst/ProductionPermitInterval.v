From Coq Require Import Lia PArith ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionExecution ProductionLockedView
  ProductionMutexInterval ProductionMutexSchedule ProductionSemop ProductionTimedFrame Protocol SysV.
From SemFlow Require MmapGuard ProductionDiagnostics.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).

(* With a known holder, only the holder's own commits and exit must be
   excluded. With a free mutex, the interval ends at the next commit. *)
Definition uninterrupted (owner : option positive) pid op := match op with
  | SemopEnded _ Committed => exists who, owner = Some who /\ who <> pid
  | Exited _ => owner <> Some pid
  | _ => True
  end.

Definition permit_interval run owner start stop := forall j pid op,
  start <= j < stop -> action_at run j = Some (KernelEvent (ProcessAction pid op)) -> uninterrupted owner pid op.

Lemma scheduled_permits w pid op after sid owner :
  production_fragment_step MmapGuard.linux_step w pid op after -> live_mutex w sid owner ->
  mutex_request w pid op -> uninterrupted owner pid op ->
  semaphore_set after = semaphore_set w /\ live_mutex after sid owner.
Proof.
  intros Step First Client Quiet.
  assert (NoCommit : forall batch, op <> SemopEnded batch Committed).
  { intros batch ->. destruct Quiet as (who & Eq & Other). destruct Client as [Acquire|(_ & Held)].
    - destruct (mutex_acquire_simulates _ _ _ _ _ _ (proj1 First) Acquire
        (nonlocal_stock _ _ _ _ Step ltac:(discriminate))) as (Free & _). congruence.
    - apply (holds_iff _ _ _ _ (proj1 First)) in Held. congruence. }
  destruct (scheduled_live_mutex _ _ _ _ _ _ Step First Client) as (new & Next & Keep).
  assert (Same : semaphore_set after = semaphore_set w).
  { destruct Step as (prog & Link & Step).
    destruct Step as [w reduced self proc st synced op result region Here Live Import Reduce Export].
    destruct Reduce; try reflexivity; try contradiction.
    - destruct (proj1 First) as (v & Values & Range & Counter & Credit).
      change (semaphore_set (exit_semantics w self) = semaphore_set w).
      unfold exit_semantics. rewrite Values. cbn [semaphore_set option_map]. rewrite Credit.
      destruct owner as [who|]; cbn [mutex_credit] in *; [destruct (Pos.eq_dec who self) as [->|Other]; [congruence|]|];
        destruct v; cbn in Counter; subst; reflexivity.
    - match goal with F : semop_finish _ _ _ _ _ _ |- _ =>
        destruct (failed_batch_has_no_effect _ _ _ _ _ _ F ltac:(intro Eq; subst; eapply NoCommit; reflexivity)) as [-> _] end.
      symmetry. assumption. }
  split; [exact Same|]. destruct (proj1 First) as (v & Before & _ & Counter & _).
  destruct (proj1 Next) as (v' & After & _ & Count & _). rewrite Same, Before in After. injection After as <-.
  destruct owner as [who|], new as [p|]; try congruence.
  destruct (Pos.eq_dec who pid) as [->|Other].
  - destruct (scheduled_mutex_state _ _ _ _ _ _ Step First Client) as (owner' & Ref & _ & Origin & _).
    assert (Eq : owner' = Some p) by (apply (holds_iff _ _ _ _ Ref); apply (holds_iff _ _ _ _ (proj1 Next)); reflexivity).
    destruct (Origin _ Eq); congruence.
  - specialize (Keep who eq_refl (or_introl Other)). injection Keep as ->. exact Next.
Qed.

Lemma timed_permits rt op rt' sid owner :
  timed_step MmapGuard.linux_step rt op rt' -> live_mutex (timed_process_host rt) sid owner ->
  timer_client (timed_process_host rt) op ->
  (forall pid action, op = ProcessAction pid action -> uninterrupted owner pid action) ->
  semaphore_set (timed_process_host rt') = semaphore_set (timed_process_host rt) /\
  live_mutex (timed_process_host rt') sid owner.
Proof.
  intros Step First Client Quiet.
  destruct Step as [|m now requests action pid next Idle Schedule| |]; try solve [now split].
  - exact (scheduled_permits _ _ _ _ _ _ Schedule First Client (Quiet _ _ eq_refl)).
  - split; [reflexivity|]. split; [exact (proj1 First)|].
    intros who Eq. cbn [timed_process_host update_life replace_processes processes].
    destruct (Pos.eq_dec who pid) as [->|Other].
    + rewrite Maps.PTree.gss. eexists _, _. now split.
    + rewrite Maps.PTree.gso by exact Other. exact (proj2 First who Eq).
Qed.

Lemma kernel_permits points program s op after sid owner :
  production_step program (linux points) s (KernelEvent op) after -> live_mutex (host_of s) sid owner ->
  timer_client (host_of s) op ->
  (forall pid action, op = ProcessAction pid action -> uninterrupted owner pid action) ->
  semaphore_set (host_of after) = semaphore_set (host_of s) /\ live_mutex (host_of after) sid owner.
Proof.
  intros Move First Client Quiet. inversion Move as [before event next Step| | |]; subst.
  unfold runtime_for in Step. destruct (uses_shared_view s (timed_actor op));
    exact (timed_permits _ _ _ _ _ Step First Client Quiet).
Qed.

Theorem interval_permits points program call run start stop b sid owner :
  execution program (linux points) call run -> start <= stop -> live_mutex (host run start) sid owner ->
  client_interval program b run start stop -> permit_interval run owner start stop ->
  semaphore_set (host run stop) = semaphore_set (host run start) /\ live_mutex (host run stop) sid owner.
Proof.
  intros Exec Le First. induction Le as [|t Le IH]; intros Client Quiet; [now split|].
  destruct IH as (Same & Live); [intros i e R; apply Client; lia|intros i p op R; apply Quiet; lia|].
  pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
  - assert (Time : start <= t < S t) by lia. destruct (Client _ _ Time Action) as (op & -> & [Request _] & _).
    rewrite <- Same. eapply kernel_permits; [exact (proj2 Step)|exact Live|exact Request|].
    intros pid act ->. exact (Quiet _ _ _ Time Action).
  - rewrite (proj1 Step). now split.
Qed.

Lemma local_permits run pid start stop : local_interval run pid start stop ->
  permit_interval run (Some pid) start stop.
Proof.
  intros Local t who op R Action. destruct (Pos.eq_dec who pid) as [->|Other].
  - pose proof (proj1 (Local t _ R Action eq_refl)) as Eq. inversion Eq. exact I.
  - destruct op; cbn [uninterrupted]; try exact I; [congruence|].
    destruct ret; [exists pid; split; congruence|exact I|exact I].
Qed.
