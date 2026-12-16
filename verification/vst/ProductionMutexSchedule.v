From Coq Require Import ZArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import Protocol SysV ProcessCore ProcessMutex MutexLifecycle.
From SemFlow Require MmapGuard.

Local Open Scope Z_scope.

Definition holds w pid := mutex (adjustment w pid) = 1.
Definition live_mutex w sid owner := mutex_refines w sid owner /\
  forall pid, owner = Some pid -> exists p st, PTree.get pid (processes w) = Some p /\ life p = Running st.

(* The client side of the System V contract. Only a successful positive
   mutex operation needs evidence of prior ownership. *)
Definition mutex_request w pid op := match op with
  | SemaphoreCreated _ | SemaphoreConfigured _ | SemaphoreRemoved => False
  | SemopEnded batch Committed => acquire_batch batch \/ (release_batch batch /\ holds w pid)
  | _ => True
  end.

Lemma holds_iff w sid owner pid : mutex_refines w sid owner -> (holds w pid <-> owner = Some pid).
Proof.
  intros (values & _ & _ & _ & Credit). unfold holds. rewrite Credit. destruct owner as [who|];
    cbn [mutex_credit]; [destruct (Pos.eq_dec who pid)|]; split; congruence.
Qed.

Lemma nonlocal_stock w pid op after :
  production_fragment_step MmapGuard.linux_step w pid op after -> op <> CStep ->
  clight_production_fragment w pid op after.
Proof.
  intros (prog & Link & Step) Other. exists prog. split; [exact Link|].
  destruct Step as [w reduced self proc st synced op result region Here Live Import Reduce Export].
  eapply Scheduled; [exact Here|exact Live|exact Import| |exact Export].
  destruct Reduce; try contradiction; econstructor; eassumption.
Qed.

Lemma scheduled_lifetime w pid op after :
  production_fragment_step MmapGuard.linux_step w pid op after -> (forall code, op <> Exited code) ->
  exists p st, PTree.get pid (processes after) = Some p /\ life p = Running st.
Proof.
  intros (prog & Link & Step) NotExit.
  destruct Step as [w reduced self proc st synced op result region Here Live Import Reduce Export].
  destruct result; [eexists _, _; split; [apply PTree.gss|reflexivity]|].
  inversion Reduce; subst. exfalso. eapply NotExit; reflexivity.
Qed.

Definition neutral op := match op with
  | Forked _ | Exited _ | SemopEnded _ _ | SemaphoreCreated _ | SemaphoreConfigured _ | SemaphoreRemoved => False
  | _ => True end.

Lemma neutral_mutex w pid op after sid owner :
  production_fragment_step MmapGuard.linux_step w pid op after -> neutral op ->
  mutex_refines w sid owner -> mutex_refines after sid owner.
Proof.
  intros (prog & Link & Step) Quiet Refines.
  destruct Step as [w reduced self proc st synced op result region Here Live Import Reduce Export].
  eapply MutexLifecycle.same_mutex_bookkeeping; [| |exact Refines]; destruct Reduce; contradiction || reflexivity.
Qed.

Lemma scheduled_mutex_state w pid op after sid owner :
  production_fragment_step MmapGuard.linux_step w pid op after -> live_mutex w sid owner -> mutex_request w pid op ->
  exists next, mutex_refines after sid next /\
    (forall who, owner = Some who -> who <> pid \/ op = CStep -> next = Some who) /\
    (forall who, next = Some who -> owner = Some who \/ who = pid) /\
    (next = Some pid -> forall code, op <> Exited code).
Proof.
  intros Step (Refines & Live) Client.
  assert (Stock := nonlocal_stock _ _ _ _ Step).
  destruct op; cbn [mutex_request] in Client; try contradiction.
  all: try solve [exists owner; split; [eapply neutral_mutex; [exact Step|exact I|exact Refines]|repeat split; intuition congruence]].
  - exists owner. split.
    + assert (Registered : forall who, owner = Some who -> exists p, PTree.get who (processes w) = Some p).
      { intros who Eq. destruct (Live who Eq) as (p & st & Found & _). now exists p. }
      exact (proj1 (mutex_survives_fork w pid child after sid owner Refines Registered (Stock ltac:(discriminate)))).
    + repeat split; intuition congruence.
  - exists (mutex_owner_after_exit owner pid). split.
    + exact (proj1 (mutex_exit_applies_callers_undo _ _ _ _ _ _ Refines (Stock ltac:(discriminate)))).
    + destruct owner as [holder|]; cbn [mutex_owner_after_exit]; [destruct (Pos.eq_dec holder pid)|];
        repeat split; intuition congruence.
  - specialize (Stock ltac:(discriminate)). destruct ret.
    + destruct Client as [Acquire|(Release & Held)].
      * destruct (mutex_acquire_simulates _ _ _ _ _ _ Refines Acquire Stock) as (-> & Next & _).
        exists (Some pid). split; [exact Next|]. repeat split; intuition congruence.
      * apply (holds_iff _ _ _ _ Refines) in Held. subst owner.
        exists None. split; [exact (proj1 (mutex_release_simulates _ _ _ _ _ Refines Release Stock))|].
        repeat split; intuition congruence.
    + exists owner. split; [eapply mutex_failed_semop_stutters; [exact Refines| |exact Stock]; discriminate|].
      repeat split; intuition congruence.
    + exists owner. split; [eapply mutex_failed_semop_stutters; [exact Refines| |exact Stock]; discriminate|].
      repeat split; intuition congruence.
Qed.

Theorem scheduled_live_mutex w pid op after sid owner :
  production_fragment_step MmapGuard.linux_step w pid op after -> live_mutex w sid owner -> mutex_request w pid op ->
  exists next, live_mutex after sid next /\
    (forall who, owner = Some who -> who <> pid \/ op = CStep -> next = Some who).
Proof.
  intros Step Mutex Client.
  destruct (scheduled_mutex_state _ _ _ _ _ _ Step Mutex Client) as (next & Refines & Keep & Origin & Alive).
  exists next. split; [split; [exact Refines|]|exact Keep]. intros who Eq.
  destruct (Pos.eq_dec who pid) as [->|Other]; [exact (scheduled_lifetime _ _ _ _ Step (Alive Eq))|].
  destruct (Origin who Eq) as [Was|Self]; [|contradiction].
  destruct (proj2 Mutex who Was) as (p & st & Found & Active). exists p, st. split; [|exact Active].
  destruct Step as (prog & _ & Move). eapply schedule_preserves_running_peer; eassumption.
Qed.
