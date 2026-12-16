From Coq Require Import List ZArith Lia.
From compcert Require Import Integers Maps.
From SemFlow Require Import Protocol SysV ProcessCore TraceMutex.

Local Open Scope Z_scope.

Inductive acquire_batch : list SemOp -> Prop :=
| AcquireLock : acquire_batch lock_batch
| AcquirePut t : acquire_batch (begin_put_batch t)
| AcquireGet t : acquire_batch (begin_get_batch t).

Inductive release_batch : list SemOp -> Prop :=
| ReleaseUnlock : release_batch unlock_batch
| ReleasePublish t n : release_batch (publish_batch t n)
| ReleaseGet t : release_batch (finish_get_batch t).

Definition mutex_credit (owner : option positive) pid : Z :=
  match owner with Some who => if Pos.eq_dec who pid then 1 else 0 | None => 0 end.

(* The System V set has no owner field. A successful decrement records
   ownership in the caller's SEM_UNDO adjustment. *)
Definition mutex_refines w sid (owner : option positive) : Prop :=
  exists values, semaphore_set w = Some (sid, values) /\ set_in_range values /\
    mutex values = (match owner with Some _ => 0 | None => 1 end) /\
    forall pid, mutex (adjustment w pid) = mutex_credit owner pid.

Local Lemma acquire_effect batch values undo :
  acquire_batch batch ->
  mutex (sum_batch batch values) = mutex values - 1 /\
  mutex (undo_batch batch undo) = mutex undo + 1.
Proof. destruct 1 as [|[]|[]]; cbn; split; lia. Qed.

Local Lemma release_effect batch values undo :
  release_batch batch ->
  mutex (sum_batch batch values) = mutex values + 1 /\
  mutex (undo_batch batch undo) = mutex undo - 1.
Proof. destruct 1 as [|[] n|[]]; cbn; split; lia. Qed.

Local Lemma semop_preserves_peers w pid batch result w' peer :
  clight_production_fragment w pid (SemopEnded batch result) w' -> peer <> pid ->
  adjustment w' peer = adjustment w peer.
Proof.
  intros (prog & _ & Step) Other. inversion Step; subst.
  match goal with Red : reduce _ _ _ _ _ _ (SemopEnded _ _) _ _ |- _ => inversion Red; subst end.
  unfold adjustment. cbn [update_life replace_processes after_semop adjustments].
  now rewrite PTree.gso.
Qed.

Theorem mutex_acquire_simulates w sid owner pid batch w' :
  mutex_refines w sid owner -> acquire_batch batch ->
  clight_production_fragment w pid (SemopEnded batch Committed) w' ->
  owner = None /\ mutex_refines w' sid (Some pid) /\ mapping w' = mapping w.
Proof.
  intros (values & SetAt & Bounds & Counter & Credit) Batch Step.
  destruct (production_batch_commit _ _ _ _ _ _ _ Step SetAt) as (After & Checked & Undo).
  destruct (acquire_effect _ values (adjustment w pid) Batch) as (Delta & DeltaUndo).
  pose proof (checked_batch_range _ _ _ Checked Bounds) as Range.
  pose proof (Range Mutex) as Nonneg.
  change (in_sem_range (mutex (sum_batch batch values))) in Nonneg.
  unfold in_sem_range in Nonneg. rewrite Delta in Nonneg.
  destruct owner as [who|]; [lia |]. split; [reflexivity |]. split.
  - exists (sum_batch batch values). split; [exact After |]. split; [exact Range |].
    split; [lia |]. intro peer. unfold mutex_credit at 1.
    destruct (Pos.eq_dec pid peer) as [<-|Other].
    + rewrite Undo, DeltaUndo, Credit. reflexivity.
    + rewrite (semop_preserves_peers _ _ _ _ _ _ Step) by congruence. apply Credit.
  - destruct Step as (prog & _ & Step). eapply committed_semop_preserves_mapping; exact Step.
Qed.

(* System V allows positive semop by other callers. The actual C client
   must prove it holds the mutex before publication or explicit unlock. *)
Theorem mutex_release_simulates w sid pid batch w' :
  mutex_refines w sid (Some pid) -> release_batch batch ->
  clight_production_fragment w pid (SemopEnded batch Committed) w' ->
  mutex_refines w' sid None /\ mapping w' = mapping w.
Proof.
  intros (values & SetAt & Bounds & Counter & Credit) Batch Step.
  destruct (production_batch_commit _ _ _ _ _ _ _ Step SetAt) as (After & Checked & Undo).
  destruct (release_effect _ values (adjustment w pid) Batch) as (Delta & DeltaUndo).
  split.
  - exists (sum_batch batch values). split; [exact After |]. split.
    + eapply checked_batch_range; eassumption.
    + split; [lia |]. intro peer. specialize (Credit peer). unfold mutex_credit in *.
      destruct (Pos.eq_dec pid peer) as [<-|Other].
      * now rewrite Undo, DeltaUndo, Credit.
      * rewrite (semop_preserves_peers _ _ _ _ _ _ Step) by congruence. exact Credit.
  - destruct Step as (prog & _ & Step). eapply committed_semop_preserves_mapping; exact Step.
Qed.

Theorem mutex_failed_semop_stutters w sid owner pid batch result w' :
  mutex_refines w sid owner -> result <> Committed ->
  clight_production_fragment w pid (SemopEnded batch result) w' ->
  mutex_refines w' sid owner.
Proof.
  intros (values & SetAt & Bounds & Counter & Credit) Failed Step.
  pose proof (fun peer => semop_preserves_peers _ _ _ _ _ peer Step) as Peer.
  destruct Step as (prog & _ & Schedule).
  inversion Schedule; subst.
  match goal with Red : reduce _ _ _ _ _ _ (SemopEnded _ _) _ _ |- _ =>
    destruct (reduction_semop_atomic _ _ _ _ _ _ _ _ _ _ Red)
      as (id & old & new & Old & New & _ & Failure)
  end.
  assert (id = sid /\ old = values) as [-> ->] by (split; congruence).
  destruct (Failure Failed) as [-> Undo].
  exists values. split; [exact New |]. split; [exact Bounds |]. split; [exact Counter |].
  intro peer. destruct (Pos.eq_dec peer pid) as [->|Other].
  - match type of Undo with adjustment ?reduced pid = _ =>
      change (mutex (adjustment reduced pid) = mutex_credit owner pid)
    end. now rewrite Undo.
  - rewrite Peer by exact Other. apply Credit.
Qed.

(* The successful kernel reply retains the actual continuation and the
   memory imported by the scheduler. No memory write is attributed to
   the semaphore operation itself. *)
Theorem committed_semop_resumes_synced w pid batch w' pr s :
  clight_production_fragment w pid (SemopEnded batch Committed) w' ->
  PTree.get pid (processes w) = Some pr -> life pr = Running s ->
  exists k mem,
    import_shared (mapping w) (state_mem s) = Some mem /\
    PTree.get pid (processes w') =
      Some (process (parent_pid pr) (errno_cell pr) (Running (Clight.Returnstate (int_arg 0) k mem))).
Proof.
  intros (prog & _ & Step) Present Live.
  inversion Step as [before reduced self proc original synchronized event next region At RunningAt Import Reduce Export]; subst.
  assert (proc = pr) as -> by congruence.
  assert (original = s) as -> by congruence.
  inversion Reduce; subst.
  match goal with Eq : errno_after_semop _ _ Committed _ _ |- _ => cbn [errno_after_semop] in Eq; subst end.
  assert (state_mem (with_mem s synchronized) = synchronized) as Synced by now destruct s.
  match goal with Eq : _ = with_mem s synchronized |- _ =>
    apply (f_equal state_mem) in Eq; rewrite Synced in Eq; cbn [state_mem syscall] in Eq; subst
  end.
  eexists _, _. split; [exact Import |]. apply PTree.gss.
Qed.
