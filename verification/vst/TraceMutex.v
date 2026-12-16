From Coq Require Import ZArith Lia List.
From compcert Require Import Integers Maps.
From SemFlow Require Import Protocol SysV ProcessCore.
Local Open Scope Z_scope.

(* REQ, DONE and REAP can use MUTEX without reserving any buffer credit.
   A concrete trace owner holds the mutex on behalf of an abstract state
   whose protocol mutex is idle. Which C call acquires it is a separate
   control-flow obligation. *)
Definition trace_permits (held : option positive) m :=
  match held with None => m | Some _ => sem_set m Mutex 0 end.
Definition trace_mutex_refines {Job} sid held w (s : @State Job) :=
  semaphore_set w = Some (sid, trace_permits held (permits s)) /\
  match held with
  | None => True
  | Some pid => mutex (permits s) = 1 /\ mutex (adjustment w pid) = 1
  end.

Lemma production_batch_commit transition w pid batch w' sid m :
  production_fragment_step transition w pid (SemopEnded batch Committed) w' ->
  semaphore_set w = Some (sid, m) ->
  semaphore_set w' = Some (sid, sum_batch batch m) /\
  checked_batch batch m = Some (sum_batch batch m) /\
  adjustment w' pid = undo_batch batch (adjustment w pid).
Proof.
  intros [pr [_ S]] SetAt. inversion S; subst.
  match goal with R : reduce _ _ _ _ _ _ (SemopEnded _ _) _ _ |- _ => inversion R; subst end.
  match goal with H : semaphore_set w = Some _ |- _ => rewrite SetAt in H; inversion H; subst; clear H end.
  match goal with F : semop_finish _ _ _ Committed _ _ |- _ => inversion F; subst end.
  match goal with Check : checked_batch _ _ = Some _ |- _ =>
    let Exact := fresh "Exact" in pose proof (checked_batch_exact _ _ _ Check) as Exact; subst
  end.
  cbn [update_life replace_processes after_semop semaphore_set].
  unfold adjustment at 1.
  cbn [update_life replace_processes after_semop adjustments]. rewrite PTree.gss. auto.
Qed.

Lemma same_mutex_means_same_set m : sem_set m Mutex (mutex m) = m.
Proof. now destruct m. Qed.

Theorem trace_mutex_acquire {Job} transition sid w pid w' (s : @State Job) :
  trace_mutex_refines sid None w s -> mutex (permits s) <= 1 -> mutex (adjustment w pid) = 0 ->
  production_fragment_step transition w pid (SemopEnded lock_batch Committed) w' ->
  trace_mutex_refines sid (Some pid) w' s.
Proof.
  intros [SetAt _] Upper Adj Step.
  destruct (production_batch_commit _ _ _ _ _ _ _ Step SetAt) as (After & Checked & Undo).
  unfold trace_permits in *; cbn in SetAt.
  cbn [lock_batch checked_batch run_op adjust sem_key sem_delta sem_set sem_get mutex] in Checked.
  destruct (range_check (mutex (permits s) + -1)) eqn:Range; [|discriminate].
  apply range_check_spec in Range. unfold in_sem_range in Range.
  assert (mutex (permits s) = 1) as Idle by lia.
  split.
  - rewrite After. unfold sum_batch, lock_batch. cbn [fold_left]. unfold run_op, adjust. cbn [sem_key sem_delta sem_get].
    now rewrite Idle.
  - split; [exact Idle |]. rewrite Undo. unfold undo_batch, lock_batch.
    cbn [fold_left undo_step undo_on_exit adjust sem_key sem_delta sem_get sem_set mutex]. now rewrite Adj.
Qed.

Theorem trace_mutex_release {Job} transition sid w pid w' (s : @State Job) :
  trace_mutex_refines sid (Some pid) w s ->
  production_fragment_step transition w pid (SemopEnded unlock_batch Committed) w' ->
  trace_mutex_refines sid None w' s /\ mutex (adjustment w' pid) = 0.
Proof.
  intros [SetAt [Idle Adj]] Step.
  destruct (production_batch_commit _ _ _ _ _ _ _ Step SetAt) as (After & _ & Undo).
  unfold trace_permits in *; cbn in SetAt.
  split.
  - split; [|exact I]. rewrite After. unfold sum_batch, unlock_batch.
    destruct (permits s) as [mu emp qa qb ra rb]. cbn in Idle. subst mu. reflexivity.
  - rewrite Undo. unfold undo_batch, unlock_batch.
    cbn [fold_left undo_step undo_on_exit adjust sem_key sem_delta sem_get sem_set mutex]. now rewrite Adj.
Qed.

Theorem trace_mutex_c_step {Job} transition sid held w pid w' (s : @State Job) :
  trace_mutex_refines sid held w s ->
  production_fragment_step transition w pid CStep w' -> trace_mutex_refines sid held w' s.
Proof.
  intros Rel [pr [_ S]]. inversion S; subst.
  match goal with R : reduce _ _ _ _ _ _ CStep _ _ |- _ => inversion R; subst end;
    exact Rel.
Qed.

Theorem trace_mutex_blocks_protocol_acquire {Job} transition sid held w caller w' (s : @State Job) t (a : @Action Job) :
  trace_mutex_refines sid (Some held) w s -> set_in_range (permits s) -> lock_delta a = 1 ->
  ~ production_fragment_step transition w caller (SemopEnded (sync_batch t a) Committed) w'.
Proof.
  intros [SetAt _] Bounds Acquire Step.
  destruct (production_batch_commit _ _ _ _ _ _ _ Step SetAt) as (_ & Checked & _).
  cbn [trace_permits] in *.
  assert (set_in_range (sem_set (permits s) Mutex 0)) as Concrete.
  { intro k. destruct k; [unfold in_sem_range, semvmx; cbn; lia | ..];
      try exact (Bounds Empty); try exact (Bounds QuotaA); try exact (Bounds QuotaB);
      try exact (Bounds ReadyA); try exact (Bounds ReadyB). }
  pose proof (checked_batch_range _ _ _ Checked Concrete Mutex) as Bad.
  rewrite batch_deltas_match in Bad. unfold apply_batch, in_sem_range in Bad.
  destruct t; cbn [sem_get mutex sem_set] in Bad; lia.
Qed.

(* The application proof must supply LocalStep at the actual log update.
   With that premise, the intermediate concrete mutex value is compatible
   with the logged abstract action, whose own semaphore delta is zero. *)
Theorem trace_mutex_allows_log_action {Job} sid pid w (s : @State Job) t (a : @Action Job) l :
  trace_mutex_refines sid (Some pid) w s -> nonnegative (permits s) ->
  needs_log_lock a -> LocalStep (select t s) a l ->
  exists s', Step s t a s' /\ trace_mutex_refines sid (Some pid) w s'.
Proof.
  intros Rel Bounds Logged Local. destruct Rel as [SetAt [Idle Adj]].
  pose proof (logged_actions_have_no_batch t a Logged) as Unchanged.
  pose proof (batch_deltas_match t a (permits s)) as Delta.
  rewrite Unchanged in Delta. change (permits s = apply_batch t a (permits s)) in Delta.
  exists (replace_lane t s l (apply_batch t a (permits s))). split.
  - constructor; [exact Local | intros _; exact Idle | now rewrite <- Delta].
  - rewrite <- Delta. destruct t; exact (conj SetAt (conj Idle Adj)).
Qed.

Theorem trace_mutex_exit_undo {Job} transition sid w pid w' code (s : @State Job) :
  trace_mutex_refines sid (Some pid) w s ->
  production_fragment_step transition w pid (Exited code) w' ->
  trace_mutex_refines sid None w' s /\ adjustment w' pid = zero_adj.
Proof.
  intros [SetAt [Idle Adj]] [pr [_ S]]. inversion S; subst.
  match goal with R : reduce _ _ _ _ _ _ (Exited _) _ _ |- _ => inversion R; subst end.
  cbn [trace_permits] in SetAt. split.
  - split; [|exact I]. cbn [update_life replace_processes exit_semantics semaphore_set].
    rewrite SetAt. cbn [option_map mutex sem_set]. rewrite Adj.
    destruct (permits s) as [mu emp qa qb ra rb]. cbn in Idle. subst mu. reflexivity.
  - unfold adjustment at 1. cbn [update_life replace_processes exit_semantics adjustments]. now rewrite PTree.grs.
Qed.
