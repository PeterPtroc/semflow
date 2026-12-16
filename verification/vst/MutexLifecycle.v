From Coq Require Import ZArith Lia.
From compcert Require Import Maps.
From SemFlow Require Import Protocol SysV ProcessCore ProcessMutex.

Local Open Scope Z_scope.

Theorem configured_mutex_is_free w pid values w' :
  clight_production_fragment w pid (SemaphoreConfigured values) w' -> mutex values = 1 ->
  exists sid, mutex_refines w' sid None.
Proof.
  intros (program & Linked & Step) Free.
  inversion Step as [x reduced who p before synced event next region At Live Import Reduce Export]; subst.
  inversion Reduce; subst. eexists. exists values. split; [reflexivity |].
  split; [eassumption |]. split; [exact Free |].
  intro peer. unfold adjustment. cbn [update_life replace_processes replace_set adjustments].
  now rewrite PTree.gempty.
Qed.

Local Lemma same_mutex_bookkeeping w w' sid owner :
  semaphore_set w' = semaphore_set w -> adjustments w' = adjustments w ->
  mutex_refines w sid owner -> mutex_refines w' sid owner.
Proof.
  intros SetUnchanged Ledger (values & HasSet & Bounds & Counter & Credit).
  exists values. split; [congruence |]. split; [exact Bounds |]. split; [exact Counter |].
  intro p. unfold adjustment at 1. rewrite Ledger. apply Credit.
Qed.

Theorem mutex_survives_c_step w pid w' sid owner :
  mutex_refines w sid owner -> clight_production_fragment w pid CStep w' ->
  mutex_refines w' sid owner.
Proof.
  intros Refines (program & Linked & Step).
  inversion Step as [x reduced who p before synced event next region At Live Import Reduce Export]; subst.
  inversion Reduce; subst; eapply same_mutex_bookkeeping; try reflexivity; exact Refines.
Qed.

Theorem mutex_survives_fork w pid child w' sid owner :
  mutex_refines w sid owner ->
  (forall who, owner = Some who -> exists p, PTree.get who (processes w) = Some p) ->
  clight_production_fragment w pid (Forked child) w' ->
  mutex_refines w' sid owner /\ adjustment w' child = zero_adj.
Proof.
  intros (values & HasSet & Bounds & Counter & Credit) Registered (program & Linked & Step).
  inversion Step as [x reduced who p before synced event next region At Live Import Reduce Export]; subst.
  inversion Reduce; subst.
  assert (mutex_credit owner child = 0) as ChildCredit.
  { destruct owner as [holder|]; [|reflexivity]. unfold mutex_credit.
    destruct (Pos.eq_dec holder child) as [->|Other]; [|reflexivity].
    destruct (Registered _ eq_refl) as (registered & AtChild). congruence. }
  split.
  - exists values. split; [exact HasSet |]. split; [exact Bounds |]. split; [exact Counter |].
    intro peer. unfold adjustment at 1. cbn [update_life replace_processes after_fork adjustments].
    destruct (Pos.eq_dec peer child) as [->|Other].
    + rewrite PTree.grs, ChildCredit. reflexivity.
    + rewrite PTree.gro by exact Other. apply Credit.
  - unfold adjustment. cbn [update_life replace_processes after_fork adjustments]. now rewrite PTree.grs.
Qed.

Definition mutex_owner_after_exit owner pid :=
  match owner with Some holder => if Pos.eq_dec holder pid then None else owner | None => None end.

Local Lemma credit_after_exit owner pid peer :
  mutex_credit (mutex_owner_after_exit owner pid) peer =
    if Pos.eq_dec peer pid then 0 else mutex_credit owner peer.
Proof.
  destruct owner as [holder|]; cbn [mutex_owner_after_exit].
  - destruct (Pos.eq_dec holder pid) as [->|Different]; cbn [mutex_credit];
      repeat destruct Pos.eq_dec; try reflexivity; congruence.
  - destruct (Pos.eq_dec peer pid); reflexivity.
Qed.

Local Lemma counter_after_exit owner pid old :
  old = (match owner with Some _ => 0 | None => 1 end) ->
  Z.max 0 (old + mutex_credit owner pid) =
    match mutex_owner_after_exit owner pid with Some _ => 0 | None => 1 end.
Proof.
  destruct owner as [holder|]; intros ->; cbn [mutex_credit mutex_owner_after_exit];
    try destruct Pos.eq_dec; reflexivity.
Qed.

(* Linux applies the exiting process's adjustment and drops its ledger.
   The non-mutex reservations and the published region follow the core
   syscall rule, including when a worker dies with an unfinished operation. *)
Theorem mutex_exit_applies_callers_undo w pid code w' sid owner :
  mutex_refines w sid owner -> clight_production_fragment w pid (Exited code) w' ->
  mutex_refines w' sid (mutex_owner_after_exit owner pid) /\
  mapping w' = mapping w /\ adjustment w' pid = zero_adj.
Proof.
  intros (values & HasSet & Bounds & Counter & Credit) (program & Linked & Step).
  inversion Step as [x reduced who p before synced event next region At Live Import Reduce Export]; subst.
  inversion Reduce; subst.
  cbn [reconcile exit_semantics mapping] in Export. injection Export as <-.
  split; [|split; [reflexivity | unfold adjustment; cbn [update_life replace_processes exit_semantics adjustments]; now rewrite PTree.grs]].
  exists (sem_set values Mutex (Z.max 0 (mutex values + mutex (adjustment w pid)))).
  split.
  - cbn [update_life replace_processes exit_semantics semaphore_set]. now rewrite HasSet.
  - pose proof (counter_after_exit owner pid _ Counter) as New. rewrite <- Credit in New.
    split.
    + intro key. destruct key; cbn [sem_get sem_set].
      * rewrite New. destruct (mutex_owner_after_exit owner pid); split; compute; congruence.
      * exact (Bounds Empty).
      * exact (Bounds QuotaA).
      * exact (Bounds QuotaB).
      * exact (Bounds ReadyA).
      * exact (Bounds ReadyB).
    + split; [exact New |]. intro peer. rewrite credit_after_exit.
      unfold adjustment at 1. cbn [update_life replace_processes exit_semantics adjustments].
      destruct (Pos.eq_dec peer pid) as [->|Other]; [now rewrite PTree.grs |].
      rewrite PTree.gro by exact Other. apply Credit.
Qed.
