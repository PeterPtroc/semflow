From Coq Require Import Lia List PArith.
From compcert Require Import Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionBalances ProductionCommitSpan ProductionExecution
  ProductionMutexInterval SysV.

(* PID reuse is allowed by the kernel. A successful wait is the only
   operation which can remove a process, including a zombie. *)
Definition spawning run start finish := forall j pid child raw, start <= j < finish ->
  action_at run j <> Some (KernelEvent (ProcessAction pid (Reaped child raw))).

Local Lemma schedule_retains transition ge w pid op after child :
  schedule transition ge w pid op after -> (forall raw, op <> Reaped child raw) ->
  PTree.get child (processes after) = None -> PTree.get child (processes w) = None.
Proof.
  intros Step NoWait Missing.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Import Reduction Export]; subst.
  cbn [update_life replace_processes processes] in Missing.
  destruct (Pos.eq_dec child pid) as [->|Other]; [rewrite PTree.gss in Missing; discriminate Missing|].
  rewrite PTree.gso in Missing by exact Other. inversion Reduction; subst; try exact Missing.
  - cbn [after_fork processes] in Missing. destruct (Pos.eq_dec child child0) as [->|Ne];
      [rewrite PTree.gss in Missing; discriminate Missing|now rewrite PTree.gso in Missing].
  - cbn [after_reap replace_processes processes] in Missing. rewrite PTree.gro in Missing; [exact Missing|].
    intro Eq. subst child0. eapply NoWait. reflexivity.
Qed.

Local Lemma timed_retains transition rt op after child :
  timed_step transition rt op after -> (forall pid raw, op <> ProcessAction pid (Reaped child raw)) ->
  PTree.get child (processes (timed_process_host after)) = None ->
  PTree.get child (processes (timed_process_host rt)) = None.
Proof.
  destruct 1; cbn [timed_process_host]; intros NoWait Missing; try exact Missing.
  - destruct H0 as (prog & _ & Step). eapply schedule_retains; [exact Step| |exact Missing].
    intros raw Eq. subst prod. eapply NoWait. reflexivity.
  - cbn [update_life replace_processes processes] in Missing.
    destruct (Pos.eq_dec child pid) as [->|Other]; [rewrite PTree.gss in Missing; discriminate Missing|].
    now rewrite PTree.gso in Missing.
Qed.

Local Lemma fork_fresh transition rt parent child after :
  timed_step transition rt (ProcessAction parent (Forked child)) after ->
  PTree.get child (processes (timed_process_host rt)) = None.
Proof.
  intro Step. inversion Step; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & _ & Schedule) end.
  inversion Schedule as [w w' pid p orig fresh op l region Found Live Import Reduction Export]; subst.
  inversion Reduction; subst. assumption.
Qed.

Lemma absent_before_fork program ext call run start finish b parent child forked :
  execution program ext call run -> client_interval program b run start finish -> spawning run start finish ->
  start <= forked < finish -> action_at run forked = Some (KernelEvent (ProcessAction parent (Forked child))) ->
  forall j, start <= j <= forked -> current_process (at_state run j) child = None.
Proof.
  intros Exec Client Spawn Time Fork j [Lower Upper].
  assert (Missing : current_process (at_state run forked) child = None).
  { pose proof (proj2 Exec forked) as Step. rewrite Fork in Step. destruct Step as [_ Move]. inversion Move; subst.
    match goal with H : timed_step _ _ _ _ |- _ => pose proof (fork_fresh _ _ _ _ _ H) as Fresh end.
    unfold runtime_for in Fresh. destruct uses_shared_view in Fresh; exact Fresh. }
  clear Fork. induction Upper as [|t Upper IH]; [exact Missing|].
  apply IH; [lia|].
    pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [e|] eqn:At.
    + destruct (Client t e ltac:(lia) At) as (op & -> & _). destruct Step as [_ Move]. inversion Move; subst.
      match goal with Eq : project_kernel _ _ _ _ = _ |- _ => rewrite <- Eq in Missing end.
      lazymatch goal with H : timed_step _ _ _ _ |- _ =>
        pose proof (timed_retains _ _ _ _ child H ltac:(intros pid raw Eq; subst op;
          exact (Spawn t pid child raw ltac:(lia) At)) Missing) as Absent end.
      unfold runtime_for in Absent. destruct uses_shared_view in Absent; exact Absent.
    + now rewrite (proj1 Step) in Missing.
Qed.

Local Lemma timed_present transition rt pid op after :
  timed_step transition rt (ProcessAction pid op) after ->
  PTree.get pid (processes (timed_process_host rt)) <> None.
Proof.
  intro Step. inversion Step; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & _ & Schedule) end.
  inversion Schedule; subst. cbn [timed_process_host]. congruence.
Qed.

Theorem fork_balance program ext call run start finish b parent child forked plan :
  execution program ext call run -> client_interval program b run start finish -> spawning run start finish ->
  start <= forked < finish -> action_at run forked = Some (KernelEvent (ProcessAction parent (Forked child))) ->
  balance run start plan child (S forked) = grant plan child.
Proof.
  intros Exec Client Spawn Time Fork. rewrite <- (balance_start run start plan child). apply balance_quiet; [lia|].
  intros j batch Range Act.
  pose proof (absent_before_fork _ _ _ _ _ _ _ _ _ _ Exec Client Spawn Time Fork j ltac:(lia)) as Missing.
  pose proof (proj2 Exec j) as Step. rewrite Act in Step. destruct Step as [_ Move]. inversion Move; subst.
  match goal with H : timed_step _ _ _ _ |- _ => apply (timed_present _ _ _ _ _ H) end.
  unfold runtime_for. destruct uses_shared_view; exact Missing.
Qed.
