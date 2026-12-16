From Coq Require Import Lia PArith.
From compcert Require Import Clight Maps Memory.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionCFrame
  ProductionConcurrentFork ProductionExecution ProductionLockedView ProductionMutexInterval
  ProductionMutexSchedule ProductionPeer ProductionTimedFrame.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink SharedProjection.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Only a process's own request can give it a mutex adjustment. *)
Local Lemma earlier_holder ge w pid action next who :
  schedule MmapGuard.linux_step ge w pid action next -> pid <> who -> holds next who -> holds w who.
Proof.
  intros Move Other. destruct Move as [w w' pid p st m op l region Proc Run Read Red Export].
  unfold holds, adjustment. cbn [update_life replace_processes adjustments].
  inversion Red; subst; cbn [after_fork exit_semantics after_reap replace_processes after_semop
    replace_mapping replace_set adjustments]; try solve [auto].
  all: try rewrite PTree.gempty; try rewrite PTree.gro by congruence; try rewrite PTree.gso by congruence;
    try solve [auto|intro Impossible; discriminate Impossible].
  destruct (Pos.eq_dec who child) as [->|Ne]; [rewrite PTree.grs; intro Impossible; discriminate Impossible|now rewrite PTree.gro].
Qed.

Local Lemma earlier_timed rt op next pid : timed_step MmapGuard.linux_step rt op next ->
  timed_actor op <> Some pid -> holds (timed_process_host next) pid -> holds (timed_process_host rt) pid.
Proof.
  destruct 1; cbn [timed_actor timed_process_host]; intros Other Held; try exact Held.
  match goal with Move : production_fragment_step _ _ _ _ _ |- _ => destruct Move as (prog & Link & Step) end.
  eapply earlier_holder; [exact Step|congruence|exact Held].
Qed.

Lemma earlier_owner program ext s op after pid : production_step program ext s (KernelEvent op) after ->
  event_process (KernelEvent op) <> Some pid -> holds (host_of after) pid -> holds (host_of s) pid.
Proof.
  intros Step Other Held. inversion Step as [before event next Timed| | |]; subst.
  assert (Different : timed_actor op <> Some pid) by (destruct op; exact Other).
  unfold runtime_for in Timed. destruct (uses_shared_view s (timed_actor op));
    exact (earlier_timed _ _ _ pid Timed Different Held).
Qed.

Theorem unselected_view points program call run i j pid b n sid owner :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> i <= j ->
  attached_backing (at_state run i) b n -> live_mutex (host_of (at_state run i)) sid owner ->
  client_interval program b run i j -> not_selected run pid i j -> holds (host_of (at_state run j)) pid ->
  visible_mapping (at_state run j) (Some pid) = visible_mapping (at_state run i) (Some pid).
Proof.
  intros Link Exec Bound Back Live Client Wait Held.
  assert (First : holds (host_of (at_state run i)) pid).
  { induction Bound as [|t Bound IH]; [exact Held|]. apply IH;
      [intros k e Range; apply Client; lia|intros k e Range; apply Wait; lia|].
    pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Act.
    - destruct (Client t event ltac:(lia) Act) as (op & -> & _).
      exact (earlier_owner _ _ _ _ _ pid (proj2 Step) (Wait t _ ltac:(lia) Act) Held).
    - now rewrite (proj1 Step) in Held. }
  apply (holds_iff _ _ _ _ (proj1 Live)) in First. subst owner.
  pose proof (proj2 (owner_protected_view _ _ _ _ _ _ _ _ _ _ Link Exec Back Live Client)) as Same.
  clear Held. induction Bound as [|t Bound IH]; [reflexivity|]. transitivity (visible_mapping (at_state run t) (Some pid)).
  - pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Act.
    + exact (Same t event ltac:(lia) ltac:(intros k e Range A Sel; contradiction (Wait k e ltac:(lia) A Sel))
        Act (Wait t _ ltac:(lia) Act)).
    + now rewrite (proj1 Step).
  - apply IH; intros k e Range; [apply Client|apply Wait|apply Same]; lia.
Qed.

Lemma unselected_archive points program call run i pid p st b n :
  current_process (at_state run i) pid = Some p -> life p = Running st ->
  attached_backing (at_state run i) b n -> execution program (linux points) call run ->
  exists P, P (at_state run i) /\ (forall s event s', P s -> production_step program (linux points) s event s' ->
    event_process event <> Some pid -> P s') /\ (forall s, P s -> replay_context s pid (at_state run i)).
Proof.
  intros Found Run (Attached & (bytes & Map & _) & _) Exec.
  assert (View : visible_mapping (at_state run i) (Some pid) = Some (shared_view b bytes)).
  { unfold visible_mapping,uses_shared_view. now rewrite Attached. }
  exists (fun s => current_process s pid = Some p /\
    PTree.get pid (pending_sleeps (runtime s)) = PTree.get pid (pending_sleeps (runtime (at_state run i))) /\
    exists now, visible_mapping s (Some pid) = Some (shared_view b now) /\ length bytes = length now).
  split; [split; [exact Found|split; [reflexivity|now exists bytes]]|]. split.
  - intros s event s' (Proc & Pending & now & Seen & Len) Step Other.
    destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Other Proc Run) as [After Sleep].
    destruct (linux_step_frames_peer_backing _ _ _ _ _ _ _ _ Step Other Proc Run _ _ Seen) as (next & Back & Same).
    split; [exact After|]. split; [congruence|exists next; now split; [|congruence]].
  - intros s (Proc & Pending & now & Seen & Len). split; [congruence|]. split; [congruence|].
    intros a old Here. rewrite Seen in Here. injection Here as <- <-. exists bytes. now split.
Qed.
