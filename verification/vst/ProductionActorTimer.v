From Coq Require Import Lia PArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProductionActorStack ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionLifetime ProductionMutexInterval ProductionPeer.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

Section Frames.
Context (cfg : Values.block) (i : BinNums.Z).
Local Lemma reduce_frame ge pid p w st op l next : reduce MmapGuard.linux_step ge pid p w st op l next ->
  framed ge cfg i st -> forall s, l = Running s -> framed ge cfg i s.
Proof.
  destruct 1; intros Safe s0 Eq; try discriminate Eq; injection Eq as <-.
  1: eapply frame_step; eassumption.
  1: eapply frame_call; eassumption.
  all: destruct Safe as [A|[E _]]; [exact A|discriminate E].
Qed.

Definition tracking ge pid rt :=
  (forall p st, PTree.get pid (processes (timed_process_host rt)) = Some p -> life p = Running st -> framed ge cfg i st) /\
  (forall req, PTree.get pid (pending_sleeps rt) = Some req -> anchored ge cfg i (continuation req)).

Local Lemma timer_frame program pid rt op after : ProgramLink.linked = Some program ->
  timed_step MmapGuard.linux_step rt op after -> timed_actor op = Some pid -> tracking (globalenv program) pid rt ->
  tracking (globalenv program) pid after.
Proof.
  intros Linked Step. destruct Step as [m now requests future Later
    |m now requests action who next Idle (prog & Link & Schedule)
    |m now requests who p st memory req Idle At Live Import Enter
    |m now requests who p st memory req wake next region Waiting At Live Import Wake Export];
    intro Own; try discriminate Own; injection Own as ->; unfold tracking; cbn [timed_process_host pending_sleeps];
    intros (Safe & Timer).
  - assert (prog = program) as -> by congruence.
    destruct Schedule as [w reduced self proc source sync event result view Here Active Imported Reduction Written].
    specialize (Safe proc source Here Active).
    assert (Synced : framed (globalenv program) cfg i (with_mem source sync)) by (destruct source; exact Safe).
    pose proof (reduce_frame _ _ _ _ _ _ _ _ Reduction Synced) as Post.
    split; [|exact Timer].
    intros p st Found. cbn [update_life replace_processes processes] in Found. rewrite PTree.gss in Found.
    injection Found as <-. exact (Post st).
  - split; [exact Safe|]. intros r Found. rewrite PTree.gss in Found.
    injection Found as <-. specialize (Safe p st At Live).
    assert (Synced : framed (globalenv program) cfg i (with_mem st memory)) by (destruct st; exact Safe).
    clear Safe. revert Synced. generalize dependent (with_mem st memory). intros s Sleep. destruct Sleep.
    intros [A|[E _]]; [exact A|discriminate E].
  - split.
    + intros q s Found. cbn [update_life replace_processes processes] in Found. rewrite PTree.gss in Found.
      injection Found as <-. cbn [life]. intros Eq. injection Eq as <-. destruct Wake; exact (Timer req Waiting).
    + intros r Found. rewrite PTree.grs in Found. discriminate Found.
Qed.

Local Lemma advance_frame points program s op after pid : ProgramLink.linked = Some program ->
  production_step program (linux points) s (KernelEvent op) after ->
  ProductionWorkerBase.running_at pid s -> tracking (globalenv program) pid (runtime s) ->
  tracking (globalenv program) pid (runtime after).
Proof.
  intros Linked Step (p & st & Here & Live) Safe.
  destruct (timed_actor op) as [who|] eqn:Actor;
    [destruct (Pos.eq_dec who pid) as [->|Other]|].
  { inversion Step; subst. match goal with H : timed_step _ _ _ _ |- _ =>
      apply (timer_frame program pid _ _ _ Linked H Actor) end.
    unfold runtime_for. destruct uses_shared_view; exact Safe. }
  all: assert (Away : timed_actor op <> Some pid) by congruence;
    destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Away Here Live) as (Found & Timer);
    split;
    [intros q t At Active; change (current_process after pid = Some q) in At;
     assert (q = p) as -> by congruence; exact (proj1 Safe p t Here Active)
    |intros r Wait; rewrite Timer in Wait; exact (proj2 Safe r Wait)].
Qed.

Theorem frame_interval points program call run pid parent ep b base c born target :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  client_interval program b run born target -> born <= target -> live_through run pid born target ->
  at_control pid parent ep b base c (at_state run born) -> (forall m, framed (globalenv program) cfg i (c m)) ->
  tracking (globalenv program) pid (runtime (at_state run target)).
Proof.
  intros Linked Exec Client Time Alive (old & bytes & m & At & Idle & _) Check.
  induction Time as [|t Bound IH].
    - split.
      + intros p st Found. change (current_process (at_state run born) pid = Some p) in Found.
        rewrite At in Found. injection Found as <-. cbn [life]. intros Eq. injection Eq as <-. apply Check.
      + intros req Wait. rewrite Idle in Wait. discriminate Wait.
    - specialize (IH ltac:(intros j e B; apply Client; lia) ltac:(intros j B; apply Alive; lia)).
      pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [e|] eqn:Act.
      + destruct (Client t e ltac:(lia) Act) as (op & -> & _).
        exact (advance_frame _ _ _ _ _ _ Linked (proj2 Step) (Alive t ltac:(lia)) IH).
      + now rewrite (proj1 Step).
Qed.
End Frames.
