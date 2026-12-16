From Coq Require Import Lia PArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ClightCallRegion ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionLifetime ProductionMutexInterval ProductionPeer.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

Local Lemma reduce_region ge pid p w st op l next : reduce MmapGuard.linux_step ge pid p w st op l next ->
  in_region ge st -> (forall child, op <> Forked child) /\ (forall s, l = Running s -> in_region ge s).
Proof.
  destruct 1; intro Safe; try solve [destruct Safe as (d & [|] & Test & _); destruct d; discriminate Test];
    split; [intros child' Eq; discriminate Eq| ..]; intros s0 Eq; try discriminate Eq; injection Eq as <-.
  1: eapply region_step; eassumption.
  1: eapply region_call; eassumption.
  all: destruct Safe as (d & [|] & Test & Ret); [destruct d; discriminate Test|exact (Ret eq_refl)].
Qed.

Definition confined ge pid rt :=
  (forall p st, PTree.get pid (processes (timed_process_host rt)) = Some p -> life p = Running st -> in_region ge st) /\
  (forall req, PTree.get pid (pending_sleeps rt) = Some req -> return_site ge (continuation req)).

Local Lemma timer_region program pid rt op after : ProgramLink.linked = Some program ->
  timed_step MmapGuard.linux_step rt op after -> timed_actor op = Some pid -> confined (globalenv program) pid rt ->
  (forall child, op <> ProcessAction pid (Forked child)) /\ confined (globalenv program) pid after.
Proof.
  intros Linked Step. destruct Step as [m now requests future Later
    |m now requests action who next Idle (prog & Link & Schedule)
    |m now requests who p st memory req Idle At Live Import Enter
    |m now requests who p st memory req wake next region Waiting At Live Import Wake Export];
    intro Own; try discriminate Own; injection Own as ->; unfold confined; cbn [timed_process_host pending_sleeps];
    intros (Safe & Timer).
  - assert (prog = program) as -> by congruence.
    destruct Schedule as [w reduced self proc source sync event result view Here Active Imported Reduction Written].
    specialize (Safe proc source Here Active).
    assert (Synced : in_region (globalenv program) (with_mem source sync)) by (destruct source; exact Safe).
    destruct (reduce_region _ _ _ _ _ _ _ _ Reduction Synced) as (Other & Post).
    split; [intros child Eq; injection Eq as Eq; now apply (Other child)|]. split; [|exact Timer].
    intros p st Found. cbn [update_life replace_processes processes] in Found. rewrite PTree.gss in Found.
    injection Found as <-. exact (Post st).
  - split; [intros child Eq; discriminate Eq|]. split; [exact Safe|]. intros r Found. rewrite PTree.gss in Found.
    injection Found as <-. specialize (Safe p st At Live).
    assert (Synced : in_region (globalenv program) (with_mem st memory)) by (destruct st; exact Safe).
    clear Safe. revert Synced. generalize dependent (with_mem st memory). intros s Sleep. destruct Sleep.
    intros (d & [|] & Test & Ret); [destruct d; discriminate Test|exact (Ret eq_refl)].
  - split; [intros child Eq; discriminate Eq|]. split.
    + intros q s Found. cbn [update_life replace_processes processes] in Found. rewrite PTree.gss in Found.
      injection Found as <-. cbn [life]. intros Eq. injection Eq as <-. destruct Wake; exact (Timer req Waiting).
    + intros r Found. rewrite PTree.grs in Found. discriminate Found.
Qed.

Local Lemma advance_region points program s op after pid : ProgramLink.linked = Some program ->
  production_step program (linux points) s (KernelEvent op) after ->
  ProductionWorkerBase.running_at pid s -> confined (globalenv program) pid (runtime s) ->
  (forall child, op <> ProcessAction pid (Forked child)) /\ confined (globalenv program) pid (runtime after).
Proof.
  intros Linked Step (p & st & Here & Live) Safe.
  destruct (timed_actor op) as [who|] eqn:Actor;
    [destruct (Pos.eq_dec who pid) as [->|Other]|].
  { inversion Step; subst. match goal with H : timed_step _ _ _ _ |- _ =>
      apply (timer_region program pid _ _ _ Linked H Actor) end.
    unfold runtime_for. destruct uses_shared_view; exact Safe. }
  all: assert (Away : timed_actor op <> Some pid) by congruence;
    destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Away Here Live) as (Found & Timer);
    split; [intros child Eq; subst op; contradiction (Away eq_refl)|]; split;
    [intros q t At Active; change (current_process after pid = Some q) in At;
     assert (q = p) as -> by congruence; exact (proj1 Safe p t Here Active)
    |intros r Wait; rewrite Timer in Wait; exact (proj2 Safe r Wait)].
Qed.

Theorem region_excludes_fork points program call run pid parent ep b base c born target child :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  client_interval program b run born target -> born <= target -> live_through run pid born target ->
  at_control pid parent ep b base c (at_state run born) -> (forall m, in_region (globalenv program) (c m)) ->
  action_at run target <> Some (KernelEvent (ProcessAction pid (Forked child))).
Proof.
  intros Linked Exec Client Time Alive (old & bytes & m & At & Idle & _) Check.
  assert (Safe : confined (globalenv program) pid (runtime (at_state run target))).
  { induction Time as [|t Bound IH].
    - split.
      + intros p st Found. change (current_process (at_state run born) pid = Some p) in Found.
        rewrite At in Found. injection Found as <-. cbn [life]. intros Eq. injection Eq as <-. apply Check.
      + intros req Wait. rewrite Idle in Wait. discriminate Wait.
    - specialize (IH ltac:(intros j e B; apply Client; lia) ltac:(intros j B; apply Alive; lia)).
      pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [e|] eqn:Act.
      + destruct (Client t e ltac:(lia) Act) as (op & -> & _).
        exact (proj2 (advance_region _ _ _ _ _ _ Linked (proj2 Step) (Alive t ltac:(lia)) IH)).
      + now rewrite (proj1 Step). }
  intro Act. pose proof (proj2 Exec target) as Step. rewrite Act in Step.
  exact (proj1 (advance_region _ _ _ _ _ _ Linked (proj2 Step) (Alive target ltac:(lia)) Safe) child eq_refl).
Qed.
