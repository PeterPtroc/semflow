From Coq Require Import Lia PArith.
From compcert Require Import Clight Maps Memory Values.
From SemFlow Require Import ClightStackPrivate ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionLifetime ProductionMutexInterval ProductionPeer ProductionWorkerBase.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Section Preservation.
Context (select : function -> Prop) (a : block).
Local Notation safe := (apart_stack select a).
Local Notation saved := (apart_cont select a).

Local Lemma stack_reduce ge pid p w st op l next : reduce MmapGuard.linux_step ge pid p w st op l next ->
  Mem.valid_block (state_mem st) a -> safe st -> forall s, l = Running s -> safe s.
Proof.
  destruct 1; intros Valid Safe s0 Eq; try discriminate Eq; injection Eq as <-; try exact Safe.
  eapply linux_stack; eassumption.
Qed.

Definition stack_frame pid rt :=
  (forall p st, PTree.get pid (processes (timed_process_host rt)) = Some p -> life p = Running st -> safe st) /\
  (forall req, PTree.get pid (pending_sleeps rt) = Some req -> saved (continuation req)).

Local Lemma stack_timer program pid rt op after : ProgramLink.linked = Some program ->
  timed_step MmapGuard.linux_step rt op after -> timed_actor op = Some pid ->
  (forall p st, PTree.get pid (processes (timed_process_host rt)) = Some p -> life p = Running st -> Mem.valid_block (state_mem st) a) ->
  stack_frame pid rt -> stack_frame pid after.
Proof.
  intros Linked Step. destruct Step as [m now requests future Later
    |m now requests action who next Idle (prog & Link & Schedule)
    |m now requests who p st memory req Idle At Live Import Enter
    |m now requests who p st memory req wake next region Waiting At Live Import Wake Export];
    intro Own; try discriminate Own; injection Own as ->; unfold stack_frame; cbn [timed_process_host pending_sleeps];
    intros Valid (Safe & Timer).
  - destruct Schedule as [w reduced self proc source sync event result view Here Active Imported Reduction Written].
    specialize (Safe proc source Here Active). specialize (Valid proc source Here Active).
    assert (Synced : safe (with_mem source sync)) by (destruct source; exact Safe).
    assert (Old : Mem.valid_block (state_mem (with_mem source sync)) a).
    { replace (state_mem (with_mem source sync)) with sync by (destruct source; reflexivity).
      unfold Mem.valid_block. destruct (mapping w) as [v|];
        [now rewrite (Mem.nextblock_storebytes _ _ _ _ _ Imported)|injection Imported as <-; exact Valid]. }
    split; [|exact Timer]. intros p st Found. cbn [update_life replace_processes processes] in Found.
    rewrite PTree.gss in Found. injection Found as <-. exact (stack_reduce _ _ _ _ _ _ _ _ Reduction Old Synced st).
  - split; [exact Safe|]. intros r Found. rewrite PTree.gss in Found. injection Found as <-.
    specialize (Safe p st At Live). assert (Synced : safe (with_mem st memory)) by (destruct st; exact Safe).
    generalize dependent (with_mem st memory). intros s Sleep. destruct Sleep. exact (fun H => H).
  - split.
    + intros q s Found. cbn [update_life replace_processes processes] in Found. rewrite PTree.gss in Found.
      injection Found as <-. cbn [life]. intros Eq. injection Eq as <-. destruct Wake; exact (Timer req Waiting).
    + intros r Found. rewrite PTree.grs in Found. discriminate Found.
Qed.

Local Lemma advance_stack points program s op after pid : ProgramLink.linked = Some program ->
  production_step program (linux points) s (KernelEvent op) after -> running_at pid s ->
  (forall p st, current_process s pid = Some p -> life p = Running st -> Mem.valid_block (state_mem st) a) ->
  stack_frame pid (runtime s) -> stack_frame pid (runtime after).
Proof.
  intros Linked Step (p & st & Here & Live) Valid Safe.
  destruct (timed_actor op) as [who|] eqn:Actor;
    [destruct (Pos.eq_dec who pid) as [->|Other]|].
  { inversion Step; subst. match goal with H : timed_step _ _ _ _ |- _ =>
      apply (stack_timer program pid _ _ _ Linked H Actor) end;
      unfold runtime_for; destruct uses_shared_view; [exact Valid|exact Valid|exact Safe|exact Safe]. }
  all: assert (Away : timed_actor op <> Some pid) by congruence;
    destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Away Here Live) as (Found & Timer);
    split; [intros q t At Active; change (current_process after pid = Some q) in At;
     assert (q = p) as -> by congruence; exact (proj1 Safe p t Here Active)
    |intros r Wait; rewrite Timer in Wait; exact (proj2 Safe r Wait)].
Qed.

Theorem stack_interval points program call run pid parent ep b base c born target :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  client_interval program b run born target -> born <= target -> live_through run pid born target ->
  (forall j p st, born <= j < target -> current_process (at_state run j) pid = Some p -> life p = Running st ->
    Mem.valid_block (state_mem st) a) ->
  at_control pid parent ep b base c (at_state run born) -> (forall m, safe (c m)) ->
  stack_frame pid (runtime (at_state run target)).
Proof.
  intros Linked Exec Client Time Alive Valid (old & bytes & m & At & Idle & _) Check.
  induction Time as [|t Bound IH].
  - split.
    + intros p st Found. change (current_process (at_state run born) pid = Some p) in Found.
      rewrite At in Found. injection Found as <-. cbn [life]. intros Eq. injection Eq as <-. apply Check.
    + intros req Wait. rewrite Idle in Wait. discriminate Wait.
  - specialize (IH ltac:(intros j e B; apply Client; lia) ltac:(intros j B; apply Alive; lia)
      ltac:(intros j p st B; apply Valid; lia)).
    pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [e|] eqn:Act.
    + destruct (Client t e ltac:(lia) Act) as (op & -> & _).
      exact (advance_stack _ _ _ _ _ _ Linked (proj2 Step) (Alive t ltac:(lia))
        (fun p st => Valid t p st ltac:(lia)) IH).
    + now rewrite (proj1 Step).
Qed.
End Preservation.
