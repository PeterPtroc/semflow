From Coq Require Import List PArith ZArith.
From compcert Require Import Clight Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev WaitStatus MainWait WaitOracle MainSpawnInitialization.
From SemFlow Require MainSpawnLoop ProcessLinuxFile ProcessSequential.
Import ListNotations.
Local Open Scope Z_scope.

Definition owned_child w parent child :=
  exists p, PTree.get child (processes w) = Some p /\ parent_pid p = Some parent.

Definition registered_children w parent (children : list positive) :=
  forall child, owned_child w parent child <-> In child children.

Lemma set_life_keeps_parent w pid p original l parent child :
  PTree.get pid (processes w) = Some original -> parent_pid p = parent_pid original ->
  owned_child (update_life w pid p l) parent child <-> owned_child w parent child.
Proof.
  intros At Same. unfold owned_child. cbn [update_life replace_processes processes].
  destruct (Pos.eq_dec child pid) as [-> | Other].
  - rewrite PTree.gss, At. split; intros (q & [= <-] & Parent); eexists; split; try reflexivity;
      cbn [parent_pid] in *; congruence.
  - now rewrite PTree.gso.
Qed.

Local Lemma c_path_keeps_children ge pid w w' parent child :
  ProcessSequential.scheduled_c_steps ge pid w w' ->
  owned_child w' parent child <-> owned_child w parent child.
Proof.
  induction 1 as [w | w mid w' Step Tail IH]; [reflexivity | rewrite IH].
  inversion Step as [before reduced self proc original synchronized event next region Present Live Import Reduction Export]; subst.
  inversion Reduction; subst.
  all: eapply iff_trans; [eapply set_life_keeps_parent; [exact Present | reflexivity] | reflexivity].
Qed.

Lemma fork_adds_child transition ge pid w child w' query :
  schedule transition ge w pid (Forked child) w' ->
  owned_child w' pid query <-> owned_child w pid query \/ query = child.
Proof.
  intro Step.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Import Reduction Export]; subst.
  inversion Reduction; subst.
  assert (Other : pid <> child).
  { intro Equal. subst child. congruence. }
  eapply iff_trans.
  { eapply set_life_keeps_parent with (original := proc); [|reflexivity].
    cbn [after_fork processes]. rewrite PTree.gso by exact Other. exact Present. }
  unfold owned_child. cbn [after_fork processes].
  destruct (Pos.eq_dec query child) as [-> | Distinct].
  - rewrite PTree.gss. split; [intros _; now right | intros _; eexists; now split].
  - rewrite PTree.gso by exact Distinct. tauto.
Qed.

(* The PID list proved by spawn_path enumerates all newly owned children,
   including those that have yet to run any worker code. *)
Theorem spawn_path_installs_children ge parent before candidates after child :
  MainSpawnLoop.spawn_path ge parent before candidates after ->
  owned_child after parent child <-> owned_child before parent child \/ In child candidates.
Proof.
  induction 1 as [w after Done | w waiting forked recorded ready after new rest Guard Fork Parent Child Tail IH].
  - rewrite (c_path_keeps_children _ _ _ _ _ _ Done). cbn. tauto.
  - rewrite IH, (c_path_keeps_children _ _ _ _ _ _ Child), (c_path_keeps_children _ _ _ _ _ _ Parent),
      (fork_adds_child _ _ _ _ _ _ _ Fork), (c_path_keeps_children _ _ _ _ _ _ Guard).
    cbn [In]. split; intuition congruence.
Qed.

Local Lemma other_parent_reduction_keeps_children transition ge pid p w s event l w' parent child :
  pid <> parent -> reduce transition ge pid p w s event l w' ->
  owned_child w' parent child <-> owned_child w parent child.
Proof.
  intros Other Step. inversion Step; subst; try reflexivity.
  - unfold owned_child. cbn [after_fork processes].
    destruct (Pos.eq_dec child0 child) as [-> | Different].
    + rewrite PTree.gss. split; intros (proc & E & Parent).
      * injection E as <-. cbn in Parent. congruence.
      * congruence.
    + now rewrite PTree.gso.
  - unfold owned_child. cbn [after_reap replace_processes processes].
    destruct (Pos.eq_dec child0 child) as [-> | Distinct].
    + rewrite PTree.grs. split; intros (proc & E & Parent); [discriminate |].
      assert (proc = c) as -> by congruence. congruence.
    + now rewrite PTree.gro.
Qed.

Lemma other_parent_schedule_keeps_children transition ge w pid event w' parent child :
  pid <> parent -> schedule transition ge w pid event w' ->
  owned_child w' parent child <-> owned_child w parent child.
Proof.
  intros Other Step.
  inversion Step as [before reduced self proc original synchronized op next region Present Live Import Reduction Export]; subst.
  assert (Still : PTree.get pid (processes reduced) = Some proc).
  { eapply reduction_preserves_running_peer; eassumption. }
  eapply iff_trans; [eapply set_life_keeps_parent; [exact Still | reflexivity] |].
  change (owned_child reduced parent child <-> owned_child w parent child).
  eapply other_parent_reduction_keeps_children; eassumption.
Qed.

Lemma file_peer_preserves_child_keys before event after parent child :
  ProcessLinuxFile.linux_file_step before event after -> file_event_actor (file_output before) event <> Some parent ->
  owned_child (timed_process_host (file_timed_host after)) parent child <->
  owned_child (timed_process_host (file_timed_host before)) parent child.
Proof.
  intros Step Other. destruct Step as [w w' out op Timed | w now sleeps out proc s mem res next bytes region Idle At Live Import Write Export].
  - destruct Timed as [w now sleeps later Tick | w now sleeps op pid w' Idle Kernel |
      w now sleeps pid p s mem req Idle At Live Import Call |
      w now sleeps pid p s mem req wake next region Idle At Live Import Wake Export]; try reflexivity.
    + destruct Kernel as (program & _ & Actual). eapply other_parent_schedule_keeps_children with (pid := pid);
        [intros ->; apply Other; reflexivity | exact Actual].
    + eapply iff_trans; [eapply set_life_keeps_parent; [exact At | reflexivity] | reflexivity].
  - eapply iff_trans; [eapply set_life_keeps_parent; [exact At | reflexivity] | reflexivity].
Qed.

(* Other processes can change an owned child's life (including exit),
   while its PID remains reserved for its parent until that parent waits. *)
Theorem owned_children_survive_peer_file_run before events after parent children :
  file_run before events after ->
  Forall (fun event => file_event_actor (file_output before) event <> Some parent) events ->
  registered_children (timed_process_host (file_timed_host before)) parent children ->
  registered_children (timed_process_host (file_timed_host after)) parent children.
Proof.
  intros Run. induction Run as [w | w mid w' event events Step Tail IH]; intros Actors Children; [exact Children |].
  inversion Actors as [|? ? Other Others]; subst. apply IH.
  - eapply Forall_impl; [|exact Others]. intros e Away. unfold file_event_actor in *.
    destruct e; [exact Away |].
    now rewrite (MainSpawnInitialization.file_step_preserves_owner _ _ _ Step).
  - intro child. rewrite (file_peer_preserves_child_keys _ _ _ _ _ Step Other). apply Children.
Qed.

Theorem wait_any_uses_registered_child w parent children old event reply err :
  registered_children w parent children -> children <> [] ->
  wait_outcome w parent Int.mone old event reply err ->
  (event = WaitFailed 4 /\ reply = None /\ err = eintr) \/
  (exists child code, In child children /\ reply = Some (child, ExitedWith code) /\
    event = Reaped child (wait_word (ExitedWith code))).
Proof.
  intros Registered Nonempty Observed. destruct Observed as [child proc code Other At Parent Target Terminal Bound | | Empty].
  - right. exists child, code. repeat split. apply Registered. now exists proc.
  - left. auto.
  - destruct children as [|child rest]; [contradiction |].
    assert (In child (child :: rest)) as Member by now left.
    apply Registered in Member. destruct Member as (proc & At & Parent).
    exfalso. apply (Empty _ _ At Parent). now left.
Qed.

Theorem wait_removes_registered_child w parent p children old event reply err next :
  PTree.get parent (processes w) = Some p ->
  registered_children w parent children -> wait_outcome w parent Int.mone old event reply err ->
  registered_children (update_life (wait_host_after w reply) parent p next) parent
    (match reply with Some (child, _) => remove Pos.eq_dec child children | None => children end).
Proof.
  intros At Registered Outcome. destruct Outcome as [child proc code Other Found Parent Target Terminal Bound | | Empty];
    cbn [wait_host_after]; intro query.
  - eapply iff_trans.
    { eapply set_life_keeps_parent with (original := p); [|reflexivity].
      cbn [after_reap replace_processes processes]. rewrite PTree.gro by congruence. exact At. }
    destruct (Pos.eq_dec query child) as [-> | Distinct].
    + split.
      * intros (q & Removed & _). cbn [after_reap replace_processes processes] in Removed. rewrite PTree.grs in Removed. discriminate.
      * intro Remains. apply in_remove in Remains. tauto.
    + unfold owned_child at 1. cbn [after_reap replace_processes processes]. rewrite PTree.gro by exact Distinct.
      change (owned_child w parent query <-> In query (remove Pos.eq_dec child children)). rewrite (Registered query). split; [apply in_in_remove; congruence | intro Remains; exact (proj1 (in_remove _ _ _ _ Remains))].
  - rewrite (set_life_keeps_parent _ _ _ p _ _ _ At eq_refl). apply Registered.
  - rewrite (set_life_keeps_parent _ _ _ p _ _ _ At eq_refl). apply Registered.
Qed.

Theorem registered_children_fit w parent children :
  registered_children w parent children ->
  Forall (fun child => Z.pos child <= Int.max_signed) children -> wait_pids_fit w parent.
Proof.
  intros Registered Fits child proc Present Parent.
  apply Forall_forall with (x := child) in Fits; [exact Fits |].
  apply (Registered child). now exists proc.
Qed.

Local Lemma running_update_keeps_normal_words w pid p state :
  normal_zombies w -> normal_zombies (update_life w pid p (Running state)).
Proof.
  intros Normal child proc raw Present ZombieLife.
  cbn [update_life replace_processes processes] in Present.
  destruct (Pos.eq_dec child pid) as [-> | Other].
  - rewrite PTree.gss in Present. injection Present as <-. discriminate.
  - rewrite PTree.gso in Present by exact Other. eapply Normal; eassumption.
Qed.

Theorem file_run_preserves_normal_exit_words before events after :
  file_run before events after ->
  normal_zombies (timed_process_host (file_timed_host before)) ->
  normal_zombies (timed_process_host (file_timed_host after)).
Proof.
  induction 1 as [w | w mid w' event events Step Tail IH]; [auto |].
  intro Normal. apply IH. clear IH Tail.
  destruct Step as [w0 w1 out op Timed |]; [destruct Timed |]; try exact Normal;
    try (eapply running_update_keeps_normal_words; exact Normal).
  eapply fragment_preserves_normal_zombies; eassumption.
Qed.
