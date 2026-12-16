From Coq Require Import Relation_Operators.
From compcert Require Import Clight Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionExecution ProductionRootKernel.
From SemFlow Require ProcessLinuxFile ProcessProjectionLifecycle ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.

(* The first scheduled step refreshes the archived process memory. Only the
   remaining steps start in a memory already synchronized with the mapping. *)
Lemma refreshed_path ge source m region target :
  import_shared region (state_mem source) = Some m ->
  ProcessLinuxFile.unchanged_c_steps ge (with_mem source m) target ->
  with_mem source m <> target ->
  Smallstep.star ordinary_view_step ge (source,region) E0 (target,region).
Proof.
  intros Import Path Different. inversion Path as [|mid t H Tail]; subst; [contradiction|]. destruct H as [Step Same].
  assert (Dry : state_mem (with_mem source m) = m) by (destruct source; reflexivity).
  rewrite Dry in Same.
  eapply Smallstep.star_left with (s2 := (mid,region)) (t1 := E0) (t2 := E0).
  - eapply OrdinaryViewStep; [exact Import|exact Step|]. rewrite <- Same. exact (shared_snapshot_round_trip _ _ _ Import).
  - apply ProcessLinuxFile.unchanged_c_steps_view; [exact Tail|]. rewrite <- Same.
    destruct region; [eapply ProcessProjectionLifecycle.synced_import_idempotent; exact Import|reflexivity].
  - reflexivity.
Qed.

Theorem fair_solo_path points program call run ep source target w n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) -> root_alone call ep source w ->
  Smallstep.star ordinary_view_step (globalenv program) (source,mapping w) E0 (target,mapping w) ->
  exists j after, root_moves call run n j /\ n <= j /\ attached_root call after (at_state run j) /\ root_alone call ep target after /\
    attached_resources (at_state run n) (at_state run j) /\ mapping after = mapping w /\
    semaphore_set after = semaphore_set w /\ adjustments after = adjustments w.
Proof.
  intros Linked Exec Fair Attached Alone Path.
  set (p := process None ep (Running source)).
  assert (Found : PTree.get (root_pid call) (processes w) = Some p).
  { unfold root_alone in Alone. rewrite Alone. apply PTree.gss. }
  pose proof (ordinary_view_path_schedules _ _ _ _ Path
    w p Found eq_refl eq_refl) as Steps.
  destruct (fair_attached_root_follows_c_steps _ _ _ _ _ _ _ _ _ Linked Exec Fair
    (stock_c_steps_are_linux_c_steps _ _ _ _ Steps) Attached Alone) as (j & st & Later & Root & Only & Frame & Moves).
  eexists j,_. split; [exact Moves|]. refine (conj Later (conj Root (conj _ (conj Frame (conj eq_refl (conj eq_refl eq_refl)))))).
  eapply root_alone_at; [exact Only|]. apply PTree.gss.
Qed.

Theorem fair_solo_unchanged points program call run ep source m target w n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) -> root_alone call ep source w ->
  import_shared (mapping w) (state_mem source) = Some m ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (with_mem source m) target ->
  with_mem source m <> target ->
  exists j after, root_moves call run n j /\ n <= j /\ attached_root call after (at_state run j) /\ root_alone call ep target after /\
    attached_resources (at_state run n) (at_state run j) /\ mapping after = mapping w /\
    semaphore_set after = semaphore_set w /\ adjustments after = adjustments w.
Proof.
  intros Linked Exec Fair Attached Alone Import Path Different.
  exact (fair_solo_path _ _ _ _ _ _ _ _ _ Linked Exec Fair Attached Alone (refreshed_path _ _ _ _ _ Import Path Different)).
Qed.
