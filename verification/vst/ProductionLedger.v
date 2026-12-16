From Coq Require Import List PArith.
From compcert Require Import Maps.
From SemFlow Require Import MainChildLedger ProcessCore ProcessSleep ProductionControl ProductionExecution.
From SemFlow Require ProcessWritev ProductionDiagnostics ProductionRuntimeInvariant.

Local Notation linux := ProductionDiagnostics.linux_integration.

Definition ledger parent children s := registered_children (host_of s) parent children.

Local Lemma timed_keeps_children transition before op after parent child :
  timed_step transition before op after ->
  (timed_actor op <> Some parent \/ op = ProcessAction parent CStep) ->
  owned_child (timed_process_host after) parent child <-> owned_child (timed_process_host before) parent child.
Proof.
  destruct 1 as [|w now sleeps action pid w' Idle (program & _ & Actual)| |
    w now sleeps pid p s memory req wake next region Idle At Live Import Wake Export]; intro Choice; try reflexivity.
  - destruct Choice as [Other|[= -> ->]].
    + eapply other_parent_schedule_keeps_children; [|exact Actual]. intro Eq. subst pid. now apply Other.
    + inversion Actual as [before reduced self proc original synchronized event next region Present Live Import Reduction Export]; subst.
      inversion Reduction; subst.
      all: eapply iff_trans; [eapply set_life_keeps_parent; [exact Present|reflexivity]|reflexivity].
  - eapply iff_trans; [eapply set_life_keeps_parent; [exact At|reflexivity]|reflexivity].
Qed.

Theorem ledger_local_frame points program parent children :
  local_frame program (linux points) parent (ledger parent children).
Proof.
  intros s event s' Inv Move Choice child. rewrite <- (Inv child).
  destruct Move as [s op next Step | s output next output' result Open Step |
    s s' pid code pr ef args ret cc operands k m Found Running Idle Clock External |
    s pid pr state Queued Child Found Parent Running].
  - eapply iff_trans; [apply (timed_keeps_children _ _ _ _ parent child Step)|].
    + destruct Choice as [Away|[= ->]]; auto.
    + unfold runtime_for. destruct uses_shared_view; reflexivity.
  - eapply iff_trans; [apply (file_peer_preserves_child_keys _ _ _ parent child Step)|].
    + destruct Choice as [Away|Bad]; [exact Away|discriminate].
    + unfold runtime_for. destruct uses_shared_view; reflexivity.
  - destruct (ProductionRuntimeInvariant.linux_external_updates_only_caller _ _ _ _ _ _ External)
      as (caller & result & Present & Table & _).
    replace (owned_child (host_of s') parent child) with
      (owned_child (update_life (host_of s) pid caller (ProcessCore.Running result)) parent child)
      by (unfold owned_child; now rewrite Table).
    eapply set_life_keeps_parent; [exact Present|reflexivity].
  - exact (set_life_keeps_parent (host_of s) pid pr pr (Zombie sigkill_wait_status) parent child Found eq_refl).
Qed.

Theorem scheduled_fork_extends_ledger transition ge w parent child after children :
  registered_children w parent children -> schedule transition ge w parent (Forked child) after ->
  ~ In child children /\ registered_children after parent (children ++ child :: nil).
Proof.
  intros Inv Step. split.
  - intro Member. apply Inv in Member. destruct Member as (p & Found & Parent).
    inversion Step as [before reduced self proc original synchronized event next region Present Live Import Reduction Export]; subst.
    inversion Reduction; subst.
    congruence.
  - intro query. rewrite (fork_adds_child _ _ _ _ _ _ _ Step), (Inv query), in_app_iff. simpl. intuition congruence.
Qed.
