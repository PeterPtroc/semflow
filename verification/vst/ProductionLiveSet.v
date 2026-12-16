From Coq Require Import Lia List ZArith.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionRuntimeInvariant.
From SemFlow Require Observation ProductionDiagnostics.

Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma created_id program ext s pid sid after :
  production_step program ext s (KernelEvent (ProcessAction pid (SemaphoreCreated sid))) after ->
  (0 <= Int.signed sid)%Z.
Proof.
  intro Step. inversion Step; subst. match goal with T : timed_step _ _ _ _ |- _ => inversion T; subst end.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & Link & Move); inversion Move; subst end.
  match goal with R : reduce _ _ _ _ _ _ _ _ _ |- _ => inversion R; subst; assumption end.
Qed.

Theorem live_set_id points program call run n sid values :
  execution program (linux points) call run -> semaphore_set (host_of (at_state run n)) = Some (sid,values) ->
  sid <> Int.mone.
Proof.
  intros Exec SetAt. set (r := Observation.resource Observation.SemaphoreSet (Z.to_nat (Int.unsigned sid))).
  assert (Member : In r (live_resources call (at_state run n))).
  { unfold live_resources. rewrite SetAt. apply in_or_app. right. now left. }
  destruct (linux_run_live_ipc_has_kernel_event _ _ _ _ Exec n r (or_intror (or_introl eq_refl)) Member)
    as (t & op & _ & Act & Acquired).
  destruct op as [|pid action| |]; try contradiction. destruct action; cbn [kernel_acquisitions In] in Acquired;
    try contradiction; destruct Acquired as [Eq|[]]; try discriminate Eq.
  unfold r in Eq. injection Eq as Same.
  pose proof (proj2 Exec t) as Step. rewrite Act in Step.
  pose proof (created_id _ _ _ _ _ _ (proj2 Step)) as Range.
  match goal with Eq : Z.to_nat (Int.unsigned ?id) = _ |- _ =>
    assert (id = sid) as -> by (rewrite <- (Int.repr_unsigned id), <- (Int.repr_unsigned sid);
      f_equal; pose proof (Int.unsigned_range id); pose proof (Int.unsigned_range sid); lia) end.
  intros ->. rewrite Int.signed_mone in Range. lia.
Qed.
