From Coq Require Import List PArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClientInduction ProductionClockFrame ProductionExecution
  ProductionOrdinary ProductionRootKernel ProductionRootPrivateFrame ProductionSingleRoot.
From SemFlow Require ProcessSequential.

Lemma solo_peer program ext call ep st s event after :
  root_mapping_detached s = false -> root_alone call ep st (host_of s) ->
  production_step program ext s event after -> event_process event <> Some (root_pid call) ->
  exists future, event = KernelEvent Tick /\ after = at_clock s future.
Proof.
  intros Attached Alone Step Other.
  destruct (event_process event) as [pid|] eqn:Actor.
  { destruct (step_running _ _ _ _ _ _ Step Actor) as (p & source & Found & Live).
    destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone Found) as [-> _]. contradiction. }
  destruct Step as [s op next Timed| | |]; try discriminate Actor.
  destruct op; try discriminate Actor. change (timed_step MmapGuard.linux_step (runtime s) Tick next) in Timed.
  remember (runtime s) as rt eqn:Runtime in Timed. inversion Timed; subst. eexists. split; [reflexivity|].
  unfold project_kernel, merge_runtime, at_clock. rewrite Attached.
  cbn [kernel_acquisitions timed_process_host monotonic_now pending_sleeps]. rewrite app_nil_r.
  unfold host_of. match goal with Eq : _ = runtime s |- _ => rewrite <- Eq | Eq : runtime s = _ |- _ => rewrite Eq end. cbn. match goal with w : Host |- _ => destruct w end. reflexivity.
Qed.

(* The clock and the observational timeline are deliberately unconstrained. *)
Definition solo_frame call ep base s :=
  (exists st, root_alone call ep st (host_of s)) /\ root_mapping_detached s = false /\
  mapping (host_of s) = mapping (host_of base) /\ launch s = launch base /\
  active_output s = active_output base /\ pending_sigkills s = pending_sigkills base /\
  pending_sleeps (runtime s) = pending_sleeps (runtime base) /\ single_root_resources base s.

Lemma solo_initial call ep st s : root_alone call ep st (host_of s) -> root_mapping_detached s = false ->
  solo_frame call ep s s.
Proof. intros Alone Attached. split; [now exists st|]. split; [exact Attached|]. repeat split. Qed.

Theorem solo_private program ext call ep base : private_frame program ext (root_pid call) (solo_frame call ep base).
Proof.
  split.
  - intros s event after Inv Step Other. destruct (proj1 Inv) as [st Alone].
    destruct (solo_peer _ _ _ _ _ _ _ _ (proj1 (proj2 Inv)) Alone Step Other) as (future & _ & ->). exact Inv.
  - intros s p next ((st & Alone) & Attached & Map & Launch & File & Signals & Sleeps & Resources) Found.
    destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone Found) as [_ ->].
    unfold ordinary_resume, visible_mapping, runtime_for, uses_shared_view, project_kernel, merge_runtime.
    rewrite Attached. cbn [kernel_acquisitions timed_process_host monotonic_now pending_sleeps]. rewrite app_nil_r.
    split.
    + exists next. unfold root_alone in *.
      change (PTree.set (root_pid call) (process None ep (Running next)) (processes (host_of s)) = PTree.set (root_pid call) (process None ep (Running next)) (PTree.empty _)).
      rewrite Alone, PTree.set2. reflexivity.
    + exact (conj eq_refl (conj Map (conj Launch (conj File (conj Signals (conj Sleeps Resources)))))).
Qed.
