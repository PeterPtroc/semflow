From Coq Require Import Arith Lia List PArith.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionLedger ProductionRootKernel ProductionSpawn.
From SemFlow Require ProductionDiagnostics.

Local Notation linux := ProductionDiagnostics.linux_integration.

(* The parent's ledger grows monotonically until its first wait. This
   does not need any assumption about the code executed by the children. *)
Local Lemma fork_ledger points program s parent child next ids :
  production_step program (linux points) s (KernelEvent (ProcessAction parent (Forked child))) next ->
  ledger parent ids s -> ~ In child ids /\ ledger parent (ids ++ child :: nil) next.
Proof.
  intros Move Inv. inversion Move as [before event after Tick| | |]; subst. inversion Tick; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & _ & Schedule) end.
  apply (f_equal timed_process_host) in H. cbn [timed_process_host] in H. subst m.
  assert (Before : MainChildLedger.registered_children (timed_process_host (runtime_for s (Some parent))) parent ids).
  { unfold runtime_for. destruct uses_shared_view; exact Inv. }
  exact (scheduled_fork_extends_ledger _ _ _ _ _ _ _ Before Schedule).
Qed.

Local Lemma launch_ledger points program call run start finish stop ids target :
  let pid := root_pid call in
  execution program (linux points) call run -> ledger pid nil (at_state run start) ->
  launch_projection run pid start finish stop ids -> start <= target <= stop ->
  exists children, ledger pid children (at_state run target) /\ forall i child, start <= i < target ->
    action_at run i = Some (KernelEvent (ProcessAction pid (Forked child))) -> In child children.
Proof.
  intros pid Exec Initial Trace [Lower Upper]. induction Lower as [|t Lower IH].
  - exists nil. split; [exact Initial|intros i child Range; lia].
  - destruct (IH ltac:(lia)) as (children & Inv & Past).
    pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [e|] eqn:At.
    2: { exists children. split; [now rewrite (proj1 Step)|]. intros i child Range Act.
         apply (Past i child); [|exact Act]. assert (i <> t) by (intro Eq; subst i; congruence). lia. }
    destruct Step as [_ Move].
    assert (Choice : {event_process e = Some pid} + {event_process e <> Some pid}) by (decide equality; apply Pos.eq_dec).
    assert (Kind : (event_process e <> Some pid \/ e = KernelEvent (ProcessAction pid CStep)) \/
      exists child, e = KernelEvent (ProcessAction pid (Forked child))).
    { destruct Choice as [Own|Away]; [|now left; left].
      destruct (Trace t e ltac:(lia) At Own) as [[Local _]|(child & _ & _ & Eq)]; [now left; right|right; now exists child]. }
    destruct Kind as [Local|(new & ->)].
    + exists children. split; [eapply ledger_local_frame; eassumption|]. intros i child Range Act.
      destruct (Nat.eq_dec i t) as [->|Other]; [|apply (Past i child); [lia|exact Act]].
      rewrite Act in At. injection At as <-. destruct Local as [Bad|Bad]; [contradiction (Bad eq_refl)|discriminate Bad].
    + exists (children ++ new :: nil). split; [exact (proj2 (fork_ledger _ _ _ _ _ _ _ Move Inv))|].
      intros i child Range Act. apply in_or_app. destruct (Nat.eq_dec i t) as [->|Other];
        [right; left; congruence|left; apply (Past i child); [lia|exact Act]].
Qed.

Theorem launch_unique points program call run b conf records sid start finish stop ids child i j :
  let pid := root_pid call in
  execution program (linux points) call run -> pool_origin call conf records (at_state run start) b sid ->
  launch_projection run pid start finish stop ids -> start <= i < stop -> start <= j < stop ->
  action_at run i = Some (KernelEvent (ProcessAction pid (Forked child))) ->
  action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) -> i = j.
Proof.
  intros pid Exec (_ & _ & _ & bytes & jm & ep & st & Alone & _) Trace.
  assert (Initial : ledger pid nil (at_state run start)).
  { intro who. split; [|contradiction]. intros (p & Found & Parent).
    destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone Found) as [_ ->]. discriminate Parent. }
  assert (Ordered : forall x y, start <= x < stop -> start <= y < stop ->
    action_at run x = Some (KernelEvent (ProcessAction pid (Forked child))) ->
    action_at run y = Some (KernelEvent (ProcessAction pid (Forked child))) -> x < y -> False).
  { intros x y X Y First Second Before.
    destruct (launch_ledger _ _ _ _ _ _ _ _ y Exec Initial Trace ltac:(lia)) as (children & Inv & Past).
    pose proof (proj2 Exec y) as Step. rewrite Second in Step.
    exact (proj1 (fork_ledger _ _ _ _ _ _ _ (proj2 Step) Inv) (Past x child ltac:(lia) First)). }
  intros I J X Y. specialize (Ordered i j I J X Y) as A. specialize (Ordered j i J I Y X). lia.
Qed.
