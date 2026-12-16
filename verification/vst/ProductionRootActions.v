From Coq Require Import Lia List PeanoNat.
From compcert Require Import Clight Integers Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActionSpan ProductionCommitSpan
  ProductionExecution ProductionPrivateSteps ProductionRootSpan ProductionSpawn.

(* The wait destination is read from the actual archived caller, including
   when a successful wait follows any number of EINTR retries. *)
Definition root_actions run pid status n t := forall j event, n <= j < t ->
  action_at run j = Some event -> event_process event = Some pid ->
  match event with
  | KernelEvent (ProcessAction _ CStep) => c_ticket (at_state run j) pid
  | KernelEvent (ProcessAction _ (Forked _ | WaitFailed _)) => can_replay (at_state run j) pid
  | KernelEvent (ProcessAction _ (SemopEnded _ _)) => batch_replay (at_state run j) pid
  | KernelEvent (ProcessAction _ (Reaped _ _)) => can_replay (at_state run j) pid /\ forall p st,
      current_process (at_state run j) pid = Some p -> life p = Running st ->
      exists fd arg args k m, st = Callstate fd (arg :: Vptr status Ptrofs.zero :: args) k m
  | _ => False end.

Lemma root_actions_join run pid status n t u : root_actions run pid status n t ->
  root_actions run pid status t u -> root_actions run pid status n u.
Proof. intros L R j event B. destruct (Nat.lt_ge_cases j t); [apply L|apply R]; lia. Qed.

Definition root_gap run pid status n t := no_commit run pid n t /\ root_actions run pid status n t.

Lemma root_gap_join run pid status n t u : root_gap run pid status n t -> root_gap run pid status t u ->
  root_gap run pid status n u.
Proof.
  intros [Q A] [R B]. split; [exact (quiet_join _ _ _ _ _ Q R)|exact (root_actions_join _ _ _ _ _ _ A B)].
Qed.

Lemma root_gap_private run pid status n t : private_span run pid n t -> root_gap run pid status n t.
Proof.
  intro Span. split; [now apply quiet_private|]. intros j e Range Act Self.
  destruct (proj1 (Span j e Range Act Self)) as [[-> Cert]|(batch & -> & Replay)]; [exact Cert|exact Replay].
Qed.

Lemma root_gap_local run pid status n t : local_actions run pid n t -> root_gap run pid status n t.
Proof.
  intro Span. split; [now apply deadline_local_quiet|]. intros j e Range Act Self.
  destruct (Span j e Range Act Self) as [-> Cert]. exact Cert.
Qed.

Lemma root_gap_launch run pid status n finish t ids : launch_projection run pid n finish t ids -> root_gap run pid status n t.
Proof.
  intro Span. split; [exact (deadline_launch_quiet _ _ _ _ _ _ Span)|]. intros j e Range Act Self.
  destruct (Span j e Range Act Self) as [[-> Cert]|(child & _ & _ & -> & Replay)]; [exact Cert|exact Replay].
Qed.
