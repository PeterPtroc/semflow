From Coq Require Import Arith Lia PArith.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution SysV.

Definition not_selected run pid n u := forall j event,
  n <= j < u -> action_at run j = Some event -> event_process event <> Some pid.

(* Prefix form of selection. It also covers a worker still waiting at
   the horizon, independently of whether that worker is ever reaped. *)
Theorem prefix_selection program ext call run n u pid (P : ProductionState -> Prop) :
  execution program ext call run -> n <= u -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  (not_selected run pid n u /\ P (at_state run u)) \/
  exists j event, n <= j < u /\ not_selected run pid n j /\ P (at_state run j) /\
    action_at run j = Some event /\ event_process event = Some pid /\
    production_step program ext (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec Time Start Peer. induction Time as [|u Time IH].
  - left. split; [intros j e R; lia|exact Start].
  - destruct IH as [(NoneYet & Here)|(j & e & Bounds & Rest)]; [|right; exists j,e; split; [lia|exact Rest]].
    pose proof (proj2 Exec u) as Step. destruct (action_at run u) as [event|] eqn:Action.
    + assert (Dec : {event_process event = Some pid} + {event_process event <> Some pid}) by (decide equality; apply Pos.eq_dec).
      destruct Dec as [Self|Other].
      * right. exists u,event. split; [lia|]. exact (conj NoneYet (conj Here (conj Action (conj Self (proj2 Step))))).
      * left. split; [|exact (Peer _ _ _ Here (proj2 Step) Other)].
        intros j e R A. destruct (Nat.eq_dec j u) as [->|Ne]; [congruence|exact (NoneYet j e ltac:(lia) A)].
    + left. split; [|now rewrite (proj1 Step)]. intros j e R A.
      destruct (Nat.eq_dec j u) as [->|Ne]; [congruence|exact (NoneYet j e ltac:(lia) A)].
Qed.

(* A sleeping worker can be selected to enter and leave the timer. These
   actions need not be ordinary Clight steps, but cannot spend a charge. *)
Definition no_commit run pid n u := forall j batch, n <= j < u ->
  action_at run j <> Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))).

Lemma quiet_join run pid n t u : no_commit run pid n t -> no_commit run pid t u -> no_commit run pid n u.
Proof. intros L R j batch B. destruct (Nat.lt_ge_cases j t); [apply L|apply R]; lia. Qed.

Lemma quiet_selected run pid n j event : not_selected run pid n j -> action_at run j = Some event ->
  (forall batch, event <> KernelEvent (ProcessAction pid (SemopEnded batch Committed))) -> no_commit run pid n (S j).
Proof.
  intros Wait At Other t batch B Commit. destruct (Nat.eq_dec t j) as [->|Ne].
  - apply (Other batch). congruence.
  - exact (Wait t _ ltac:(lia) Commit eq_refl).
Qed.
