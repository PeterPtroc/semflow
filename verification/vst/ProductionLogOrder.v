From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProcessCore ProcessSleep Input Observation ProductionChangeOrder ProductionDrain ProductionExecution
  ProductionLoggedRow ProductionObservedTimeline ProductionTimeline ProductionWorkerLog SysV.
Import ListNotations.
Local Open Scope nat_scope.

(* Inside one actor's script a handoff resets the local order. DONE belongs
   to the cycle following the GET which released the slot. *)
Definition phase op := match op with
  | Spawn => 0 | Result _ _ => 1 | RequestGet | RequestPut _ => 2
  | Enqueue _ _ _ | Dequeue _ _ _ => 3 | Exit _ => 4 | Reaped _ => 5 | _ => 6 end.
Definition next_phase op := match op with Spawn | PublishPut => 2 | ReleaseSlot => 1 | _ => S (phase op) end.
Fixpoint phased low h := match h with
  | [] => True | e :: tail => low <= phase (event e) /\ phased (next_phase (event e)) tail end.

Lemma phased_actor rs a p events : actor_history rs a p events ->
  phased 0 (filter (fun x => actor_key_eqb (who x) a) events).
Proof.
  intros (birth & h & -> & Life). split; [reflexivity|]. change (phased 2 h).
  destruct (role a); induction Life; cbn [phased event stamp phase next_phase] in *; intuition lia.
Qed.

Local Lemma phased_middle past e middle x rest low :
  phased low (past ++ e :: middle ++ x :: rest) -> ~ handoff (event e) ->
  phase (event x) <= phase (event e) -> exists v, In v middle /\ handoff (event v).
Proof.
  revert low. induction past as [|p ps IH]; intros low [Head Tail]; [|exact (IH _ Tail)].
  intros No Later. assert (Lt : phase (event x) < next_phase (event e)) by
    (destruct (event e); cbn [next_phase phase handoff] in *; intuition lia).
  clear No Later Head. revert Tail Lt. generalize (next_phase (event e)).
  induction middle as [|a more IH]; intros n [First Rest] Bound; [lia|].
  destruct (Classical_Prop.classic (handoff (event a))) as [Commit|Not]; [exists a; auto using in_eq|].
  assert (phase (event x) < next_phase (event a)) by
    (destruct (event a); cbn [next_phase phase handoff] in *; intuition lia).
  destruct (IH _ Rest H) as (v & Member & Done). exists v. split; [now right|exact Done].
Qed.

Lemma phase_separator conf rs events pid_for past e middle x rest : cast_history conf rs events pid_for ->
  events = past ++ e :: middle ++ x :: rest -> who e = who x -> ~ handoff (event e) -> phase (event x) <= phase (event e) ->
  exists v, In v middle /\ handoff (event v).
Proof.
  intros (Known & Actors & _) Eq Key A B.
  assert (Member : In e events) by (rewrite Eq; apply in_or_app; right; now left).
  pose proof (phased_actor _ _ _ _ (proj2 (Actors _ (Known _ Member)))) as Pairs.
  rewrite Eq, filter_app in Pairs. cbn [filter] in Pairs. rewrite filter_app in Pairs.
  cbn [filter] in Pairs. rewrite Key in Pairs.
  assert (Self : actor_key_eqb (who x) (who x) = true) by apply String.eqb_refl. rewrite Self in Pairs.
  destruct (phased_middle _ _ _ _ _ _ Pairs A B) as (v & Inside & Done).
  apply filter_In in Inside as [InV _]. exists v. now split.
Qed.

Theorem phase_commit program call run conf records c start actors tasks ids stop f t u e x :
  observed_timeline program call run conf records c start actors tasks ids stop f -> (forall j, length (f j) <= 1) ->
  t < u -> In e (f t) -> In x (f u) -> who e = who x -> ~ handoff (event e) -> phase (event x) <= phase (event e) ->
  exists j pid batch, t < j < u /\ action_at run j = Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))).
Proof.
  intros (At & _ & _ & Cast) One Less Here There Same A B.
  pose proof (proj1 (At t e Here)) as T. pose proof (proj1 (At u x There)) as U.
  assert (Eq : interval f start stop = interval f start t ++ e :: interval f (S t) u ++ x :: interval f (S u) stop).
  { rewrite (interval_split f start t stop ltac:(lia)), (interval_step f t stop ltac:(lia)),
      (interval_split f (S t) u stop ltac:(lia)), (interval_step f u stop ltac:(lia)),
      (single_point f t e One Here), (single_point f u x One There). reflexivity. }
  destruct (phase_separator _ _ _ _ _ _ _ _ _ Cast Eq Same A B) as (v & Member & Done).
  apply interval_members in Member as (j & Bound & Seen).
  destruct (At j v Seen) as (_ & _ & pid & _ & _ & _ & i & _ & _ & Occurs).
  destruct (handoff_commit _ _ _ _ _ _ _ _ _ _ _ _ _ Occurs Done) as (batch & Commit).
  exists j,pid,batch. split; [lia|exact Commit].
Qed.
