From Coq Require Import Bool Lia List PArith ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import Protocol ProcessCore ProcessMutex ProcessSleep ProductionActorSample ProductionCountWord
  ProductionCritical ProductionDecodeSample ProductionExecution ProductionFiled ProductionLoggedRow ProductionMutexInterval
  ProductionMutexSchedule ProductionRound ProductionSemop ProductionTransferCount ProductionTransferSamples SysV.
From SemFlow Require Observation ProductionDiagnostics.
Import ListNotations.
Local Open Scope nat_scope.

Definition locked w := existsb (fun entry => Z.eqb (mutex (snd entry)) 1) (PTree.elements (adjustments w)).
Lemma locked_spec w : locked w = true <-> exists pid, holds w pid.
Proof.
  unfold locked. rewrite existsb_exists. split.
  - intros ([pid a] & At & Test). apply PTree.elements_complete in At. exists pid.
    unfold holds, adjustment. rewrite At. now apply Z.eqb_eq.
  - intros (pid & Hold). unfold holds, adjustment in Hold.
    destruct (PTree.get pid (adjustments w)) as [a|] eqn:At; [|discriminate Hold].
    exists (pid,a). split; [now apply PTree.elements_correct|now apply Z.eqb_eq].
Qed.

Lemma filing_locked points program call run b conf tasks start last t owner op :
  execution program (ProductionDiagnostics.linux_integration points) call run -> client_interval program b run start last ->
  t < last -> filed run owner b conf tasks start t op -> locked (host_of (at_state run t)) = true.
Proof.
  intros Exec Client End (first & stop & offset & amount & Time & (sid & a & d & live & i & x & y & out &
    (Attached & Free & _) & (_ & Quiet & ac & rel & bytes & base & m & after & next & raw & final & Begin & _ & _ & _ & Edit & _) & _) & _).
  assert (Acquire : acquire_batch ac) by (destruct Edit; constructor).
  destruct (critical_prefix _ _ _ _ first t _ _ _ _ Exec ltac:(lia) Attached Free Acquire Begin
    ltac:(intros z e Z; apply Client; lia) ltac:(intros z p ev Z; apply Quiet; lia)) as (_ & _ & _ & Held).
  apply locked_spec. exists owner. exact (proj2 (holds_iff _ _ _ owner (proj1 Held)) eq_refl).
Qed.

(* One observer for all programs, inputs, schedules and fault outcomes. *)
Definition active_points (before : TimedHost) (event : TimedEvent) (after : TimedHost) :=
  let w := timed_process_host before in let next := timed_process_host after in let now := monotonic_now before in
  match event with
  | ProcessAction pid (Forked child) => worker_sample next child now Observation.Spawn
  | ProcessAction pid (Exited status) => worker_sample w pid now (Observation.Exit (Int.signed status))
  | ProcessAction pid (SemopEnded batch Committed) =>
      if is_worker w pid && Nat.eqb (transfer_cost batch) 1 then worker_sample w pid now (handoff_op batch) else []
  | ProcessAction pid CStep =>
      if locked w && (view_count (mapping w) <? view_count (mapping next)) then decode_action w pid now next else []
  | _ => [] end.
(* SemFlow starts monitoring at IPC creation. The active interval is
   established from the live mutex in the scheduled process host. *)
Definition points (before : TimedHost) (event : TimedEvent) (after : TimedHost) :=
  match semaphore_set (timed_process_host before) with
  | Some _ => active_points before event after
  | None => [] end.
Definition linux := ProductionDiagnostics.linux_integration points.
