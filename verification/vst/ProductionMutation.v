From SemFlow Require Import ProductionFiled.
From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProcessCore ProductionCritical ProductionExecution ProductionPermitInterval
  ProductionQueueReplay ProductionSemop SysV.
From SemFlow Require Input Observation.

Definition pool_queue run b sid conf tasks records t q := exists na nb live i used pending,
  free_pool conf tasks (at_state run t) b sid na nb live i /\ represents conf tasks live q /\
  booked conf records i used pending q.

Definition change_batches op ac rel := match op with
  | Observation.Enqueue j _ _ => ac = begin_put_batch (Input.task_kind j) /\ rel = publish_batch (Input.task_kind j) 1
  | Observation.Dequeue j _ _ => ac = begin_get_batch (Input.task_kind j) /\ rel = finish_get_batch (Input.task_kind j)
  | _ => False end.

(* The opening and closing images are from the very section containing
   this row. Both imports may have different private memory. *)
Definition mutation run pid b conf tasks records t op first last := exists sid ac rel q next,
  first < t < last /\ change_batches op ac rel /\ batch_event run first pid sid ac Committed /\
  permit_interval run (Some pid) (S first) last /\ batch_event run last pid sid rel Committed /\
  pool_queue run b sid conf tasks records first q /\ pool_queue run b sid conf tasks records (S last) next /\
  exists a p time, Observation.observation_step conf nil q (Observation.stamp a p time op) next.

Definition located_row run pid b conf tasks records born (row : nat -> Observation.Milestone -> Prop) t op :=
  row t op /\ filed run pid b conf tasks born t op /\ match op with
  | Observation.Enqueue _ _ _ | Observation.Dequeue _ _ _ =>
      exists first last, born <= first /\ mutation run pid b conf tasks records t op first last
  | _ => True end.

Lemma located_earlier run pid b conf tasks records born row t op start : start <= born ->
  located_row run pid b conf tasks records born row t op -> located_row run pid b conf tasks records start row t op.
Proof.
  intros Le (Event & File & Where). split; [exact Event|]. split; [eapply filed_earlier; eassumption|]. destruct op; try exact I;
    destruct Where as (first & last & Range & Evidence); exists first,last; split; (lia || exact Evidence).
Qed.
