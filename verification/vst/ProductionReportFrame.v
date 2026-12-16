From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import MainReapTraceReturn ProcessCore ProductionCollectBack ProductionCollectDispatch
  ProductionCollectFields ProductionCollectLoop ProductionCollectStart ProductionConsumerRecord ProductionControl
  ProductionExecution ProductionHeldEvent ProductionParent ProductionReapReport ProductionSpawn ProductionStartupFrame
  ProductionTraceBudget ProductionTraceCall ProductionTraceFields ProductionWaitFrame TraceRecordProof WaitStatus.
From SemFlow Require ConfigActors MainWait WritevMemory.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition saved_collector c slots R jm := Mem.valid_block (m_dry jm) (shared_addr c) /\
  (collector_frame c slots (Vint Int.zero) R * TT)%logic (m_phi jm).

(* The parent has cleared this child's PID, but has not yet decremented
   the producer count. Keep the two resources independent across logging. *)
Lemma collector_mutex_resources c slots sid conf actors tasks counts :
  let R := collector_data c sid conf actors tasks counts in
  collector_private c -> private_to (shared_addr c) R ->
  mutex_resources (collector_errno c) (shared_addr c) (run_addr c) sid (saved_collector c slots R).
Proof.
  intros R Private Outside jm (Valid & Own). split; [exact Valid|].
  unfold collector_frame, collect_frame, parent_wait_frame in Own.
  match type of Own with context [(errno_bytes _ _ * ?F)%logic] => exists (errno_addr c),(errno_offset c),F end.
  refine (conj eq_refl (conj (proj1 (proj2 (proj2 Private))) (conj _ (conj Own _)))).
  - split; [exact (collect_frame_private c slots (Vint Int.zero) R Private Outside)|].
    intros after Held. eapply owned_run_loads with (F := TT).
    assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Held].
    unfold R, collector_data, spawn_frame, table_frame, parent_payload.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - intros after Live Saved. now split.
Qed.

Lemma collector_event_fields c slots sid conf actors tasks counts i :
  let R := collector_data c sid conf actors tasks counts in
  collector_private c -> private_to (shared_addr c) R -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  event_fields (shared_addr c) (config_addr c) i (Znth i actors) None (saved_collector c slots R).
Proof.
  intros R Private Outside Index Size jm (Live & Own).
  destruct (ProductionTraceFields.actor_trace_fields (config_addr c) actors i Index Size) as (A & Actor).
  set (P := collector_frame c slots (Vint Int.zero) R).
  assert (Expose : exists F, P = consumer_fields (config_addr c) i (Znth i actors) None F).
  { unfold P, collector_frame, collect_frame, parent_wait_frame, spawn_frame, table_frame, R, collector_data, parent_payload.
    rewrite Actor.
    match goal with |- exists _, (?e * (?s * (?p * (?n * (((_ * ?a) * ?t) * ?rest)))))%logic = _ =>
      exists (e * (s * (p * (n * ((a * t) * rest)))))%logic end.
    unfold consumer_fields. cbn [task_fields]. apply VST.msl.seplog.pred_ext; cancel. }
  destruct Expose as (F & Eq). exists F. cbn zeta. rewrite <- Eq.
  split; [now apply collect_frame_private|]. split; [exact Own|]. intros after Valid Frame. now split.
Qed.

Definition report_cont c te i := reap_trace_cont (loop_k c) (collector_env c) te (config_addr c) i Int.zero (ExitedWith Int.zero).

Lemma report_entry c te i child a :
  report_control (caller c) (pid_addr c) (counts_addr c) (status_addr c) te (run_addr c) (config_addr c) i child =
  event_call (report_cont c te i) (run_addr c) (config_addr c) i (Int.repr (Z.pos child)) None (Report a) Int.zero.
Proof. reflexivity. Qed.
