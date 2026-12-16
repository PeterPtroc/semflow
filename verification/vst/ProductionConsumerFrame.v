From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ProductionConsumerRecord ProductionConsumerTask ProductionParent ProductionReap
  ProductionRoleEntry ProductionSpawn ProductionStartupFrame ProductionTraceCall ProductionTraceFields.
From SemFlow Require Buffer ConfigActors Input ProductionWorkerStartup TraceCall WorkerSpawnResources WritevMemory.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).

(* Separate the slot once, preserving its complement as the same assertion
   through the two trace calls, semaphore calls and the work delay. *)
Definition consumer_frame ep b rb cfg i actors tasks x sid P :=
  trace_frame b rb sid P /\
  (exists eb eo F, ep = Vptr eb eo /\ eb <> b /\ P = (errno_bytes eb eo * F)%logic) /\
  (exists A, P = (trace_actor cfg i (lane (Znth i actors)) * A)%logic) /\
  forall jm, Mem.valid_block (m_dry jm) b -> ((memory_block Tsh 24 (ptr x) * P) * TT)%logic (m_phi jm) ->
    role_snapshot ep b rb cfg actors tasks (Some x) jm.

Local Lemma drop_left jm (Q P : mpred) : ((Q * P) * TT)%logic (m_phi jm) -> (P * TT)%logic (m_phi jm).
Proof.
  intro Own. rewrite (VST.msl.seplog.sepcon_comm Q P), VST.msl.seplog.sepcon_assoc in Own.
  eapply WritevMemory.use_derives; [|exact Own]. apply VST.msl.seplog.sepcon_derives;
    [apply VST.msl.seplog.derives_refl|apply (@VST.msl.log_normalize.TT_right mpred Nveric _)].
Qed.

Theorem split_consumer_frame ep b rb cfg i actors tasks x sid jm :
  role_snapshot ep b rb cfg actors tasks (Some x) jm -> TraceCall.semid_load rb sid (m_dry jm) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 -> exists P, consumer_frame ep b rb cfg i actors tasks x sid P /\
    ((memory_block Tsh 24 (ptr x) * P) * TT)%logic (m_phi jm).
Proof.
  intros [Live (eb & eo & saved & conf & producers & status & children & cells & Ptr & Err & Align & Table & Cfg & Private & Own)]
    Load Index Size.
  set (R := spawn_private rb cfg b saved conf actors tasks producers status eb eo) in *.
  set (P := spawn_frame children cells cfg (Zlength actors) R) in *. cbn [role_frame] in Own.
  assert (Read : forall m, (P * TT)%logic (m_phi m) -> run_loads rb b saved (m_dry m)).
  { intros m Frame. eapply owned_run_loads with (F := TT).
    assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Frame].
    unfold P, R, spawn_frame, table_frame, spawn_private, parent_payload. cancel;
      apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (saved = sid) as Same by (pose proof (proj2 (Read jm (drop_left jm _ _ Own))); unfold TraceCall.semid_load in *; congruence).
  exists P. split; [|exact Own]. split.
  - rewrite <- Same. exact (conj (spawn_frame_outside children cells cfg (Zlength actors) b R Table Cfg Private) Read).
  - split.
    + unfold P, R, spawn_private. rewrite ProductionWorkerStartup.expose_errno. eexists eb, eo, _. auto.
    + split.
      * destruct (ProductionTraceFields.actor_trace_fields cfg _ i Index Size) as (A & Actor).
        unfold P, R, spawn_frame, table_frame, spawn_private, parent_payload. rewrite Actor.
        match goal with |- exists _, (?p * (?q * (?err * ((?a * ?tail) * ?s))))%logic = _ =>
          exists (A * p * q * err * tail * s)%logic end.
        apply VST.msl.seplog.pred_ext; cancel.
      * intros after Valid Frame. split; [exact Valid|]. exists eb, eo, saved, conf, producers, status, children, cells.
        exact (conj Ptr (conj Err (conj Align (conj Table (conj Cfg (conj Private Frame)))))).
Qed.

Definition holding x j P := (local_task x j * P)%logic.

Lemma holding_trace ep b rb cfg i actors tasks x sid P j :
  consumer_frame ep b rb cfg i actors tasks x sid P -> x <> b -> trace_frame b rb sid (holding x j P).
Proof.
  intros ((Private & Read) & _) Apart. split.
  - intro bytes. apply WorkerSpawnResources.sepcon_private; [now apply local_task_private|apply Private].
  - intros m Own. apply Read. exact (drop_left m (local_task x j) P Own).
Qed.

Lemma holding_errno ep b rb cfg i actors tasks x sid P j :
  consumer_frame ep b rb cfg i actors tasks x sid P ->
  exists eb eo F, ep = Vptr eb eo /\ eb <> b /\ holding x j P = (errno_bytes eb eo * F)%logic.
Proof.
  intros (_ & (eb & eo & F & Ptr & Err & ->) & _). exists eb, eo, (local_task x j * F)%logic.
  refine (conj Ptr (conj Err _)). unfold holding. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Lemma holding_fields ep b rb cfg i actors tasks x sid P j :
  consumer_frame ep b rb cfg i actors tasks x sid P ->
  exists F, holding x j P = consumer_fields cfg i (Znth i actors) (Some (logged_item x j)) F.
Proof.
  intros (_ & _ & (A & ->) & _). exists (local_payload x j * A)%logic.
  unfold holding, consumer_fields. rewrite local_task_fields. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Theorem holding_snapshot ep b rb cfg i actors tasks x sid P j jm :
  consumer_frame ep b rb cfg i actors tasks x sid P -> Mem.valid_block (m_dry jm) b ->
  (holding x j P * TT)%logic (m_phi jm) ->
  role_snapshot ep b rb cfg actors tasks (Some x) jm /\ TraceCall.semid_load rb sid (m_dry jm).
Proof.
  intros ((_ & Read) & _ & _ & Back) Live Own. unfold holding in Own. split.
  - apply Back; [exact Live|]. rewrite VST.msl.seplog.sepcon_assoc in Own |- *. now apply (forget_local_task jm x j).
  - exact (proj2 (Read jm (drop_left jm _ _ Own))).
Qed.
