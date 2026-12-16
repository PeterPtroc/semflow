From Coq Require Import Lia List PArith ZArith.
From compcert Require Import Memory.
From SemFlow Require Import MainChildLedger ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionFairSemop ProductionLedger ProductionLockedView ProductionMutexInterval ProductionMutexSchedule
  ProductionPrivateSteps ProductionSemop ProductionTimedFrame.
From SemFlow Require ProductionDiagnostics SharedInit.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

(* Only peers on the prefix up to the pending request need to respect the
   mutex protocol. The parent can remove the set after collection. *)
Definition pending_clients program b run pid n := forall t, n <= t -> private_span run pid n t ->
  client_interval program b run n t.

Lemma pending_private_set points program call run pid n b sid owner :
  execution program (linux points) call run -> live_mutex (host_of (at_state run n)) sid owner ->
  pending_clients program b run pid n -> private_set run pid n sid.
Proof.
  intros Exec Live Clients t Time Quiet.
  destruct (interval_live_mutex _ _ _ _ _ _ _ _ _ Exec Time Live (Clients t Time Quiet))
    as (next & ((values & Before & _) & _) & _). now exists values.
Qed.

Lemma attached_control_valid s b pid parent ep base c :
  attached_backing s b SharedInit.shared_size -> at_control pid parent ep b base c s -> Mem.valid_block base b.
Proof.
  intros (Attached & (bytes & Map & Size) & _) (old & current & m & _ & _ & Seen & Len & Import).
  unfold visible_mapping, uses_shared_view in Seen. rewrite Attached in Seen. cbn in Seen.
  rewrite Map in Seen. injection Seen as <-.
  change (Mem.storebytes base b 0 old = Some m) in Import.
  eapply Mem.perm_valid_block. apply (Mem.storebytes_range_perm _ _ _ _ _ Import 0%Z).
  change (Z.of_nat (length bytes) = 18328)%Z in Size. lia.
Qed.

(* Changing the caller's errno and undo record does not change any
   process's parent. Both successful and interrupted semops are covered. *)
Local Lemma timed_semop_children transition before pid batch result after child :
  timed_step transition before (ProcessAction pid (SemopEnded batch result)) after ->
  owned_child (timed_process_host after) pid child <-> owned_child (timed_process_host before) pid child.
Proof.
  intro Step. inversion Step as [|w now sleeps action self w' Idle (program & _ & Actual)| |]; subst.
  inversion Actual as [source reduced actor proc original synchronized event next region Present Live Import Reduction Export]; subst.
  inversion Reduction; subst.
  all: eapply iff_trans; [eapply set_life_keeps_parent; [exact Present|reflexivity]|reflexivity].
Qed.

Lemma ledger_semop points program pid children s batch result s' :
  production_step program (linux points) s (KernelEvent (ProcessAction pid (SemopEnded batch result))) s' ->
  ledger pid children s -> ledger pid children s'.
Proof.
  intros Move Inv child. rewrite <- (Inv child). inversion Move as [before event next Step| | |]; subst.
  eapply iff_trans; [apply (timed_semop_children _ _ _ _ _ _ child Step)|].
  unfold runtime_for. destruct uses_shared_view; reflexivity.
Qed.

Definition parent_actions run pid n t := forall j event, n <= j < t -> action_at run j = Some event ->
  event_process event = Some pid -> (event = KernelEvent (ProcessAction pid CStep) /\ c_ticket (at_state run j) pid) \/
    exists batch result, event = KernelEvent (ProcessAction pid (SemopEnded batch result)) /\ batch_replay (at_state run j) pid.

Lemma parent_private run pid n t : private_span run pid n t -> parent_actions run pid n t.
Proof.
  intros Span j event Time Act Self. destruct (proj1 (Span j event Time Act Self)) as [Tick|(batch & Eq)];
    [now left|right; eauto].
Qed.

Lemma parent_local run pid n t : local_interval run pid n t -> parent_actions run pid n t.
Proof. intros Local j event Time Act Self. left. now apply (Local j event Time Act Self). Qed.

Lemma parent_batch run pid j sid batch result : batch_event run j pid sid batch result -> parent_actions run pid j (S j).
Proof.
  intros (Batch & v & a & _ & _ & _ & Replay) t event Time Act Self. assert (t = j) as -> by lia. right. exists batch,result. split; [congruence|exact Replay].
Qed.

Lemma parent_join run pid n t u : parent_actions run pid n t -> parent_actions run pid t u -> parent_actions run pid n u.
Proof. intros L R j event Time. destruct (Nat.lt_ge_cases j t); [apply L|apply R]; lia. Qed.

Theorem ledger_parent_actions points program call run pid children n t :
  execution program (linux points) call run -> n <= t -> parent_actions run pid n t ->
  ledger pid children (at_state run n) -> ledger pid children (at_state run t).
Proof.
  intros Exec Time. induction Time as [|j Time IH]; intros Acts Start; [exact Start|].
  specialize (IH ltac:(intros z e B; apply Acts; lia) Start).
  pose proof (proj2 Exec j) as Step. destruct (action_at run j) as [event|] eqn:Act; [|now rewrite (proj1 Step)].
  assert (Dec : {event_process event = Some pid} + {event_process event <> Some pid}) by (decide equality; apply Pos.eq_dec).
  destruct Dec as [Self|Away]; [|exact (ledger_local_frame _ _ _ _ _ _ _ IH (proj2 Step) (or_introl Away))].
  destruct (Acts j event ltac:(lia) Act Self) as [Tick|(batch & result & -> & _)].
  - exact (ledger_local_frame _ _ _ _ _ _ _ IH (proj2 Step) (or_intror (proj1 Tick))).
  - exact (ledger_semop _ _ _ _ _ _ _ _ (proj2 Step) IH).
Qed.
