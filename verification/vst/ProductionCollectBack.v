From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainForkEntry MainReapProducer MainReapTable ProcessCore ProcessSleep
  ProductionCollectLoop ProductionCommitSpan ProductionControl ProductionExecution ProductionRootSpan ProductionLedger ProductionParent.
From SemFlow Require MainReapSearch MainReapStart ProductionComposition ProductionDiagnostics ProgramLink TraceRecordProof.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Definition loop_k c := MainReapSearch.after_wait_cont (caller c).
Local Notation zero := (TraceRecordProof.vint 0).

Definition back_regs c te slots := collector_registers c te /\
  PTree.get _remaining te = Some (counter (Zlength (outstanding slots) + 1)).

Definition back_site call run c slots R te jm control n :=
  ledger (root_pid call) (outstanding slots) (at_state run n) /\ back_regs c te slots /\
  private_to (shared_addr c) R /\ (collector_frame c slots (Vint Int.zero) R * TT)%logic (m_phi jm) /\
  collector_at call run c jm control n.

(* The current pid was already removed by the search. Only the local
   remaining register still counts it. *)
Theorem fair_collect_back points program call run c slots R te jm n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  Zlength (outstanding slots) < 32 -> back_site call run c slots R te jm
    (after_successful_close_dispatch (loop_k c) (collector_env c) te) n ->
  exists v, (n <= v)%nat /\ local_actions run (root_pid call) n v /\ collect_boundary call run c slots R v.
Proof.
  intros Linked Exec Fair Healthy Bound (Ledger & (Regs & Remaining) & Private & Own & At).
  set (count := Zlength (outstanding slots) + 1) in *.
  assert (Range : 1 <= count <= 32) by (unfold count; pose proof (Zlength_nonneg (outstanding slots)); lia).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Ledger (reap_decrements_remaining_control _ (caller c) (collector_env c) te count Remaining) At)
    as (t & Later & Q1 & Inv & Check).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Inv (reap_repeats_wait_or_finishes_control program (caller c) (collector_env c) te count (status_addr c)
      Linked Range eq_refl eq_refl) Check) as (v & Last & Q2 & Final & End).
  exists v. split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Q1 Q2)|]. split; [exact Final|]. unfold after_reap_loop_check in End.
  replace (count-1) with (Zlength (outstanding slots)) in End by (unfold count; lia).
  unfold count in End. destruct (outstanding slots) as [|p ps].
  - exists (MainReapStart.collect_temps te (Zlength (@nil positive))), jm, (Vint Int.zero).
    split; [|exact (conj Private (conj Own End))]. unfold collector_registers, MainReapStart.collect_temps.
    rewrite !PTree.gso by discriminate. exact Regs.
  - assert (Test : Z.eqb (Zlength (p :: ps) + 1) 1 = false) by
      (apply Z.eqb_neq; rewrite Zlength_cons; pose proof (Zlength_nonneg ps); lia).
    rewrite Test in End.
    exists te, jm, (Vint Int.zero). exact (conj Regs (conj Private (conj Own End))).
Qed.

Theorem fair_skip_close points program call run c slots R te jm n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  Zlength (outstanding slots) < 32 -> PTree.get _t'9 te = Some zero ->
  back_site call run c slots R te jm (MainReapProducer.before_close_dispatch (loop_k c) (collector_env c) te) n ->
  exists v, (n <= v)%nat /\ local_actions run (root_pid call) n v /\ collect_boundary call run c slots R v.
Proof.
  intros Linked Exec Fair Healthy Bound Skip (Ledger & Regs & Private & Own & At).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Ledger (reap_dispatch_without_close_control _ (loop_k c) (collector_env c) te Skip) At) as (t & Later & Q1 & Inv & End).
  assert (Regs' : back_regs c (PTree.set _t'11 zero te) slots).
  { unfold back_regs, collector_registers. rewrite !PTree.gso by discriminate. exact Regs. }
  destruct (fair_collect_back _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Bound
    (conj Inv (conj Regs' (conj Private (conj Own End))))) as (v & Time & Q2 & Done).
  exists v. split; [lia|exact (conj (deadline_local_join _ _ _ _ _ Q1 Q2) Done)].
Qed.

Theorem fair_close_return points program call run c slots R te jm n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  Zlength (outstanding slots) < 32 -> back_site call run c slots R te jm
    (Returnstate (Vint Int.zero) (MainReapProducer.close_cont (loop_k c) (collector_env c) te)) n ->
  exists v, (n <= v)%nat /\ local_actions run (root_pid call) n v /\ collect_boundary call run c slots R v.
Proof.
  intros Linked Exec Fair Healthy Bound (Ledger & Regs & Private & Own & At).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Ledger (reap_close_return_routes_control _ (loop_k c) (collector_env c) te Int.zero) At) as (t & Later & Q1 & Inv & End).
  assert (Regs' : back_regs c (PTree.set _t'11 zero (PTree.set _t'12 zero te)) slots).
  { unfold back_regs, collector_registers. rewrite !PTree.gso by discriminate. exact Regs. }
  destruct (fair_collect_back points program call run c slots R _ jm t Linked Exec Fair Healthy Bound
    (conj Inv (conj Regs' (conj Private (conj Own End))))) as (v & Time & Q2 & Done).
  exists v. split; [lia|exact (conj (deadline_local_join _ _ _ _ _ Q1 Q2) Done)].
Qed.
