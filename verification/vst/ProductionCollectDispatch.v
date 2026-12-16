From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainChildCounts MainReapProducer MainReapTable MainReapTraceReturn
  ProcessCore ProcessSleep ProductionCollectBack ProductionCollectFields ProductionCollectLoop ProductionCollectStart
  ProductionCommitSpan ProductionControl ProductionExecution ProductionRootSpan ProductionLedger ProductionParent ProductionReapReport ProductionSpawn
  ProductionTraceFields ProductionWaitFrame ProductionWorkerDispatch TraceRecordProof WaitStatus.
From SemFlow Require ConfigActors Input MainReapReport ProductionComposition ProductionDiagnostics ProgramLink
  WorkerActorResources WorkerSpawnResources WritevMemory.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation success := (ExitedWith Int.zero).
Local Notation role := WorkerActorResources.actor_is_producer.
Definition actor_bit a := lane_bit (Input.kind (ConfigActors.actor_key a)).
Definition report_return c te i := Returnstate (Vint Int.zero)
  (reap_trace_cont (loop_k c) (collector_env c) te (config_addr c) i Int.zero success).
Definition report_regs c te i := MainReapProducer.reap_temps te (config_addr c) i Int.zero success.
Definition branch_at c te produces := fun m => parent_at_producer_branch (loop_k c) (collector_env c) te m produces.
Definition dispatch_at c te := MainReapProducer.before_close_dispatch (loop_k c) (collector_env c) te.
Definition close_at c te typ := at_reap_close (loop_k c) (collector_env c) te (run_addr c) (config_addr c) typ.

Local Ltac open_cells := unfold collector_frame, collect_frame, parent_wait_frame, spawn_frame, table_frame,
  collector_data, parent_payload.

Theorem fair_report_branch points program call run c sid conf actors tasks slots xs i te jm n :
  let R := collector_data c sid conf actors tasks xs in let regs := report_regs c te i in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  back_site call run c slots R te jm (report_return c te i) n ->
  exists v, (n <= v)%nat /\ local_actions run (root_pid call) n v /\ PTree.get _actor regs = Some (actor_at (config_addr c) i) /\
    back_site call run c slots R regs jm (branch_at c regs (role (Znth i actors))) v.
Proof.
  intros R regs Linked Exec Fair Healthy Private Range Size (Ledger & Regs & Outside & Own & At).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Ledger (reap_trace_success_routes_control _ (loop_k c) (collector_env c) te (config_addr c) i Int.zero success) At)
    as (t & Later & Q1 & Inv & Checked).
  destruct (collect_role_field (config_addr c) actors i Range Size) as (rest & Split).
  set (cell := role_cell (actor_at (config_addr c) i) (role (Znth i actors))).
  assert (Guard : refresh_guard (shared_addr c) (m_dry jm) (reap_memory (cell * TT)%logic)).
  { eapply collect_refresh; [exact Private|exact Outside|exact Own|].
    unfold R. open_cells. rewrite Split. unfold cell.
    assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room at 2. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (deadline_local_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Inv Guard (reap_role_guarded program (loop_k c) (collector_env c) te (config_addr c) i Int.zero success
      (role (Znth i actors)) TT Linked eq_refl) Checked) as (v & Last & Q2 & Final & End).
  exists v. split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Q1 Q2)|]. split; [apply MainReapProducer.selected_actor_temp|].
  refine (conj Final (conj _ (conj Outside (conj Own End)))).
  unfold back_regs, collector_registers, regs, report_regs, MainReapProducer.reap_temps, MainReapReport.decoded_temps.
  rewrite !PTree.gso by discriminate. exact Regs.
Qed.

Local Lemma split_counts c sid conf actors tasks slots :
  exists F, forall xs, collector_frame c slots (Vint Int.zero) (collector_data c sid conf actors tasks xs) =
    (producers_at (counts_addr c) xs * (ConfigActors.actor_array actors (Vptr (config_addr c) Ptrofs.zero) * F))%logic.
Proof.
  open_cells.
  match goal with |- exists _, forall _, (?err * (?status * (?table * (?size *
    ((?array * (?texts * (?tasks * (?args * (?cfg * _))))) * ?reserve)))))%logic = _ =>
    exists (err * status * table * size * texts * tasks * args * cfg * reserve)%logic end.
  intro xs. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Definition producer_regs te typ count := PTree.set _t'9 (bool2val (Z.eqb count 1))
  (MainReapProducer.decremented_temps te typ count).

Theorem fair_producer_dispatch points program call run c sid conf actors tasks slots xs i te jm n count :
  let R := collector_data c sid conf actors tasks in let typ := actor_bit (Znth i actors) in
  let next := updated_count typ xs count in let regs := producer_regs te typ count in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> counts_addr c <> shared_addr c -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  1 <= count <= Int.max_unsigned -> Zlength xs = 2 -> Znth (kind_code typ) xs = vint count ->
  PTree.get _actor te = Some (actor_at (config_addr c) i) -> private_to (shared_addr c) (R next) ->
  back_site call run c slots (R xs) te jm (branch_at c te true) n ->
  exists u v after, (n <= u < v)%nat /\ local_actions run (root_pid call) n v /\
    action_at run u = Some (KernelEvent (ProcessAction (root_pid call) CStep)) /\
    PTree.get _actor regs = Some (actor_at (config_addr c) i) /\
    back_site call run c slots (R next) regs after (dispatch_at c regs) v.
Proof.
  intros R typ next regs Linked Exec Fair Healthy Private Prod Range Size Bounds Len Entry Actor New
    (Ledger & Regs & Outside & Own & At).
  destruct (split_counts c sid conf actors tasks slots) as (F & Split). fold R in Split.
  destruct (ProductionTraceFields.actor_trace_fields (config_addr c) actors i Range Size) as (rest & Fields).
  set (kind := MainReapProducer.kind_cell (actor_at (config_addr c) i) typ).
  change (ConfigActors.actor_array actors (Vptr (config_addr c) Ptrofs.zero) = (kind * rest)%logic) in Fields.
  assert (Guard : refresh_guard (shared_addr c) (m_dry jm)
    (reap_memory (kind * (producers_at (counts_addr c) xs * (rest * F * TT)))%logic)).
  { eapply collect_refresh; [exact Private|exact Outside|exact Own|]. rewrite Split, Fields. cancel. }
  destruct (deadline_local_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Ledger Guard (reap_producer_guarded program (loop_k c) (collector_env c) te (config_addr c) (actor_ofs i) typ
      (counts_addr c) xs count (rest * F * TT)%logic Linked Actor eq_refl Len Entry) At) as (t & Later & Q1 & Inv & Before).
  pose proof (collect_frame_private c slots (Vint Int.zero) _ Private Outside) as All. rewrite Split in All, Own.
  destruct (deadline_local_contract _ _ _ _ _ _ _ _ Linked Exec Fair Healthy (ledger_local_frame _ _ _ _) Inv Before
    (at_control_peer points program _ _ _ _ _ _)
    ltac:(apply edit_source; intro m; eapply stack_store with (id := _producers) (slot := counts_addr c)
        (ty := MainChildEntry.producer_counts_type); [intro Eq; discriminate Eq|reflexivity|]; intro fresh;
      eapply (MainReapProducer.indexed_producer_lvalue _ _ _ _ _ _ typ); [reflexivity|apply PTree.gss])
    (collect_store_contract _ _ _ c te jm typ xs count _ Prod All Own))
    as (u & Write & QStore & Action & Kept & after & Stored & Cells & _).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
    Kept (reap_sets_last_producer_control program (loop_k c) (collector_env c) te typ count Bounds) Stored)
    as (v & Last & Q2 & Final & End).
  exists u, v, after. split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Q1 (deadline_local_join _ _ _ _ _ QStore Q2))|]. split; [exact Action|].
  split; [unfold regs, producer_regs, MainReapProducer.decremented_temps; rewrite !PTree.gso by discriminate; exact Actor|].
  refine (conj Final (conj _ (conj New (conj _ End)))).
  - unfold back_regs, collector_registers, regs, producer_regs, MainReapProducer.decremented_temps.
    rewrite !PTree.gso by discriminate. exact Regs.
  - rewrite Split. exact Cells.
Qed.

Definition next_counts a xs count :=
  if role a then updated_count (actor_bit a) xs count else xs.
Definition must_close a count := andb (role a) (Z.eqb count 1).
Definition dispatch_result call run c slots R a count n :=
  if must_close a count then exists te jm,
    back_site call run c slots R te jm (close_at c te (actor_bit a)) n
  else collect_boundary call run c slots R n.

(* The heap used for the type test is refreshed after the decrement. No
   shared snapshot is carried over either the log call or the loop edge. *)
Theorem fair_collect_dispatch points program call run c sid conf actors tasks slots xs i te jm n count :
  let R := collector_data c sid conf actors tasks in let a := Znth i actors in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> counts_addr c <> shared_addr c -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  Zlength (outstanding slots) < 32 ->
  (role a = true -> 1 <= count <= Int.max_unsigned /\ Zlength xs = 2 /\ Znth (kind_code (actor_bit a)) xs = vint count) ->
  private_to (shared_addr c) (R (next_counts a xs count)) ->
  back_site call run c slots (R xs) te jm (report_return c te i) n ->
  exists v, (n <= v)%nat /\ local_actions run (root_pid call) n v /\ dispatch_result call run c slots (R (next_counts a xs count)) a count v.
Proof.
  intros R a Linked Exec Fair Healthy Private Prod Range Size Bound Positive New Site.
  destruct (fair_report_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Private Range Size Site)
    as (t & Later & Prefix & Actor & Branch).
  set (regs := report_regs c te i) in *. fold a in Branch. unfold dispatch_result, must_close, next_counts in *.
  destruct (role a) eqn:Role.
  - destruct (Positive eq_refl) as (Bounds & Len & Entry).
    destruct (fair_producer_dispatch points program call run c sid conf actors tasks slots xs i regs jm t count
      Linked Exec Fair Healthy Private Prod Range Size Bounds Len Entry Actor New Branch)
      as (u & v & after & Times & Middle & Write & Kept & Dispatch).
    set (typ := actor_bit (Znth i actors)) in *.
    set (temps := producer_regs regs typ count) in *.
    assert (Flag : PTree.get _t'9 temps = Some (bool2val (Z.eqb count 1))) by apply PTree.gss.
    cbn [andb]. destruct (Z.eqb count 1) eqn:Last.
    + destruct Dispatch as (Ledger & Regs & Outside & Own & At).
      destruct (ProductionTraceFields.actor_trace_fields (config_addr c) actors i Range Size) as (rest & Fields).
      set (kind := MainReapProducer.kind_cell (actor_at (config_addr c) i) typ).
      change (ConfigActors.actor_array actors (Vptr (config_addr c) Ptrofs.zero) = (kind * rest)%logic) in Fields.
      assert (Guard : refresh_guard (shared_addr c) (m_dry after) (reap_memory (kind * TT)%logic)).
      { eapply collect_refresh; [exact Private|exact Outside|exact Own|]. open_cells. rewrite Fields.
        assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
        rewrite <- Room at 2. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
      destruct (proj1 Regs) as (Run & Cfg & _).
      destruct (deadline_local_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
        Ledger Guard (reap_close_guarded program (loop_k c) (collector_env c) temps (run_addr c) (config_addr c)
          (config_addr c) (actor_ofs i) typ TT Linked eq_refl Flag Kept Run Cfg) At) as (w & Time & Post & Final & End).
      exists w. split; [lia|]. split; [exact (deadline_local_join _ _ _ _ _ Prefix (deadline_local_join _ _ _ _ _ Middle Post))|]. exists temps, after. exact (conj Final (conj Regs (conj Outside (conj Own End)))).
    + destruct (fair_skip_close _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Bound Flag Dispatch) as (w & Time & Post & Done).
      exists w. split; [lia|]. exact (conj (deadline_local_join _ _ _ _ _ Prefix (deadline_local_join _ _ _ _ _ Middle Post)) Done).
  - destruct Branch as (Ledger & Regs & Outside & Own & At).
    destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair (ledger_local_frame _ _ _ _)
      Ledger (reap_nonproducer_skips_close_control _ (loop_k c) (collector_env c) regs) At)
      as (v & Time & Middle & Final & End).
    set (temps := PTree.set _t'9 (vint 0) (PTree.set _t'15 (bool2val false) regs)).
    assert (Current : back_regs c temps slots).
    { unfold back_regs, collector_registers, temps. rewrite !PTree.gso by discriminate. exact Regs. }
    destruct (fair_skip_close points program call run c slots (R xs) temps jm v Linked Exec Fair Healthy Bound
      (PTree.gss _ _ _) (conj Final (conj Current (conj Outside (conj Own End))))) as (w & Last & Post & Done).
    exists w. split; [lia|]. exact (conj (deadline_local_join _ _ _ _ _ Prefix (deadline_local_join _ _ _ _ _ Middle Post)) Done).
Qed.
