From SemFlow Require Import ProductionRootActions ProductionRootSpan.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import MainClight MainForkEntry MainReapTable ProcessCore ProcessSleep ProductionCollectBack
  ProductionCollectCounts ProductionCollectDispatch ProductionCollectLoop ProductionCollectStart ProductionExecution
  ProductionCommitSpan ProductionParent ProductionReapReport ProductionReapSlots ProductionSpawn.
From SemFlow Require ConfigActors ConfigOwned ConfigTask MainReapProducer ProductionComposition ProductionDiagnostics
  ProgramLink WorkerActorResources WorkerSpawnResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation role := WorkerActorResources.actor_is_producer.

Definition live_payload c sid conf actors tasks slots := collector_data c sid conf actors tasks (live_counts actors slots).
Definition close_regs te bit := PTree.set _t'14 (TraceRecordProof.vint (TraceRecordProof.kind_code bit)) te.
Definition close_return c te := Returnstate (Vint Int.zero) (MainReapProducer.close_cont (loop_k c) (collector_env c) te).

Section Calls.
Context (call : Invocation) (run : ConcreteRun) (c : Collector) (ids : list positive)
  (actors : list ConfigActors.ActorCell) (payload : list (option positive) -> mpred)
  (reported : Z -> positive -> nat -> nat -> Prop) (closed : bool -> nat -> nat -> Prop).

(* Both callees receive the already cleared PID table. Only the trace call
   sees the old producer counts. The caller's temporaries survive each call. *)
Definition report_call_contract (inv : loop_guard) := forall slots i child te jm t,
  let next := upd_Znth i slots None in
  inv slots t -> tracks_forks ids slots -> 0 <= i < Zlength slots -> Znth i slots = Some child ->
  PTree.get _index te = Some (counter i) -> PTree.get _pid__1 te = Some (pid_result child) ->
  back_site call run c next (payload slots) te jm (report_control (caller c) (pid_addr c) (counts_addr c)
    (status_addr c) te (run_addr c) (config_addr c) i child) t ->
  exists u after, (t <= u)%nat /\ reported i child t u /\
    back_site call run c next (payload slots) te after (report_return c te i) u.

Definition close_call_contract (inv : loop_guard) := forall slots bit te jm u,
  inv slots u ->
  tracks_forks ids slots -> live_count actors slots bit = 0 ->
  back_site call run c slots (payload slots) te jm (close_at c te bit) u ->
  exists w after, (u <= w)%nat /\ closed bit u w /\
    back_site call run c slots (payload slots) (close_regs te bit) after (close_return c (close_regs te bit)) w.

Definition call_guard (inv : loop_guard) := guard_gap call run c inv /\
  (forall slots i child t u, inv slots t -> tracks_forks ids slots -> 0 <= i < Zlength slots ->
    Znth i slots = Some child -> reported i child t u -> inv (upd_Znth i slots None) u) /\
  (forall slots bit r w, inv slots r -> closed bit r w -> inv slots w).

Definition call_history slots i child (_ _ : nat) t v :=
  let a := Znth i actors in let bit := actor_bit a in
  let last := role a = true /\ live_count actors (upd_Znth i slots None) bit = 0 in
  let quiet := local_actions run (root_pid call) in
  exists u, (t <= u <= v)%nat /\ reported i child t u /\
    ((~ last /\ quiet u v) \/ (last /\ exists r w, (u <= r <= w)%nat /\ (w <= v)%nat /\
      quiet u r /\ closed bit r w /\ quiet w v)).
End Calls.

Theorem fair_collect_resume points program call run c sid conf actors tasks ids launch start finish reported closed inv :
  let payload := live_payload c sid conf actors tasks in let b := shared_addr c in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> run_addr c <> b -> counts_addr c <> b -> flag_addr c <> b ->
  (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) ->
  Zlength ids = Zlength actors -> Zlength actors <= 32 ->
  call_guard call run c ids reported closed inv ->
  report_call_contract call run c ids payload reported inv -> close_call_contract call run c ids actors payload closed inv ->
  report_resume call run c ids launch start finish payload (call_history call run actors reported closed) inv.
Proof.
  intros payload b Linked Exec Fair Healthy Private Run Prod Flag Text Size Bound (Gap & Log & Publish) Report Close.
  intros slots n j u t i child forked Prior Later Tracked Range Entry Time Launch Events Site.
  set (next := upd_Znth i slots None).
  destruct (cleared_slots _ _ _ _ Tracked Range Entry) as (Kept & Decrease & Absent). fold next in Decrease, Kept.
  pose proof (proj1 Tracked) as Len. pose proof (outstanding_bound slots).
  assert (Less : Zlength (outstanding next) < 32) by lia.
  destruct Site as (Ledger & te & jm & Regs & Index & Pid & Remaining & Outside & Own & At).
  assert (Saved : back_regs c te next).
  { split; [exact Regs|]. rewrite Decrease, Z.sub_add. exact Remaining. }
  destruct (Report slots i child te jm t Prior Tracked Range Entry Index Pid
    (conj Ledger (conj Saved (conj Outside (conj Own At))))) as (s & after & Logged & Row & Return).
  destruct (live_count_dispatch actors slots i child ltac:(lia) Bound Range Entry) as (Value & Update & Last).
  fold next in Update, Last. set (a := Znth i actors) in *. set (count := live_count actors slots (actor_bit a)) in *.
  assert (New : private_to b (payload next)).
  { pose proof (proj1 (proj2 Private)) as Cfg. unfold b in *.
    intro bytes. apply WorkerSpawnResources.sepcon_private; [apply parent_payload_outside|apply caller_reserve_outside]; assumption. }
  unfold payload, live_payload in New. rewrite <- Update in New.
  destruct (fair_collect_dispatch points program call run c sid conf actors tasks next (live_counts actors slots)
    i te after s count Linked Exec Fair Healthy Private Prod ltac:(lia) Bound Less Value New Return)
    as (r & Later' & Prefix & Dispatch).
  fold a in Dispatch. rewrite Update in Dispatch. unfold dispatch_result in Dispatch.
  pose proof (Gap next s r (Log slots i child t s Prior Tracked Range Entry Row) Later' (root_gap_local _ _ _ _ _ Prefix)) as Ready.
  destruct (must_close a count) eqn:Decision.
  - destruct Dispatch as (regs & base & Called). destruct (proj1 Last eq_refl) as (Role & Empty).
    destruct (Close next (actor_bit a) regs base r Ready Kept Empty Called) as (w & result & Finished & Record & Back).
    destruct (fair_close_return _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy Less Back) as (v & Final & Suffix & Done).
    exists v. split; [lia|]. split; [|exact (conj (Gap next w v (Publish next _ r w Ready Record) Final (root_gap_local _ _ _ _ _ Suffix)) Done)]. exists s. split; [lia|]. split; [exact Row|].
    right. split; [exact (conj Role Empty)|]. exists r, w. split; [lia|]. split; [lia|].
    exact (conj Prefix (conj Record Suffix)).
  - exists r. split; [lia|]. split; [|exact (conj Ready Dispatch)]. exists s. split; [lia|]. split; [exact Row|].
    left. split; [|exact Prefix]. intro End. discriminate (proj2 Last End).
Qed.
