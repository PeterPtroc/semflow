From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers.
From SemFlow Require Import MainReapTable ProductionActionSpan ProductionAllocation ProductionBalances
  ProductionCollectLoop ProductionCollectResume ProductionExecution ProductionFairClose ProductionFairReport
  ProductionParentHistory ProductionParentOwners ProductionPublicImage ProductionReapSlots ProductionSpawn
  ProductionRootActions ProductionTraceBudget.
From SemFlow Require ProductionParentFrame.
From SemFlow Require ConfigActors ConfigTask Input.

Local Open Scope Z_scope.

Lemma remove_reported ids slots i child : tracks_forks ids slots -> 0 <= i < Zlength slots ->
  Znth i slots = Some child -> Permutation (outstanding slots) (child :: outstanding (upd_Znth i slots None)).
Proof.
  intros Tracked Range Entry. pose proof (proj1 (proj2 Tracked)) as Unique.
  rewrite (proj2 (clear_pid_cell slots i child Range Entry Unique)).
  assert (Member : In child (outstanding slots)) by (apply outstanding_iff; rewrite <- Entry; now apply Znth_In).
  apply in_split in Member as (l & r & Split). rewrite Split in Unique |- *. rewrite remove_app. cbn [remove].
  destruct (Pos.eq_dec child child) as [_|Bad]; [|contradiction].
  pose proof (NoDup_remove_2 _ _ _ Unique) as Fresh. rewrite !notin_remove by (intro H; apply Fresh; apply in_or_app; auto).
  apply Permutation_sym, Permutation_middle.
Qed.

Lemma root_parent_actions run pid status n t : ProductionParentFrame.parent_actions run pid n t ->
  root_actions run pid status n t.
Proof.
  intros Acts j e B A S. destruct (Acts j e B A S) as [[-> Cert]|(batch & result & -> & Replay)]; [exact Cert|exact Replay].
Qed.

Section Prefix.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (c : Collector) (sid : int)
  (conf : Input.Configuration) (records : list Input.InputRecord) (tasks : list ConfigTask.TaskEntry)
  (ids : list positive) (actors : list ConfigActors.ActorCell) (start : nat).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let key := worker_key ids actors.
Let chain := parent_chain program run pid b cfg sid conf records tasks.

(* The suffix is the outstanding PID table, not a prediction of which
   child waitpid will return. It can be permuted at the next call site. *)
Definition parent_prefix slots t := exists done,
  Permutation ids (done ++ outstanding slots) /\ chain start t (map key done) /\ root_actions run pid (status_addr c) start t.

Lemma prefix_start t : (start <= t)%nat -> root_gap run pid (status_addr c) start t -> parent_prefix (map Some ids) t.
Proof.
  intros Time [Quiet Acts]. exists []. cbn [app map]. rewrite (proj2 (spawn_fills_pid_table ids)).
  split; [apply Permutation_refl|]. split; [now apply parent_gap|exact Acts].
Qed.

Lemma prefix_empty slots t u : parent_prefix slots t -> chain t u [] ->
  root_actions run pid (status_addr c) t u -> parent_prefix slots u.
Proof.
  intros (done & Perm & Prior & Before) Gap After. exists done. split; [exact Perm|].
  split; [|exact (root_actions_join _ _ _ _ _ _ Before After)].
  rewrite <- (app_nil_r (map key done)). eapply parent_join; eassumption.
Qed.

Theorem prefix_guard : Zlength ids = Zlength actors -> NoDup ids ->
  call_guard call run c ids (reported_chain program call run c sid conf records tasks actors)
    (closed_chain program call run c sid conf records tasks) parent_prefix.
Proof.
  intros Size Distinct. split; [|split].
  - intros slots n t Prefix Time [Quiet Acts]. eapply prefix_empty; [exact Prefix|now apply parent_gap|exact Acts].
  - intros slots i child t u (done & Perm & Prior & Before) Tracked Range Entry (Report & Acts & _).
    exists (done ++ [child]). split.
    + rewrite <- app_assoc. eapply Permutation_trans; [exact Perm|].
      apply Permutation_app_head. exact (remove_reported ids slots i child Tracked Range Entry).
    + split; [|exact (root_actions_join _ _ _ _ _ _ Before (root_parent_actions _ _ _ _ _ Acts))].
      rewrite map_app. cbn [map]. unfold key. rewrite (reaped_actor _ _ _ _ _ Size Distinct Tracked Range Entry).
      eapply parent_join; [exact Prior|exact Report].
  - intros slots bit r w Prefix (Close & Acts & _). eapply prefix_empty; [exact Prefix|exact Close|now apply root_parent_actions].
Qed.

(* The parent may have acquired at the final instant of the prefix. Its
   release is outside the scan and is not an induction hypothesis. *)
Theorem prefix_owners t done rest picked :
  let plan := fork_plan pid ids actors records (done ++ rest) picked in
  chain start t (map key done) -> public_interval program b cfg tasks run start (S t) ->
  parent_step program call run b cfg sid conf records tasks start (S t) plan /\
  balance run start plan pid t = map Report (map key rest).
Proof.
  intros plan Prior Interval.
  assert (Credit : balance run start plan pid start = map Report (map key done ++ map key rest)).
  { rewrite balance_start, <- map_app. unfold plan, fork_plan. cbn [grant]. destruct Pos.eq_dec; [reflexivity|contradiction]. }
  split.
  - intros target ac na nb live i q paid Range Acquire Event _ Free Public Rep Book _ _.
    destruct (Nat.eq_dec target t) as [->|Earlier]; [left; intros j p op B; lia|].
    exact (parent_target _ _ _ _ _ _ _ _ _ start (S t) plan _ _ _ Prior (Nat.le_refl _)
      eq_refl (or_introl eq_refl) Interval (map key rest) Credit target ac na nb live i q paid ltac:(lia) (proj2 Range) Acquire Event Free Public Rep Book).
  - exact (parent_balance _ _ _ _ _ _ _ _ _ start plan _ _ _ Prior (Nat.le_refl _) (map key rest) Credit).
Qed.
End Prefix.
