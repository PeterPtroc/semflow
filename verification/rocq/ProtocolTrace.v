From Coq Require Import List ZArith Lia Sorting.Permutation.
From SemFlow Require Import Protocol Safety Fair Input Observation Workload.
Import ListNotations.
Local Open Scope Z_scope.

Definition protocol_queues (s : @State Task) := queues (queue (lane_a s)) (queue (lane_b s)).
Definition protocol_results (s : @State Task) := done (lane_a s) ++ done (lane_b s).
Definition protocol_actor role t actor := actor_key role t (Z.of_nat actor + 1).

(* Project the queue commits and results. Request, lifetime and time events
   require a separate instrumentation of the execution. *)
Definition commit_event (pid_for : ActorKey -> Z) time t (a : @Action Task) (s' : @State Task) : list Point :=
  let stamp_for role actor ev :=
    let key := protocol_actor role t actor in point time key (pid_for key) ev in
  let na := length (queue (lane_a s')) in
  let nb := length (queue (lane_b s')) in
  match a with
  | PutCommit actor j => [stamp_for Produces actor (Enqueue j na nb)]
  | GetCommit actor j => [stamp_for Consumes actor (Dequeue j na nb)]
  | Done actor j => [stamp_for Consumes actor (Result j (process_task j))]
  | _ => []
  end.

Inductive commit_trace start pid_for : @State Task -> list Point -> Prop :=
| CommitTraceStart : commit_trace start pid_for start []
| CommitTraceNext s t a s' time past :
    commit_trace start pid_for s past -> Step s t a s' ->
    commit_trace start pid_for s' (past ++ commit_event pid_for time t a s').

Lemma commit_trace_reachable start pid_for s past :
  commit_trace start pid_for s past -> Reachable start s.
Proof. induction 1; [constructor | eapply AfterStep; eassumption]. Qed.

Lemma reachable_has_commit_trace start pid_for (s : @State Task) :
  Reachable start s -> exists trace, commit_trace start pid_for s trace.
Proof.
  induction 1 as [|s t a s' Reach [trace Trace] Step].
  - exists []; constructor.
  - exists (trace ++ commit_event pid_for 0 t a s'); econstructor; eassumption.
Qed.

Lemma same_kind_reflect t u : same_kind t u = true -> t = u.
Proof. destruct t, u; cbn [same_kind]; congruence. Qed.

Lemma plans_kind conf rs t : Forall (fun j => task_kind j = t) (concat (plans_for conf t rs)).
Proof.
  unfold plans_for; generalize (seq 1 (Z.to_nat (group_size conf Produces t))) as indices.
  intro indices; induction indices as [|i rest IH]; cbn [map concat]; [constructor |].
  apply Forall_app; split; [|exact IH].
  apply Forall_forall; intros j J. unfold tasks_for in J.
  apply filter_In in J as [_ F]. apply Bool.andb_true_iff in F as [E _]. now apply same_kind_reflect.
Qed.

Lemma snapshot_of_reachable conf rs s :
  2 <= capacity conf -> Reachable (input_initial conf rs) s ->
  snapshot_ok (capacity conf) (protocol_queues s) (length (queue (lane_a s))) (length (queue (lane_b s))).
Proof.
  intros K R. unfold input_initial in R.
  destruct (resource_invariant _ _ _ _ _ _ K R) as [Acc Nonneg].
  pose proof (capacity_safety _ _ Acc Nonneg) as Safe.
  unfold snapshot_ok, protocol_queues. cbn [qa qb].
  destruct Safe as [SA [SB Both]]. rewrite Nat2Z.inj_add. repeat split; lia.
Qed.

Lemma Forall_app_last {T} (P : T -> Prop) xs x : Forall P (xs ++ [x]) -> P x.
Proof. rewrite Forall_app; intros [_ H]; inversion H; assumption. Qed.

Lemma results_app before after : results (before ++ after) = results before ++ results after.
Proof.
  induction before as [|p tail IH]; [reflexivity |].
  unfold results in *. cbn [fold_right app]. rewrite IH. destruct (event p); reflexivity.
Qed.

Lemma commit_step_refines conf rs pid_for time past s t a s' :
  2 <= capacity conf -> Reachable (input_initial conf rs) s -> Step s t a s' ->
  replay conf past (protocol_queues s) ->
  replay conf (past ++ commit_event pid_for time t a s') (protocol_queues s').
Proof.
  intros K R Step Replay.
  assert (Reachable (input_initial conf rs) s') as R' by (eapply AfterStep; eassumption).
  pose proof (snapshot_of_reachable conf rs s' K R') as Snap.
  unfold input_initial in R'.
  pose proof (lane_type_isolation _ _ _ _ _ _ task_kind (plans_kind conf rs A) (plans_kind conf rs B) R' t)
    as [_ [PutKind GetKind]].
  destruct Step as [s t a l Local Lock Nonneg].
  remember (select t s) as src eqn:Src in Local.
  destruct Local; destruct t; cbn [select replace_lane lane_a lane_b commit_event] in *;
    unfold protocol_queues in Replay; rewrite <- Src in Replay;
    try (rewrite app_nil_r; exact Replay).
  all: eapply ReplayNext; [exact Replay |].
  all: cbn [observation_step event protocol_queues].
  all: try reflexivity.
  all: pose proof (Forall_app_last _ _ _ ltac:(first [exact PutKind | exact GetKind])) as Typed;
    rewrite Typed; cbn [pick replace queue qa qb];
    try (exists q; split; [reflexivity |]); split; [reflexivity | exact Snap].
Qed.

Lemma commit_step_results pid_for time past s t a s' :
  Step s t a s' -> Permutation (results past) (protocol_results s) ->
  Permutation (results (past ++ commit_event pid_for time t a s')) (protocol_results s').
Proof.
  intros Step Results. destruct Step as [s t a l Local Lock Nonneg].
  rewrite results_app.
  remember (select t s) as src eqn:Src in Local.
  unfold protocol_results in *.
  destruct Local; destruct t; cbn [select] in Src; rewrite <- Src in Results;
    cbn [commit_event results fold_right event protocol_results select replace_lane lane_a lane_b done] in *;
    try (rewrite app_nil_r; exact Results).
  - eapply Permutation_trans; [apply Permutation_app_tail; exact Results | symmetry; apply Permutation_cons_append].
  - eapply Permutation_trans; [apply Permutation_app_tail; exact Results |].
    rewrite <- app_assoc. apply Permutation_app_head. symmetry. apply Permutation_cons_append.
Qed.

Theorem protocol_commit_trace_refines conf rs pid_for s past :
  2 <= capacity conf -> commit_trace (input_initial conf rs) pid_for s past ->
  replay conf past (protocol_queues s) /\ Permutation (results past) (protocol_results s).
Proof.
  intros K Trace; induction Trace as [|s t a s' time past Past [Replay Results] Step].
  - split; constructor.
  - split.
    + eapply commit_step_refines; [exact K | eapply commit_trace_reachable; exact Past | exact Step | exact Replay].
    + eapply commit_step_results; eassumption.
Qed.

Theorem terminal_commit_trace_correct bytes conf rs pid_for s past :
  valid_input bytes conf rs -> commit_trace (input_initial conf rs) pid_for s past -> terminal s ->
  replay conf past (queues [] []) /\ Permutation (results past) (tasks rs).
Proof.
  intros Valid Trace [FA FB].
  pose proof (commit_trace_reachable _ _ _ _ Trace) as Reach.
  destruct (valid_input_bounds _ _ _ Valid) as [K [_ [_ [CA [CB _]]]]].
  destruct (protocol_commit_trace_refines conf rs pid_for s past ltac:(lia) Trace) as [Replay Results].
  unfold input_initial in Reach.
  destruct (reachable_has_consumers _ _ _ _ _ _ Reach ltac:(lia) ltac:(lia)) as [NA NB].
  destruct (closure_invariant _ _ _ _ _ _ Reach) as [SA SB].
  split.
  - unfold protocol_queues in Replay.
    rewrite (finished_empty _ SA FA NA), (finished_empty _ SB FB NB) in Replay. exact Replay.
  - eapply Permutation_trans; [exact Results |]. symmetry.
    eapply Permutation_trans; [eapply producer_plans_cover_input; eassumption |].
    now apply (terminal_completed _ _ _ _ _ _ Reach NA NB).
Qed.
