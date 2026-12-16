From Coq Require Import Lia List Sorting.Permutation ZArith.
From SemFlow Require Import Protocol Input Observation Workload ProductionTraceBudget.
From SemFlow Require InputPrefix ProductionComposition ProductionExecution ProductionTraceReserve.
Import ListNotations.
Local Open Scope Z_scope.

Definition roster conf := team conf Produces ++ team conf Consumes.

Lemma roster_spec conf a : In a (roster conf) <-> actor_exists conf a.
Proof.
  unfold roster. rewrite in_app_iff. split.
  - unfold team, members. rewrite !in_app_iff. intros [[H|H]|[H|H]];
      apply in_map_iff in H as (n & <- & H); apply in_seq in H;
      unfold actor_exists; cbn [role ordinal kind]; lia.
  - intro Exists. pose proof (team_member _ _ Exists) as Member.
    destruct (role a); [left|right]; exact Member.
Qed.

Lemma roster_unique conf : NoDup (roster conf).
Proof.
  apply NoDup_app; [apply ProductionTraceReserve.team_unique|apply ProductionTraceReserve.team_unique|].
  intros a P C. apply ProductionTraceReserve.team_role in P. apply ProductionTraceReserve.team_role in C. congruence.
Qed.

Lemma name_unique bytes conf rs : valid_input bytes conf rs -> forall a b,
  actor_exists conf a -> actor_exists conf b -> actor_name a = actor_name b -> a = b.
Proof.
  intro Valid. destruct (valid_input_bounds _ _ _ Valid) as (_ & Pa & Pb & Ca & Cb & _).
  assert (Range : forall a, actor_exists conf a -> 1 <= ordinal a <= 8).
  { intros [r t n]. unfold actor_exists. cbn [ordinal role kind]. destruct r,t; cbn [group_size]; lia. }
  intros a b X Y. exact (InputPrefix.actor_name_unique _ _ (Range _ X) (Range _ Y)).
Qed.

Lemma roster_names bytes conf rs : valid_input bytes conf rs -> NoDup (map actor_name (roster conf)).
Proof.
  intro Valid. pose proof (roster_unique conf) as Distinct.
  assert (All : forall a, In a (roster conf) -> actor_exists conf a) by (intros a; apply roster_spec).
  induction Distinct as [|a rest Fresh D IH]; [constructor|]. constructor.
  - intro H. apply in_map_iff in H as (b & Eq & InB). apply Fresh.
    rewrite (name_unique _ _ _ Valid b a (All b (or_intror InB)) (All a (or_introl eq_refl)) Eq) in InB. exact InB.
  - apply IH. intros b H. exact (All b (or_intror H)).
Qed.

Definition track events a := filter (fun e => actor_key_eqb (who e) a) events.

(* Stable partition uses the exact string comparison of actor_history. *)
Theorem partition_timeline bytes conf rs events : valid_input bytes conf rs ->
  (forall e, In e events -> actor_exists conf (who e)) ->
  Permutation events (flat_map (track events) (roster conf)).
Proof.
  intros Valid Known.
  pose proof (roster_names _ _ _ Valid) as Unique.
  pose proof (distribution_complete (fun e => actor_name (who e)) String.eqb String.eqb_eq
    _ events Unique) as Partition.
  unfold distribute in Partition. rewrite map_map in Partition. rewrite flat_map_concat_map.
  apply Partition. apply Forall_forall. intros e H. apply in_map, roster_spec, Known, H.
Qed.

Definition puts e := match event e with Enqueue j _ _ => [j] | _ => [] end.
Definition takes e := match event e with Dequeue j _ _ => [j] | _ => [] end.
Definition completed e := match event e with Result j _ => [j] | _ => [] end.
Definition assignment rs a := match role a with
  | Produces => tasks_for (kind a) (ordinal a) rs | Consumes => [] end.

Lemma local_results rs a p events : actor_history rs a p events ->
  flat_map puts (track events a) = assignment rs a /\
  flat_map takes (track events a) = flat_map completed (track events a).
Proof.
  intros (birth & h & Eq & Life). unfold track, assignment. rewrite Eq. clear Eq. destruct (role a).
  - induction Life; cbn [flat_map puts takes completed event stamp app] in *; intuition congruence.
  - induction Life; cbn [flat_map puts takes completed event stamp app] in *; intuition congruence.
Qed.

Lemma roster_jobs conf rs : flat_map (assignment rs) (roster conf) =
  concat (plans_for conf A rs) ++ concat (plans_for conf B rs).
Proof.
  assert (Group : forall t, flat_map (assignment rs) (members conf Produces t) = concat (plans_for conf t rs)).
  { intro t. unfold members, plans_for. rewrite flat_map_concat_map, map_map. reflexivity. }
  assert (Empty : forall t, flat_map (assignment rs) (members conf Consumes t) = []).
  { intro t. unfold members. induction (seq 1 (Z.to_nat (group_size conf Consumes t))) as [|i rest IH];
      [reflexivity|exact IH]. }
  unfold roster, team. rewrite !flat_map_app, !Group, !Empty, app_nil_r. reflexivity.
Qed.

Local Lemma flatten_tracks events actors (f : Point -> list Task) : flat_map f (flat_map (track events) actors) =
  flat_map (fun a => flat_map f (track events a)) actors.
Proof. induction actors; [reflexivity|]. cbn [flat_map]. now rewrite flat_map_app, IHactors. Qed.

Theorem actor_results bytes conf rs events pid_for : valid_input bytes conf rs ->
  (forall e, In e events -> actor_exists conf (who e)) ->
  (forall a, actor_exists conf a -> actor_history rs a (pid_for a) events) ->
  Permutation (flat_map puts events) (tasks rs) /\ Permutation (results events) (flat_map takes events).
Proof.
  intros Valid Known Life. pose proof (partition_timeline _ _ _ _ Valid Known) as Part.
  assert (Across : forall actors, (forall a, In a actors -> actor_exists conf a) ->
    flat_map puts (flat_map (track events) actors) = flat_map (assignment rs) actors /\
    flat_map takes (flat_map (track events) actors) = flat_map completed (flat_map (track events) actors)).
  { intro actors. rewrite !flatten_tracks. induction actors as [|a rest IH]; intro All; [split; reflexivity|].
    destruct (IH (fun b H => All b (or_intror H))) as (L & R).
    destruct (local_results _ _ _ _ (Life a (All a (or_introl eq_refl)))) as (P & T).
    cbn [flat_map]. now rewrite P, T, L, R. }
  destruct (Across _ (fun a => proj1 (roster_spec conf a))) as (P & T).
  split.
  - eapply Permutation_trans; [exact (Permutation_flat_map puts Part)|].
    rewrite P, roster_jobs. symmetry. exact (producer_plans_cover_input _ _ _ Valid).
  - assert (Eq : results events = flat_map completed events).
    { clear. induction events as [|e es IH]; [reflexivity|]. unfold results in *. cbn [fold_right flat_map].
      rewrite IH. unfold completed. destruct (event e); reflexivity. }
    rewrite Eq. eapply Permutation_trans; [exact (Permutation_flat_map completed Part)|].
    rewrite <- T. symmetry. exact (Permutation_flat_map takes Part).
Qed.

(* Inventory is kept explicitly, so the final permutation only follows
   once the queues in the replay have both been emptied. *)
Theorem replay_inventory conf events q : replay conf events q ->
  Permutation (flat_map takes events ++ qa q ++ qb q) (flat_map puts events).
Proof.
  induction 1 as [|past e [a b] q' Prefix IH Step]; [reflexivity|].
  rewrite !flat_map_app. cbn [flat_map]. unfold takes at 2, puts at 2.
  unfold observation_step in Step. cbn [qa qb] in IH.
  destruct (event e) as [|j|j na nb| | |j na nb| |j v|status|status];
    try (subst q'; rewrite !app_nil_r; exact IH).
  - destruct Step as (-> & _). eapply Permutation_trans; [|exact (Permutation_app_tail [j] IH)].
    rewrite app_nil_r. destruct (task_kind j); cbn [pick replace qa qb]; rewrite <- !app_assoc.
    + apply Permutation_app_head, Permutation_app_head. apply Permutation_app_comm.
    + reflexivity.
  - destruct Step as (rest & Head & -> & _). rewrite !app_nil_r, <- app_assoc.
    eapply Permutation_trans; [|exact IH]. apply Permutation_app_head.
    destruct (task_kind j); cbn [pick replace qa qb] in *; subst; [reflexivity|exact (Permutation_middle a rest j)].
  - destruct Step as (-> & _). rewrite !app_nil_r. exact IH.
Qed.

Theorem history_complete bytes conf rs events : valid_input bytes conf rs ->
  ProductionComposition.timed_history_shape conf rs events -> normal_timeline conf rs events.
Proof.
  intros Valid (Ordered & Replay & Known & pid_for & Life & Unique).
  refine (conj Ordered (conj Replay (conj _ (conj Known (ex_intro _ pid_for (conj Life Unique)))))).
  destruct (actor_results _ _ _ _ pid_for Valid Known (fun a H => proj2 (Life a H))) as (P & T).
  pose proof (replay_inventory _ _ _ Replay) as Moves. cbn [qa qb app] in Moves. rewrite app_nil_r in Moves.
  exact (Permutation_trans T (Permutation_trans Moves P)).
Qed.

Theorem history_output call conf rs s : ProductionComposition.valid_invocation call conf rs ->
  ProductionComposition.timed_history_shape conf rs (ProductionExecution.timeline s) ->
  ProductionExecution.disk_input s = ProductionExecution.input_image call ->
  ProductionExecution.disk_output s = Some (ProductionExecution.csv_bytes (csv_rows 1 (ProductionExecution.timeline s))) ->
  ProductionExecution.output_refines call conf rs s.
Proof.
  intros Valid Shape Input Output. split; [exact Input|]. eexists. split; [exact Output|].
  split; [exact (history_complete _ _ _ _ Valid Shape)|split; reflexivity].
Qed.
