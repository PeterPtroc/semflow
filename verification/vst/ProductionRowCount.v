From Coq Require Import Lia List Sorting.Permutation ZArith.
From SemFlow Require Import Input Observation ProductionResults ProductionTraceBudget ProductionTraceReserve.
Import ListNotations.
Local Open Scope nat_scope.

Definition logged (e : Point) := match csv_fields e with Some _ => true | None => false end.
Definition visible_rows events := filter logged events.

Lemma csv_count events seq : length (csv_rows seq events) = length (visible_rows events).
Proof.
  unfold visible_rows. revert seq. induction events as [|e es IH]; [reflexivity|].
  intro seq. cbn [csv_rows filter]. unfold logged, csv_row. destruct (csv_fields e) as [[name [[[[id ty] na] nb] value]]|];
    cbn [length]; now rewrite IH.
Qed.

Local Lemma results_flat events : results events = flat_map completed events.
Proof.
  induction events as [|e es IH]; [reflexivity|]. unfold results in *. cbn [fold_right flat_map].
  rewrite IH. unfold completed. destruct (event e); reflexivity.
Qed.

Local Lemma script_count rs a p events : actor_history rs a p events ->
  let h := track events a in length (visible_rows h) =
    2 * length (flat_map puts h) + 3 * length (flat_map completed h) + match role a with Produces => 1 | Consumes => 2 end.
Proof.
  intros Life h. unfold h. destruct (local_results _ _ _ _ Life) as [Jobs _]. rewrite Jobs.
  destruct Life as (birth & body & Eq & Life). unfold track, assignment. rewrite Eq. destruct (role a).
  - rewrite <- (csv_count _ 1). cbn [csv_rows csv_row csv_fields flat_map completed event stamp app].
    rewrite (producer_trace_rows _ _ _ _ _ _ Life 1).
    assert (Empty : flat_map completed body = []).
    { clear -Life. induction Life; cbn [flat_map completed event stamp app]; auto. }
    rewrite Empty. cbn [length]. lia.
  - rewrite <- (csv_count _ 1). cbn [csv_rows csv_row csv_fields flat_map completed event stamp app].
    rewrite (consumer_trace_rows _ _ _ _ _ Life 1), results_flat. cbn [length]. lia.
Qed.

Local Lemma grouped_count conf rs events pid_for :
  (forall a, actor_exists conf a -> actor_history rs a (pid_for a) events) ->
  forall r, let group := team conf r in let h := flat_map (track events) group in
  length (visible_rows h) = 2 * length (flat_map puts h) + 3 * length (flat_map completed h) +
    (match r with Produces => 1 | Consumes => 2 end) * length group.
Proof.
  intros Life r group. assert (Members : forall a, In a group -> actor_exists conf a /\ role a = r).
  { intros a H. split; [apply roster_spec; unfold roster; apply in_app_iff; destruct r; auto|exact (ProductionTraceReserve.team_role _ _ _ H)]. }
  clearbody group. induction group as [|a group IH]; [cbn [length flat_map visible_rows filter]; lia|].
  destruct (Members a (or_introl eq_refl)) as (Member & Role).
  pose proof (script_count _ _ _ _ (Life a Member)) as Here. cbn zeta in *.
  specialize (IH (fun a H => Members a (or_intror H))). rewrite Role in Here.
  cbn [flat_map length]. unfold visible_rows in *. rewrite filter_app, !flat_map_app, !app_length. lia.
Qed.

(* The five task rows include the request for the next GET. The first
   request and every REAP are accounted for separately by the roster. *)
Theorem normal_row_count bytes conf rs events : valid_input bytes conf rs -> normal_timeline conf rs events ->
  length (visible_rows events) = length (credits conf rs).
Proof.
  intros Valid (_ & _ & Results & Known & pid_for & Life & _).
  pose proof (partition_timeline _ _ _ _ Valid Known) as Part.
  pose proof (fun a H => proj2 (Life a H)) as Scripts.
  pose proof (proj1 (actor_results _ _ _ _ pid_for Valid Known Scripts)) as Puts.
  rewrite results_flat in Results.
  pose proof (Permutation_length (Permutation_flat_map completed Part)) as D.
  pose proof (Permutation_length (Permutation_flat_map puts Part)) as P.
  assert (Len : length (visible_rows events) = length (visible_rows (flat_map (track events) (roster conf)))).
  { clear -Part. unfold visible_rows. induction Part; cbn [filter length]; try congruence;
      repeat match goal with |- context [if logged ?x then _ else _] => destruct (logged x) end; cbn [length]; lia. }
  assert (T : forall js, length (flat_map task_rows js) = 5 * length js).
  { induction js as [|j rest IH]; [reflexivity|]. cbn [flat_map]. rewrite app_length, IH.
    change (5 + 5 * length rest = 5 * S (length rest)). lia. }
  pose proof (grouped_count _ _ _ _ Scripts Produces) as A. pose proof (grouped_count _ _ _ _ Scripts Consumes) as B.
  cbn zeta in A,B. rewrite Len. unfold roster in P,D |- *. unfold visible_rows in A,B |- *.
  rewrite !flat_map_app, !app_length in P,D. rewrite flat_map_app, filter_app, app_length, A, B.
  unfold credits. rewrite !app_length, !map_length, T.
  apply Permutation_length in Results. apply Permutation_length in Puts. lia.
Qed.
