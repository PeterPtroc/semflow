From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Values.
From SemFlow Require Import MainReapTable ProductionCollectDispatch ProductionCollectFields
  ProductionSpawn ProductionTraceFields TraceRecordProof.
From SemFlow Require ConfigActors ConfigInit ConfigInitRefinement ConfigReadPrefix Input Protocol WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation key := ConfigActors.actor_key.

(* Holes are left in place, so that actor indices stay in fork order. *)
Fixpoint active_keys (actors : list ConfigActors.ActorCell) (slots : list (option positive)) :=
  match actors, slots with
  | a :: aa, Some _ :: ss => key a :: active_keys aa ss
  | _ :: aa, None :: ss => active_keys aa ss
  | _, _ => []
  end.
Definition producer_of bit k := match Input.role k with
  | Input.Produces => Bool.eqb (lane_bit (Input.kind k)) bit
  | Input.Consumes => false end.
Definition live_count actors slots bit := Zlength (filter (producer_of bit) (active_keys actors slots)).
Definition live_counts actors slots := [vint (live_count actors slots false); vint (live_count actors slots true)].

Lemma outstanding_bound slots : Zlength (outstanding slots) <= Zlength slots.
Proof.
  rewrite !Zlength_correct. induction slots as [|[p|] ss IH]; cbn [outstanding length]; lia.
Qed.

Lemma live_count_bounds actors slots bit : 0 <= live_count actors slots bit <= Zlength (outstanding slots).
Proof.
  unfold live_count. split; [apply Zlength_nonneg|].
  rewrite !Zlength_correct. revert actors. induction slots as [|[p|] ss IH]; intros [|a aa];
    cbn [active_keys outstanding filter length]; try lia.
  - specialize (IH aa). destruct (producer_of bit (key a)); cbn [length]; lia.
  - apply IH.
Qed.

Lemma live_count_clear actors slots i child bit :
  Zlength slots = Zlength actors -> 0 <= i < Zlength slots -> Znth i slots = Some child ->
  live_count actors slots bit =
    (if andb (role (Znth i actors)) (Bool.eqb (actor_bit (Znth i actors)) bit) then 1 else 0) +
    live_count actors (upd_Znth i slots None) bit.
Proof.
  unfold live_count. revert slots i. induction actors as [|a aa IH]; intros [|s ss] i Size Range Entry;
    rewrite ?Zlength_nil, ?Zlength_cons in Size, Range; try solve [rewrite !Zlength_correct in *; cbn [length] in *; lia].
  destruct (Z.eq_dec i 0) as [->|Other].
  - rewrite Znth_0_cons in Entry. subst s. rewrite Znth_0_cons, upd_Znth0. cbn [active_keys filter].
    unfold producer_of, WorkerActorResources.actor_is_producer, actor_bit.
    destruct (Input.role (key a)); cbn [andb]; [destruct (Bool.eqb _ _)|]; rewrite ?Zlength_cons; lia.
  - rewrite Znth_pos_cons in Entry by lia. rewrite Znth_pos_cons, upd_Znth_cons by lia.
    rewrite Zlength_cons in Size. specialize (IH ss (i-1) ltac:(lia) ltac:(lia) Entry).
    destruct s; cbn [active_keys filter]; [destruct (producer_of bit (key a))|]; rewrite ?Zlength_cons; lia.
Qed.

Theorem live_count_dispatch actors slots i child :
  let a := Znth i actors in let count := live_count actors slots (actor_bit a) in
  let next := upd_Znth i slots None in
  Zlength slots = Zlength actors -> Zlength actors <= 32 -> 0 <= i < Zlength slots -> Znth i slots = Some child ->
  (role a = true -> 1 <= count <= Int.max_unsigned /\ Zlength (live_counts actors slots) = 2 /\
    Znth (kind_code (actor_bit a)) (live_counts actors slots) = vint count) /\
  next_counts a (live_counts actors slots) count = live_counts actors next /\
  (must_close a count = true <-> role a = true /\ live_count actors next (actor_bit a) = 0).
Proof.
  intros a count next Size Bound Range Entry.
  pose proof (live_count_clear _ _ _ _ (actor_bit a) Size Range Entry) as Selected. fold a next in Selected.
  rewrite Bool.eqb_reflx, andb_true_r in Selected. fold count in Selected.
  split.
  - intro Role. rewrite Role in Selected. cbn zeta in Selected.
    pose proof (live_count_bounds actors slots (actor_bit a)) as Upper. fold count in Upper.
    pose proof (live_count_bounds actors next (actor_bit a)). pose proof (outstanding_bound slots).
    split; [change (1 <= count <= 4294967295); lia|]. unfold live_counts, count. destruct (actor_bit a); split; reflexivity.
  - split.
    + pose proof (live_count_clear _ _ _ _ false Size Range Entry) as A.
      pose proof (live_count_clear _ _ _ _ true Size Range Entry) as B. fold a next in A, B.
      unfold next_counts, updated_count, count, live_counts.
      destruct (role a), (actor_bit a); rewrite A, B; cbn [andb Bool.eqb kind_code];
        rewrite ?Z.add_0_l; try reflexivity;
        replace (1 + live_count actors next false - 1) with (live_count actors next false) by lia;
        replace (1 + live_count actors next true - 1) with (live_count actors next true) by lia; reflexivity.
    + unfold must_close. rewrite andb_true_iff, Z.eqb_eq. destruct (role a); intuition lia.
Qed.

Local Lemma group_keys bit g n :
  filter (producer_of bit) (map key (ConfigInit.group_actors g n)) =
  if producer_of bit (key (ConfigInit.new_actor g 0)) then map key (ConfigInit.group_actors g n) else [].
Proof.
  unfold ConfigInit.group_actors. induction (seq 1 (Z.to_nat n)) as [|x xs IH]; cbn [filter map];
    rewrite ?IH; unfold producer_of; cbn [key ConfigInit.new_actor Input.kind Input.role];
    destruct (ConfigInit.group_role g); try reflexivity; destruct (Bool.eqb _ _); reflexivity.
Qed.

Theorem initial_live_count accepted conf records actors tasks ids bit :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  Zlength ids = Zlength actors ->
  live_count actors (map Some ids) bit = (if bit then Input.pb_count conf else Input.pa_count conf).
Proof.
  intros (Tokens & _ & _ & Keys & _) Size.
  assert (Full : active_keys actors (map Some ids) = map key actors).
  { clear -Size. revert ids Size. induction actors as [|a aa IH]; intros [|x xs] Size;
      rewrite ?Zlength_nil, ?Zlength_cons in Size; try reflexivity; try solve [rewrite !Zlength_correct in Size; lia].
    cbn [active_keys map]. f_equal. apply IH. rewrite ?Zlength_cons in Size. lia. }
  assert (Bounds : 0 <= Input.pa_count conf /\ 0 <= Input.pb_count conf).
  { destruct Tokens. unfold Input.bounded in *. cbn [Input.pa_count Input.pb_count]. intuition lia. }
  unfold live_count. rewrite Full, Keys, ConfigInitRefinement.four_actor_groups, !map_app, !filter_app, !group_keys.
  destruct bit.
  - change (Zlength (map key (ConfigInit.group_actors 1 (Input.pb_count conf)) ++ []) = Input.pb_count conf).
    rewrite app_nil_r, Zlength_map, ConfigInit.group_actors_length by lia. reflexivity.
  - change (Zlength (map key (ConfigInit.group_actors 0 (Input.pa_count conf)) ++ []) = Input.pa_count conf).
    rewrite app_nil_r, Zlength_map, ConfigInit.group_actors_length by lia. reflexivity.
Qed.

Theorem initial_live_counts accepted conf records actors tasks ids :
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  Zlength ids = Zlength actors -> live_counts actors (map Some ids) = initial_counts conf.
Proof.
  intros Prefix Size. unfold live_counts. rewrite (initial_live_count _ _ _ _ _ _ false Prefix Size),
    (initial_live_count _ _ _ _ _ _ true Prefix Size). reflexivity.
Qed.
