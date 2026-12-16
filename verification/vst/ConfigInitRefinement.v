From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto Component.
From SemFlow Require Import ConfigClight ConfigActors ConfigInit.
From SemFlow Require ConfigDelay ConfigDelayRefinement ConfigTask ConfigTaskRefinement Input Protocol.
Import ConfigTask (chars).

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Definition spelling w := string_of_list_ascii (chars w).

Theorem config_header_grammar keyword capacity pa pb ca cb conf :
  spelling keyword = "CONFIG"%string ->
  (config_header [keyword; capacity; pa; pb; ca; cb] conf <->
   Input.input_tokens (map spelling [keyword; capacity; pa; pb; ca; cb]) conf []).
Proof.
  intro Keyword.
  destruct conf as [k p q r s]. cbn [map]. rewrite Keyword.
  unfold config_header. cbn [Input.capacity configuration_counts Input.pa_count Input.pb_count Input.ca_count Input.cb_count].
  split.
  - intros [Capacity Group]. apply Input.ConfigRecord; [exact Capacity | | | | | constructor | simpl; lia | constructor].
    + exact (Group 0 ltac:(lia)).
    + exact (Group 1 ltac:(lia)).
    + exact (Group 2 ltac:(lia)).
    + exact (Group 3 ltac:(lia)).
  - intro Legal. inversion Legal; subst. split; [assumption |].
    intros g Index. destruct (group_indices g Index) as [-> | [-> | [-> | ->]]]; assumption.
Qed.

Lemma group_actor_member g n a : 0 <= n ->
  In a (group_actors g n) <-> exists j, 1 <= j <= n /\ a = new_actor g j.
Proof.
  intro Nonnegative. unfold group_actors. rewrite in_map_iff. split.
  - intros (j & <- & Inside). apply in_seq in Inside. exists (Z.of_nat j). split; [lia | reflexivity].
  - intros (j & Bounds & ->). exists (Z.to_nat j). rewrite Z2Nat.id by lia. split; [reflexivity |].
    apply in_seq. lia.
Qed.

Lemma group_actor_key g n k : 0 <= n ->
  In k (map actor_key (group_actors g n)) <->
  Input.role k = group_role g /\ Input.kind k = group_kind g /\ 1 <= Input.ordinal k <= n.
Proof.
  intro Nonnegative. rewrite in_map_iff. split.
  - intros (a & <- & Inside). apply group_actor_member in Inside as (j & Bounds & ->); [|lia].
    cbn [new_actor actor_key Input.role Input.kind Input.ordinal]. auto.
  - destruct k as [r k j]. cbn [Input.role Input.kind Input.ordinal]. intros (-> & -> & Bounds).
    exists (new_actor g j). split; [reflexivity |]. apply group_actor_member; [lia |]. now exists j.
Qed.

Lemma four_actor_groups conf :
  init_actors 0 (configuration_counts conf) =
  group_actors 0 (Input.pa_count conf) ++ group_actors 1 (Input.pb_count conf) ++
  group_actors 2 (Input.ca_count conf) ++ group_actors 3 (Input.cb_count conf).
Proof. cbn [init_actors configuration_counts]. now rewrite app_nil_r. Qed.

Lemma actor_name_injective x y :
  1 <= Input.ordinal x <= 8 -> 1 <= Input.ordinal y <= 8 ->
  Input.actor_name x = Input.actor_name y -> x = y.
Proof.
  destruct x as [rx kx ix], y as [ry ky iy]. cbn [Input.ordinal]. intros X Y Equal.
  destruct rx, ry, kx, ky; cbn [Input.actor_name Input.role Input.kind Input.ordinal String.append] in Equal;
    try discriminate;
    injection Equal as Digit;
    apply (f_equal nat_of_ascii) in Digit;
    rewrite !nat_ascii_embedding in Digit by lia;
    assert (ix = iy) by lia; now subst iy.
Qed.

Definition actor_label a := Input.actor_name (actor_key a).

Lemma nodup_map_on {A B} (f : A -> B) xs : NoDup xs ->
  (forall x y, In x xs -> In y xs -> f x = f y -> x = y) -> NoDup (map f xs).
Proof.
  intro Unique. induction Unique as [|x xs Fresh Unique IH]; intro Injective; cbn [map]; constructor.
  - intro Member. apply in_map_iff in Member as (y & Equal & Member).
    assert (y = x) by (apply Injective; [right; exact Member | now left | exact Equal]). now subst y.
  - apply IH. intros y z Y Z Eq. apply Injective; auto with datatypes.
Qed.

Lemma group_names_unique g n : 0 <= n <= 8 -> NoDup (map actor_label (group_actors g n)).
Proof.
  intro Count. unfold group_actors. rewrite map_map. apply nodup_map_on; [apply seq_NoDup |].
  intros i j I J Eq. apply in_seq in I, J.
  unfold actor_label in Eq. apply actor_name_injective in Eq; cbn [new_actor actor_key Input.ordinal] in *; try lia.
  now injection Eq as E; lia.
Qed.

Lemma distinct_groups_have_distinct_names g h n m name :
  0 <= g < h -> h < 4 -> 0 <= n <= 8 -> 0 <= m <= 8 ->
  In name (map actor_label (group_actors g n)) -> ~ In name (map actor_label (group_actors h m)).
Proof.
  intros Before Bound N M InG InH.
  apply in_map_iff in InG as (a & <- & A), InH as (b & Same & B).
  apply group_actor_member in A as (i & I & ->), B as (j & J & ->); try lia.
  unfold actor_label in Same. apply actor_name_injective in Same; cbn [new_actor actor_key Input.ordinal] in *; try lia.
  destruct (group_indices g ltac:(lia)) as [-> | [-> | [-> | ->]]];
    destruct (group_indices h ltac:(lia)) as [-> | [-> | [-> | ->]]]; try lia; discriminate.
Qed.

Lemma all_default_delays g counts : ConfigDelayRefinement.current_delays [] (init_actors g counts).
Proof.
  unfold ConfigDelayRefinement.current_delays. apply Forall_forall. intros a InA.
  revert g InA. induction counts as [|n counts IH]; intros g InA; [contradiction |].
  cbn [init_actors] in InA. apply in_app_iff in InA as [InA | InA]; [|now apply IH in InA].
  unfold group_actors in InA. apply in_map_iff in InA as (i & <- & _). reflexivity.
Qed.

Theorem initialized_actors_match conf :
  1 <= Input.pa_count conf <= 8 -> 1 <= Input.pb_count conf <= 8 ->
  1 <= Input.ca_count conf <= 8 -> 1 <= Input.cb_count conf <= 8 ->
  let actors := init_actors 0 (configuration_counts conf) in
  ConfigDelayRefinement.listed_actors conf actors /\
  ConfigDelayRefinement.current_delays [] actors /\ Forall valid_actor actors.
Proof.
  intros PA PB CA CB actors.
  assert (Listed : forall k, In k (map actor_key actors) <-> Input.actor_exists conf k).
  { intro k. unfold actors. rewrite four_actor_groups, !map_app, !in_app_iff.
    rewrite !group_actor_key by lia.
    unfold Input.actor_exists.
    destruct k as [r k j], r, k;
      cbn [Input.group_size Input.role Input.kind Input.ordinal];
      change (group_role 0) with Input.Produces; change (group_role 1) with Input.Produces;
      change (group_role 2) with Input.Consumes; change (group_role 3) with Input.Consumes;
      change (group_kind 0) with Protocol.A; change (group_kind 1) with Protocol.B;
      change (group_kind 2) with Protocol.A; change (group_kind 3) with Protocol.B;
      intuition discriminate. }
  split.
  - split; [exact Listed |]. change (NoDup (map actor_label actors)).
    unfold actors. rewrite four_actor_groups, !map_app, !NoDup_app_iff.
    repeat apply conj; try (apply group_names_unique; lia).
    all: intros name Here Elsewhere; repeat rewrite in_app_iff in Elsewhere;
      repeat match goal with H : _ \/ _ |- _ => destruct H end;
      first [ solve [eapply (distinct_groups_have_distinct_names 0 1); try eassumption; lia]
            | solve [eapply (distinct_groups_have_distinct_names 0 2); try eassumption; lia]
            | solve [eapply (distinct_groups_have_distinct_names 0 3); try eassumption; lia]
            | solve [eapply (distinct_groups_have_distinct_names 1 2); try eassumption; lia]
            | solve [eapply (distinct_groups_have_distinct_names 1 3); try eassumption; lia]
            | solve [eapply (distinct_groups_have_distinct_names 2 3); try eassumption; lia] ].
  - split; [apply all_default_delays |].
    apply Forall_forall. intros a Member. pose proof (proj1 (Listed (actor_key a)) (in_map actor_key _ _ Member)) as Exists.
    unfold valid_actor, Input.actor_exists in *.
    destruct (Input.role (actor_key a)), (Input.kind (actor_key a)); cbn [Input.group_size] in Exists; lia.
Qed.

Theorem config_table_literals_match_clight :
  map (@gvar_init type) [v_roles; v_types] =
  map (fun s => map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) (ConfigWords.bytes s ++ [Byte.zero]))
    ["PPCC"%string; "ABAB"%string].
Proof. reflexivity. Qed.

Theorem parse_config_reply_refines keyword capacity pa pb ca cb reply :
  let fields := [keyword; capacity; pa; pb; ca; cb] in
  spelling keyword = "CONFIG"%string -> init_reply_ok fields reply ->
  match reply with
  | None => forall conf, ~ Input.input_tokens (map spelling fields) conf []
  | Some conf =>
      Input.input_tokens (map spelling fields) conf [] /\
      let actors := init_actors 0 (configuration_counts conf) in
      ConfigDelayRefinement.listed_actors conf actors /\
      ConfigDelayRefinement.current_delays [] actors /\ Forall valid_actor actors
  end.
Proof.
  cbn zeta. intros Keyword Reply. pose proof (config_header_grammar keyword capacity pa pb ca cb) as Grammar.
  destruct reply as [conf |]; cbn [init_reply_ok] in Reply.
  - split; [now apply Grammar |].
    destruct Reply as [_ Groups].
    apply initialized_actors_match;
      [exact (proj2 (Groups 0 ltac:(lia))) | exact (proj2 (Groups 1 ltac:(lia))) |
       exact (proj2 (Groups 2 ltac:(lia))) | exact (proj2 (Groups 3 ltac:(lia)))].
  - intros conf Legal. apply Reply. exists conf. now apply Grammar.
Qed.
