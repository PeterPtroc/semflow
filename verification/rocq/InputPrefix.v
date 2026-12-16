From Coq Require Import List ZArith Lia Strings.Ascii Strings.String.
From SemFlow Require Import Input DecimalPrefix.
From SemFlow Require Protocol.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* The width counts the keyword as well as its arguments. Zero means that
   the keyword cannot occur at a record boundary in this phase. *)
Definition keyword_width (configured : bool) (tag : string) : nat :=
  if configured then
    if String.eqb tag "DELAY" then 4 else if String.eqb tag "TASK" then 5 else 0
  else if String.eqb tag "CONFIG" then 6 else 0.

Definition partial_record configured pending :=
  match pending with
  | [] => True
  | kw :: _ => (List.length pending < keyword_width configured kw)%nat
  end.

Theorem legal_header_width tokens conf rs : input_tokens tokens conf rs ->
  exists kw payload unread, tokens = kw :: payload ++ unread /\
    keyword_width false kw = S (List.length payload).
Proof.
  destruct 1. exists "CONFIG", [kw; paw; pbw; caw; cbw], tail. now split.
Qed.

Theorem legal_data_width conf tokens rs : data_records conf tokens rs -> tokens <> [] ->
  exists kw payload unread, tokens = kw :: payload ++ unread /\
    keyword_width true kw = S (List.length payload).
Proof.
  destruct 1; intro Nonempty; try contradiction.
  - exists "DELAY", [name; start; work], rest. now split.
  - exists "TASK", [i; typ; p; value], rest. now split.
Qed.

Theorem partial_record_snoc configured pending t : partial_record configured pending ->
  (pending = [] -> (0 < keyword_width configured t)%nat) ->
  partial_record configured (pending ++ [t]) \/
  exists kw args, pending ++ [t] = kw :: args /\ S (List.length args) = keyword_width configured kw.
Proof.
  destruct pending as [|kw ps]; cbn [partial_record app List.length]; intros Bound First.
  - specialize (First eq_refl). destruct (Nat.eq_dec 1 (keyword_width configured t)) as [Full | Short].
    + right. exists t, []. auto.
    + left. lia.
  - rewrite length_app. cbn [List.length]. destruct (Nat.eq_dec (S (List.length ps + 1)) (keyword_width configured kw)).
    + right. exists kw, (ps ++ [t]). rewrite length_app. now split.
    + left. lia.
Qed.

Lemma data_records_append conf left past right future :
  data_records conf left past -> data_records conf right future ->
  data_records conf (left ++ right) (past ++ future).
Proof. induction 1; cbn [app]; eauto using data_records. Qed.

Lemma tasks_append past future : tasks (past ++ future) = tasks past ++ tasks future.
Proof. induction past as [|[a d | j] past IH]; cbn [app tasks]; now rewrite ?IH. Qed.

Theorem configured_prefix_extend before conf past after future :
  input_tokens before conf past -> data_records conf after future ->
  (List.length (tasks (past ++ future)) <= 100)%nat -> NoDup (map task_id (tasks (past ++ future))) ->
  input_tokens (before ++ after) conf (past ++ future).
Proof.
  intros Prefix Next Bound Unique. destruct Prefix. cbn [app].
  eapply ConfigRecord; try eassumption. now apply data_records_append.
Qed.

Lemma nodup_snoc {A} (xs : list A) (x : A) :
  NoDup xs -> ~ In x xs -> NoDup (xs ++ [x]).
Proof.
  induction 1 as [|y ys N D IH]; intro Fresh; cbn [app].
  - constructor; [simpl; tauto | constructor].
  - constructor.
    + rewrite in_app_iff. intros [InYs | [-> | []]]; [contradiction | apply Fresh; now left].
    + apply IH. intro Member. apply Fresh. now right.
Qed.

Theorem prefix_accepts_delay before conf past words a d :
  input_tokens before conf past -> data_records conf words [DelayOf a d] ->
  input_tokens (before ++ words) conf (past ++ [DelayOf a d]).
Proof.
  intros Prefix Next. apply configured_prefix_extend; try assumption;
    rewrite tasks_append, app_nil_r;
    now inversion Prefix.
Qed.

Theorem prefix_accepts_task before conf past words j :
  input_tokens before conf past -> data_records conf words [Assigned j] ->
  (List.length (tasks past) < 100)%nat -> ~ In (task_id j) (map task_id (tasks past)) ->
  input_tokens (before ++ words) conf (past ++ [Assigned j]).
Proof.
  intros Prefix Next Room Fresh. apply configured_prefix_extend; try assumption;
    rewrite tasks_append; cbn [tasks]; rewrite ?map_app, ?length_app; cbn [map List.length].
  - lia.
  - apply nodup_snoc; [now inversion Prefix | exact Fresh].
Qed.

Lemma bounded_unique word lo hi x y : bounded word lo hi x -> bounded word lo hi y -> x = y.
Proof. intros [X _] [Y _]. eapply integer_unique; eassumption. Qed.

Lemma actor_name_unique x y :
  1 <= ordinal x <= 8 -> 1 <= ordinal y <= 8 -> actor_name x = actor_name y -> x = y.
Proof.
  destruct x as [rx kx ix], y as [ry ky iy]. cbn [ordinal]. intros X Y Equal.
  destruct rx, ry, kx, ky; cbn [actor_name role kind ordinal String.append] in Equal;
    try discriminate;
    injection Equal as Digit;
    apply (f_equal nat_of_ascii) in Digit;
    change (nat_of_ascii (ascii_of_nat (Z.to_nat (48 + ix))) =
            nat_of_ascii (ascii_of_nat (Z.to_nat (48 + iy)))) in Digit;
    rewrite !nat_ascii_embedding in Digit by lia;
    assert (ix = iy) by lia; now subst iy.
Qed.

Definition bounded_groups conf :=
  forall r t, 1 <= group_size conf r t <= 8.

Lemma data_records_prefix_split conf done past remaining all :
  bounded_groups conf -> data_records conf done past ->
  data_records conf (done ++ remaining) all ->
  exists future, all = past ++ future /\ data_records conf remaining future.
Proof.
  intros Groups Prefix. revert all. induction Prefix; cbn [app]; intros all Whole.
  - exists all. auto.
  - inversion Whole; subst.
    assert (a = a0) as ->.
    { apply actor_name_unique.
      - specialize (Groups (role a) (kind a)). unfold actor_exists in *. lia.
      - specialize (Groups (role a0) (kind a0)). unfold actor_exists in *. lia.
      - congruence. }
    assert (u = u0) as -> by (eapply bounded_unique; eassumption).
    assert (v = v0) as -> by (eapply bounded_unique; eassumption).
    destruct (IHPrefix _ ltac:(eassumption)) as (future & -> & Legal). exists future. auto.
  - inversion Whole; subst.
    assert (t = t0) as -> by (destruct t, t0; cbn [type_name] in *; congruence).
    assert (id = id0) as -> by (eapply integer_unique; eassumption).
    assert (prod = prod0) as -> by (eapply bounded_unique; eassumption).
    assert (v = v0) as -> by (eapply bounded_unique; eassumption).
    destruct (IHPrefix _ ltac:(eassumption)) as (future & -> & Legal). exists future. auto.
Qed.

(* Once an accepted prefix ends at a record boundary, any parse of a legal
   extension has exactly that configuration and those leading records. *)
Theorem configured_prefix_split done conf past remaining conf' all :
  input_tokens done conf past -> input_tokens (done ++ remaining) conf' all ->
  conf' = conf /\ exists future, all = past ++ future /\ data_records conf remaining future.
Proof.
  intros Head Whole. destruct Head. cbn [app] in Whole. inversion Whole; subst.
  assert (k = k0) as <- by (eapply bounded_unique; eassumption).
  assert (pa = pa0) as <- by (eapply bounded_unique; eassumption).
  assert (pb = pb0) as <- by (eapply bounded_unique; eassumption).
  assert (ca = ca0) as <- by (eapply bounded_unique; eassumption).
  assert (cb = cb0) as <- by (eapply bounded_unique; eassumption).
  split; [reflexivity | eapply data_records_prefix_split; try eassumption].
  intros [] []; cbn [group_size pa_count pb_count ca_count cb_count]; unfold bounded in *; tauto.
Qed.

Lemma app_split_same_length {A} (xs tail ys rest : list A) :
  List.length xs = List.length ys -> xs ++ tail = ys ++ rest -> xs = ys /\ tail = rest.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Len Eq; try discriminate.
  - now split.
  - cbn [app] in Eq. injection Eq as <- Eq. apply IH in Eq as [<- <-]; [auto | now injection Len].
Qed.

Theorem legal_header_exact tag args remaining conf rs :
  S (List.length args) = keyword_width false tag ->
  input_tokens (tag :: args ++ remaining) conf rs ->
  input_tokens (tag :: args) conf [] /\ data_records conf remaining rs.
Proof.
  intros Width Whole. inversion Whole; subst.
  assert (Len : List.length args = List.length [kw; paw; pbw; caw; cbw]) by
    (change (S (List.length args) = 6%nat) in Width; now apply Nat.succ_inj in Width).
  assert (Eq : args ++ remaining = [kw; paw; pbw; caw; cbw] ++ tail) by (symmetry; assumption).
  destruct (app_split_same_length _ _ _ _ Len Eq) as [-> ->].
  split; [eapply ConfigRecord; try eassumption; solve [constructor | cbn [tasks List.length]; lia] | assumption].
Qed.

Theorem legal_data_exact conf tag args remaining rs :
  S (List.length args) = keyword_width true tag ->
  data_records conf (tag :: args ++ remaining) rs ->
  exists r future, rs = r :: future /\
    data_records conf (tag :: args) [r] /\ data_records conf remaining future.
Proof.
  intros Width Whole. inversion Whole; subst.
  - assert (Len : List.length args = List.length [actor_name a; start; work]) by
      (change (S (List.length args) = 4%nat) in Width; now apply Nat.succ_inj in Width).
    assert (Eq : args ++ remaining = [actor_name a; start; work] ++ rest) by (symmetry; assumption).
    destruct (app_split_same_length _ _ _ _ Len Eq) as [-> ->].
    eexists _, _. split; [reflexivity | split; [eapply DelayRecord; try eassumption; constructor | eassumption]].
  - assert (Len : List.length args = List.length [i; type_name t; p; value]) by
      (change (S (List.length args) = 5%nat) in Width; now apply Nat.succ_inj in Width).
    assert (Eq : args ++ remaining = [i; type_name t; p; value] ++ rest) by (symmetry; assumption).
    destruct (app_split_same_length _ _ _ _ Len Eq) as [-> ->].
    eexists _, _. split; [reflexivity | split; [eapply TaskRecord; try eassumption; constructor | eassumption]].
Qed.

(* Bounds and identity uniqueness apply across the already accepted prefix
   and the whole remaining file, so a legal next task fits the real table. *)
Theorem legal_task_extension_room before after conf past j tail :
  input_tokens (before ++ after) conf (past ++ Assigned j :: tail) ->
  (List.length (tasks past) < 100)%nat /\ ~ In (task_id j) (map task_id (tasks past)).
Proof.
  intro Whole. inversion Whole; subst.
  match goal with Bound : (List.length (tasks (past ++ Assigned j :: tail)) <= 100)%nat |- _ =>
    rewrite tasks_append, length_app in Bound; cbn [tasks List.length] in Bound
  end.
  split; [lia |]. intro Duplicate.
  match goal with Unique : NoDup (map task_id (tasks (past ++ Assigned j :: tail))) |- _ =>
    rewrite tasks_append, map_app in Unique; cbn [tasks map] in Unique;
    eapply (NoDup_remove_2 _ _ _ Unique)
  end.
  apply in_or_app. now left.
Qed.
