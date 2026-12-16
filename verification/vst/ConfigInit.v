From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigActors.
From SemFlow Require ConfigTask ConfigNumber DecimalPrefix Input Protocol.
Import ConfigTask (Word, chars, address, word_at, word_bytes, vord, bounded).

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

#[local] Instance word_default : Inhabitant Word := ConfigTask.word Vundef [].

Definition group_role (g : Z) := if g <? 2 then Input.Produces else Input.Consumes.
Definition group_kind (g : Z) := if Z.even g then Protocol.A else Protocol.B.
Definition new_actor g i :=
  actor_cell (Input.actor_key (group_role g) (group_kind g) i) (Input.delay 0 0).
Definition group_actors g n := map (fun i => new_actor g (Z.of_nat i)) (seq 1 (Z.to_nat n)).
Fixpoint init_actors g counts :=
  match counts with
  | [] => []
  | n :: rest => group_actors g n ++ init_actors (g + 1) rest
  end.

Lemma group_actors_length g n : 0 <= n -> Zlength (group_actors g n) = n.
Proof. intro Nonneg. unfold group_actors. rewrite Zlength_map, Zlength_correct, seq_length. lia. Qed.
Lemma group_actors_next g n : 0 <= n -> group_actors g (n + 1) = group_actors g n ++ [new_actor g (n + 1)].
Proof.
  intro Nonneg. unfold group_actors. replace (Z.to_nat (n + 1)) with (Z.to_nat n + 1)%nat by lia.
  rewrite seq_app, map_app. cbn [seq map]. rewrite Nat2Z.inj_add, Z2Nat.id by lia. replace (Z.of_nat 1 + n) with (n + 1) by lia. reflexivity.
Qed.
Lemma init_actors_next g counts n :
  init_actors g (counts ++ [n]) = init_actors g counts ++ group_actors (g + Zlength counts) n.
Proof.
  revert g. induction counts as [|c counts IH]; intro g.
  - cbn [app init_actors]. rewrite app_nil_r, Zlength_nil, Z.add_0_r. reflexivity.
  - cbn [app init_actors]. rewrite IH, app_assoc, Zlength_cons.
    replace (g + 1 + Zlength counts) with (g + (Zlength counts + 1)) by lia. reflexivity.
Qed.
Lemma init_actors_bound g counts : Forall (fun n => 1 <= n <= 8) counts ->
  0 <= Zlength (init_actors g counts) <= 8 * Zlength counts.
Proof.
  intro OK. revert g. induction OK as [|n counts Bound All IH]; intro g; cbn [init_actors].
  - rewrite !Zlength_nil. lia.
  - rewrite Zlength_app, group_actors_length, Zlength_cons by lia.
    specialize (IH (g + 1)). lia.
Qed.

Definition setup_fields_at sh p (ws : list Word) :=
  data_at sh (tarray (tptr tuchar) 6) (map address ws) p.
Definition field_texts sh (ws : list Word) := fold_right_sepcon (map (word_at sh) ws).

Definition role_chars := map Vubyte (ConfigWords.bytes "PPCC"%string ++ [Byte.zero]).
Definition kind_chars := map Vubyte (ConfigWords.bytes "ABAB"%string ++ [Byte.zero]).

Lemma group_indices g : 0 <= g < 4 -> g = 0 \/ g = 1 \/ g = 2 \/ g = 3.
Proof. lia. Qed.

Lemma actor_rep_new g i : 0 <= g < 4 -> 1 <= i <= 8 ->
  actor_rep (new_actor g i) =
  ([Znth g role_chars; Znth g kind_chars; Vubyte (Byte.repr (48 + i)); Vubyte Byte.zero],
   (vord (ConfigTask.lane_index (group_kind g)), (Val.of_bool (g <? 2), (vord 0, vord 0)))).
Proof.
  intros Group Ordinal.
  assert (Letter : Byte.repr (Z.of_nat (nat_of_ascii (ascii_of_nat (Z.to_nat (48 + i))))) = Byte.repr (48 + i)).
  { rewrite nat_ascii_embedding by lia. now rewrite Z2Nat.id by lia. }
  destruct (group_indices g Group) as [-> | [-> | [-> | ->]]];
    unfold actor_rep, actor_name_bytes, new_actor, ConfigWords.bytes;
    cbn [actor_key actor_delay Input.actor_name Input.role Input.kind Input.ordinal Input.startup_ms Input.work_ms
      group_role group_kind Z.ltb Z.compare Z.even Pos.compare String.append list_ascii_of_string map app];
    try change (group_role 1) with Input.Produces;
    try change (group_role 2) with Input.Consumes;
    try change (group_role 3) with Input.Consumes;
    cbn [String.append list_ascii_of_string map app]; rewrite Letter; reflexivity.
Qed.

Definition setup_literals gv :=
  (data_at Ers (tarray tuchar 5) role_chars (gv _roles) *
   data_at Ers (tarray tuchar 5) kind_chars (gv _types))%logic.
Definition capacity_field cfg k := field_at Tsh t_config [StructField _capacity] k cfg.
Definition counts_repr counts := map vord counts ++ Zrepeat Vundef (4 - Zlength counts).
Definition counts_field counts cfg :=
  field_at Tsh t_config [StructField _group_count] (counts_repr counts) cfg.

(* The caller supplies the zero delays from Config config = {0}.
   Only these fields need to be initialized before the actor loop. *)
Definition vacant_actor : reptype t_actor :=
  (default_val (tarray tuchar 4), (Vundef, (Vundef, (vord 0, vord 0)))).
Definition vacant_actors n cfg :=
  array_at Tsh t_config actors_path n 32 (Zrepeat vacant_actor (32 - n)) cfg.
Definition building cfg (k : val) counts cells :=
  (capacity_field cfg k * counts_field counts cfg * actor_table cells cfg *
    vacant_actors (Zlength cells) cfg)%logic.

Lemma counts_repr_length counts : Zlength counts <= 4 -> Zlength (counts_repr counts) = 4.
Proof. intro Room. unfold counts_repr. rewrite Zlength_app, Zlength_map, Zlength_Zrepeat; lia. Qed.
Lemma counts_repr_add counts n : Zlength counts < 4 ->
  upd_Znth (Zlength counts) (counts_repr counts) (vord n) = counts_repr (counts ++ [n]).
Proof.
  intro Room. unfold counts_repr. rewrite map_app, Zlength_app, Zlength_cons, Zlength_nil.
  change (Z.succ 0) with 1. rewrite <- app_assoc. cbn [map].
  assert (Split : Zrepeat Vundef (4 - Zlength counts) = Vundef :: Zrepeat Vundef (4 - (Zlength counts + 1))).
  { replace (4 - Zlength counts) with (1 + (4 - (Zlength counts + 1))) by lia.
    rewrite <- Zrepeat_app by lia. reflexivity. }
  rewrite Split. rewrite upd_Znth_app2 by (rewrite Zlength_map, Zlength_cons; pose proof (Zlength_nonneg (Zrepeat Vundef (4 - (Zlength counts + 1)))); lia).
  rewrite Zlength_map, Z.sub_diag, upd_Znth0. reflexivity.
Qed.

Lemma vacant_head n cfg : 0 <= n < 32 ->
  vacant_actors n cfg = (data_at Tsh t_actor vacant_actor (actor_address cfg n) * vacant_actors (n + 1) cfg)%logic.
Proof.
  intro Room. unfold vacant_actors.
  rewrite (split2_array_at Tsh t_config actors_path n (n + 1) 32) by (rewrite ?Zlength_Zrepeat; lia).
  rewrite !Zlength_Zrepeat by lia. rewrite !sublist_Zrepeat by lia.
  replace (n + 1 - n) with 1 by lia. replace (32 - n - 1) with (32 - (n + 1)) by lia.
  apply f_equal2; [|reflexivity].
  transitivity (field_at Tsh t_config (one_actor n) vacant_actor cfg).
  - apply (@array_at_len_1 ConfigWords.CompSpecs Tsh t_config actors_path n); apply JMeq_refl.
  - unfold actor_address. rewrite field_at_data_at. reflexivity.
Qed.

Lemma actor_array_add cells cfg a :
  actor_array (cells ++ [a]) cfg = (actor_array cells cfg *
    data_at Tsh t_actor (actor_rep a) (actor_address cfg (Zlength cells)))%logic.
Proof.
  unfold actor_array. rewrite map_app, Zlength_app, Zlength_cons, Zlength_nil. change (Z.succ 0) with 1.
  rewrite (split2_array_at _ _ _ _ (Zlength cells))
    by (repeat first [rewrite Zlength_app | rewrite Zlength_map | rewrite Zlength_cons | rewrite Zlength_nil]; list_solve).
  rewrite Z.sub_0_r, sublist_app1 by (rewrite ?Zlength_map; list_solve).
  rewrite sublist_same by (rewrite ?Zlength_map; list_solve).
  rewrite sublist_app2 by (rewrite ?Zlength_map; list_solve).
  rewrite Zlength_app, !Zlength_map, Zlength_cons, Zlength_nil. change (Z.succ 0) with 1.
  replace (Zlength cells - Zlength cells) with 0 by lia.
  replace (Zlength cells + 1 - Zlength cells) with 1 by lia.
  apply f_equal2; [reflexivity|].
  transitivity (field_at Tsh t_config (one_actor (Zlength cells)) (actor_rep a) cfg).
  - apply (@array_at_len_1 ConfigWords.CompSpecs Tsh t_config actors_path (Zlength cells)); apply JMeq_refl.
  - unfold actor_address. rewrite field_at_data_at. reflexivity.
Qed.

Definition configuration_counts conf := [Input.pa_count conf; Input.pb_count conf; Input.ca_count conf; Input.cb_count conf].
Definition config_header fields conf :=
  bounded (Znth 1 fields) 2 32 (Input.capacity conf) /\
  forall g, 0 <= g < 4 -> bounded (Znth (g + 2) fields) 1 8 (Znth g (configuration_counts conf)).
Definition init_reply_ok fields (reply : option Input.Configuration) :=
  match reply with
  | Some conf => config_header fields conf
  | None => ~ exists conf, config_header fields conf
  end.
Definition parse_config_spec := DECLARE _parse_config
  WITH cfg : val, p : val, sh : share, ws : list Word, ep : val, err : int, gv : globals
  PRE [ tptr t_config, tptr (tptr tuchar) ]
    PROP (Zlength ws = 6; readable_share sh; Forall (fun w => DecimalPrefix.token_has_no_space (chars w)) ws)
    PARAMS (cfg; p) GLOBALS (gv)
    SEP (building cfg (vord 0) [] []; setup_fields_at sh p ws; field_texts sh ws;
         ConfigNumber.errno_at ep err; setup_literals gv)
  POST [ tbool ] EX reply : option Input.Configuration, EX k : val, EX counts : list Z, EX e : int,
    PROP (init_reply_ok ws reply;
          match reply with
          | Some conf => k = vord (Input.capacity conf) /\ counts = configuration_counts conf
          | None => True
          end)
    RETURN (Val.of_bool (if reply then true else false))
    SEP (building cfg k counts (init_actors 0 counts); setup_fields_at sh p ws; field_texts sh ws;
         ConfigNumber.errno_at ep e; setup_literals gv).

Definition Gprog : funspecs := ltac:(with_library prog [ConfigNumber.number_spec; parse_config_spec]).

Lemma expose_field sh (ws : list Word) i : 0 <= i < Zlength ws ->
  field_texts sh ws = (word_at sh (Znth i ws) *
    (field_texts sh (sublist 0 i ws) * field_texts sh (sublist (i + 1) (Zlength ws) ws)))%logic.
Proof.
  intro Range.
  assert (Split : ws = sublist 0 i ws ++ [Znth i ws] ++ sublist (i + 1) (Zlength ws) ws).
  { rewrite <- sublist_len_1 by lia. rewrite <- !sublist_split by lia. now rewrite sublist_same. }
  rewrite Split at 1. unfold field_texts. rewrite !map_app, !fold_right_sepcon_app.
  cbn [map fold_right_sepcon]. rewrite sepcon_emp, <- !sepcon_assoc.
  f_equal. apply sepcon_comm.
Qed.

Definition parsed_counts ws counts := forall i, 0 <= i < Zlength counts ->
  bounded (Znth (i + 2) ws) 1 8 (Znth i counts).

Lemma parsed_counts_bound ws counts : parsed_counts ws counts -> Forall (fun n => 1 <= n <= 8) counts.
Proof. intro Prefix; apply Forall_Znth; intros i Range; exact (proj2 (Prefix i Range)). Qed.
Lemma parsed_counts_append ws counts n : parsed_counts ws counts -> bounded (Znth (Zlength counts + 2) ws) 1 8 n ->
  parsed_counts ws (counts ++ [n]).
Proof.
  intros Prefix Last i Range. rewrite Zlength_app, Zlength_cons, Zlength_nil in Range.
  destruct (Z_lt_ge_dec i (Zlength counts)) as [Before | End].
  - rewrite app_Znth1 by lia. apply Prefix; lia.
  - assert (i = Zlength counts) as -> by lia. rewrite app_Znth2 by lia. rewrite Z.sub_diag, Znth_0_cons. exact Last.
Qed.

Definition completed_config capacity counts :=
  Input.configuration capacity (Znth 0 counts) (Znth 1 counts) (Znth 2 counts) (Znth 3 counts).

Lemma configuration_count_list capacity counts : Zlength counts = 4 ->
  configuration_counts (completed_config capacity counts) = counts.
Proof.
  intro Full. unfold configuration_counts, completed_config. cbn [Input.pa_count Input.pb_count Input.ca_count Input.cb_count].
  apply Znth_eq_ext; [rewrite !Zlength_cons, Zlength_nil; lia |].
  intros i Index. rewrite !Zlength_cons, Zlength_nil in Index.
  assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3) as [-> | [-> | [-> | ->]]] by lia; reflexivity.
Qed.

Local Ltac flatten_config_sep := repeat progress flatten_sepcon_in_SEP.
Local Ltac expose_for_initializer :=
  repeat match goal with M := @abbreviate statement _ |- _ => subst M end;
  unfold abbreviate; try unfold Sfor; repeat rewrite <- seq_assoc; forward.
Local Ltac invalid_number_guard :=
  first [ConfigTask.impossible_guard | congruence | discriminate |
    match goal with Eq : Int.one = Int.zero |- _ => apply (f_equal Int.unsigned) in Eq; discriminate end].


(* Supply the resolved global pointer when the indexed-load tactic cannot
   infer it. The VST rule still checks evaluation and both type checks. *)
Local Ltac forward_global_array base :=
  repeat rewrite <- seq_assoc; forward0;
  [ ensure_normal_ret_assert; hoist_later_in_pre;
    match goal with post := _ : environ -> mpred |- _ => unfold post end;
    eapply semax_PTree_field_load_no_hint with (p_from_e := base);
    [ reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
    | solve_msubst_efield_denote | econstructor | solve_field_address_gen
    | search_field_at_in_SEP | auto | solve_load_rule_evaluation
    | solve_legal_nested_field_in_entailment | entailer_for_load_tac | entailer_for_load_tac ]
  | try match goal with post := _ : environ -> mpred |- _ => unfold post end;
    try match goal with |- context [remove_localdef_temp ?id ?q] =>
      replace (remove_localdef_temp id q) with q by reflexivity
    end ].

Theorem body_parse_config : semax_body ConfigWords.Vprog Gprog f_parse_config parse_config_spec.
Proof.
  start_function.
  rename H into Length, H0 into Tokens.
  assert (Range : 0 <= 1 < Zlength ws) by lia.
  pose proof (expose_field sh ws 1 Range) as CapText.
  assert (CapNoSpace : DecimalPrefix.token_has_no_space (chars (Znth 1 ws))) by (now apply Forall_Znth).
  unfold setup_fields_at. rewrite CapText. flatten_config_sep.
  forward.
  { rewrite Znth_map by lia. unfold word_at, word_bytes. entailer!. }
  rewrite Znth_map by lia.
  unfold word_at, word_bytes.
  forward_call (address (Znth 1 ws), v_capacity, Vundef, 2, 32, sh, chars (Znth 1 ws), ep, err).
  { unfold ConfigNumber.int_range. rep_lia. }
  Intros ret. destruct ret as [cap er]. Intros. cbn [fst snd] in *.
  destruct cap as [k |].
  - forward_if; try solve [invalid_number_guard].
    unfold building, capacity_field. flatten_config_sep.
    forward. forward.
    expose_for_initializer.
    set (Views := [setup_fields_at sh p ws; field_texts sh ws; setup_literals gv;
      data_at Tsh tint (vord k) v_capacity]).
    set (State := fun counts e scratch =>
      [building cfg (vord k) counts (init_actors 0 counts); ConfigNumber.errno_at ep e;
       data_at Tsh tint scratch v_count] ++ Views).
    (* Each completed group contributes its actors before the next count is read. *)
    set (Setup := fun (counts : list Z) e scratch => (PROP (Zlength counts <= 4; parsed_counts ws counts)
      LOCAL (temp _group (size_word (Zlength counts)); temp _config cfg; temp _fields p;
        lvar _capacity tint v_capacity; lvar _count tint v_count; gvars gv) (SEPx (State counts e scratch)))%assert).
    forward_loop (EX counts : list Z, EX e : int, EX scratch : val, Setup counts e scratch)
      break: (EX counts : list Z, EX e : int, EX scratch : val,
        PROP (Zlength counts = 4; parsed_counts ws counts)
        LOCAL (lvar _capacity tint v_capacity; lvar _count tint v_count)
        (SEPx (State counts e scratch))).
    + unfold Setup, State, Views, building, capacity_field, setup_fields_at.
      Exists (@nil Z) er Vundef. rewrite Zlength_nil.
      unfold parsed_counts at 1. rewrite Zlength_nil. rewrite CapText.
      cbn [app init_actors]. rewrite ?Zlength_nil.
      unfold word_at, word_bytes. entailer!.
    + unfold Setup. Intros counts e scratch. pose proof (Zlength_nonneg counts) as CountsNonnegative. forward_if.
      * assert (Group : 0 <= Zlength counts < 4).
        { rewrite (Int64.unsigned_repr (Zlength counts)) in H3
            by (change Int64.max_unsigned with 18446744073709551615; lia).
          change (Int64.unsigned (Int64.repr 4)) with 4 in H3. lia. }
        assert (Index : 0 <= Zlength counts + 2 < Zlength ws) by lia.
        set (field := Znth (Zlength counts + 2) ws).
        assert (NoSpace : DecimalPrefix.token_has_no_space (chars field)) by (subst field; now apply Forall_Znth).
        pose proof (expose_field sh ws (Zlength counts + 2) Index) as GroupText. fold field in GroupText.
        unfold State, Views; cbn [app]. unfold setup_fields_at.
        rewrite GroupText. flatten_config_sep.
        forward.
        { unfold size_word. rewrite ?add64_repr, Znth_map by lia. fold field.
          unfold word_at, word_bytes. entailer!. }
        unfold size_word. rewrite ?add64_repr, Znth_map by lia. fold field.
        unfold word_at, word_bytes.
        forward_call (address field, v_count, scratch, 1, 8, sh, chars field, ep, e).
        { unfold ConfigNumber.int_range. rep_lia. }
        Intros ret. destruct ret as [count e']. Intros. cbn [fst snd] in *.
        destruct count as [n |].
        -- forward_if; try solve [invalid_number_guard].
           assert (N : bounded field 1 8 n) by assumption. pose proof (proj2 N) as NBounds.
           assert (Prefix : parsed_counts ws (counts ++ [n])) by (apply parsed_counts_append; assumption).
           pose proof (init_actors_bound 0 counts (parsed_counts_bound ws counts ltac:(assumption))) as Base.
           unfold building, counts_field. flatten_config_sep.
           forward. forward.
           fold (vord n).
           replace (upd_Znth (Zlength counts) (counts_repr counts) (vord n)) with (counts_repr (counts ++ [n]))
             by (symmetry; apply counts_repr_add; lia).
           expose_for_initializer.
           set (Rows := fun i => init_actors 0 counts ++ group_actors (Zlength counts) (i - 1)).
           set (InnerState := fun cells =>
             [building cfg (vord k) (counts ++ [n]) cells; ConfigNumber.errno_at ep e';
              data_at Tsh tint (vord n) v_count] ++ Views).
           set (Locals := [temp _group (size_word (Zlength counts)); temp _config cfg; temp _fields p;
             lvar _capacity tint v_capacity; lvar _count tint v_count; gvars gv]).
           (* Within the current group, exactly the first i - 1 actors exist. *)
           set (Spawn := fun i => (PROP (1 <= i <= n + 1)
             (LOCALx (temp _i (vord i) :: Locals) (SEPx (InnerState (Rows i)))))%assert).
           forward_loop (EX i : Z, Spawn i)
             break: (PROP () (LOCALx Locals (SEPx (InnerState (init_actors 0 (counts ++ [n])))))).
           ++ unfold Spawn, InnerState, Rows, Locals, Views, building, counts_field, setup_fields_at.
              Exists 1. cbn [app]. change (1-1) with 0. change (group_actors (Zlength counts) 0) with (@nil ActorCell).
              rewrite app_nil_r, GroupText. unfold word_at, word_bytes. entailer!.
           ++ unfold Spawn. Intros i. unfold Locals, InnerState; cbn [app].
              forward. forward_if.
              ** assert (Iteration : 1 <= i <= n) by (unfold vord in *; rep_lia).
                 set (pos := Zlength (Rows i)).
                 assert (Slot : 0 <= pos < 32).
                 { unfold pos, Rows. rewrite Zlength_app, group_actors_length by lia. lia. }
                 unfold building, actor_table; flatten_config_sep. unfold actor_count.
                 fold pos. forward. forward.
                 rewrite (vacant_head pos cfg Slot). flatten_config_sep.
                 assert_PROP (field_compatible t_config (one_actor pos) cfg) as Fit.
                 { replace (data_at Tsh t_actor vacant_actor (actor_address cfg pos))
                       with (field_at Tsh t_config (one_actor pos) vacant_actor cfg)
                       by (unfold actor_address; rewrite field_at_data_at; reflexivity).
                   entailer!. }
                 pose proof (actor_address_eval cfg pos Slot Fit) as Address.
                 forward.
                 lazymatch goal with
                 | |- semax _ (PROPx _ (LOCALx (temp _actor ?p :: _) _)) _ _ =>
                     replace p with (actor_address cfg pos) by (symmetry; exact Address)
                 end.
                 unfold_data_at (data_at Tsh t_actor vacant_actor (actor_address cfg pos)).
                 unfold Views, setup_literals; cbn [vacant_actor fst snd]. flatten_config_sep.
                 assert_PROP (isptr (gv _roles)) as RolesPtr by entailer!.
                 assert_PROP (isptr (gv _types)) as TypesPtr by entailer!.
                 unfold size_word.
                 forward_global_array (gv _roles).
                 { entailer!. destruct (group_indices _ Group) as [G | [G | [G | G]]]; rewrite G; vm_compute; intuition discriminate. }
                 forward.
                 forward_global_array (gv _types).
                 { entailer!. destruct (group_indices _ Group) as [G | [G | [G | G]]]; rewrite G; vm_compute; intuition discriminate. }
                 forward.
                 forward. forward.
                 set (g := Zlength counts) in *.
                 assert (RoleCast : force_val (sem_cast_i2i I8 Unsigned (Znth g role_chars)) = Znth g role_chars)
                   by (destruct (group_indices g Group) as [G | [G | [G | G]]]; rewrite G; reflexivity).
                 assert (KindCast : force_val (sem_cast_i2i I8 Unsigned (Znth g kind_chars)) = Znth g kind_chars)
                   by (destruct (group_indices g Group) as [G | [G | [G | G]]]; rewrite G; reflexivity).
                 assert (Digit : Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.add (Int.repr 48) (Int.repr i)))) =
                                 Vubyte (Byte.repr (48 + i))).
                 { rewrite add_repr, Int.zero_ext_idem by lia.
                   rewrite zero_ext_inrange by (rewrite Int.unsigned_repr by rep_lia; change (two_p 8 - 1) with 255; lia).
                   unfold Vubyte. rewrite Byte.unsigned_repr by (change Byte.max_unsigned with 255; lia). reflexivity. }
                 replace (force_val (sem_cast_i2i I8 Unsigned (Znth g role_chars))) with (Znth g role_chars)
                   by (symmetry; exact RoleCast).
                 replace (force_val (sem_cast_i2i I8 Unsigned (Znth g kind_chars))) with (Znth g kind_chars)
                   by (symmetry; exact KindCast).
                 replace (Vint (Int.zero_ext 8 (Int.zero_ext 8 (Int.add (Int.repr 48) (Int.repr i))))) with
                   (Vubyte (Byte.repr (48 + i))) by (symmetry; exact Digit).
                 change (Vint (Int.zero_ext 8 (Int.repr 0))) with (Vubyte Byte.zero).
                 forward_if (temp _t'4 (vord (ConfigTask.lane_index (group_kind g)))).
                 { forward. entailer!.
                   destruct (group_indices g Group) as [G | [G | [G | G]]];
                     rewrite G in *; try reflexivity;
                     match goal with Eq : Int64.modu _ _ = _ |- _ => vm_compute in Eq; discriminate end. }
                 { forward. entailer!.
                   destruct (group_indices g Group) as [G | [G | [G | G]]];
                     rewrite G in *; try reflexivity;
                     match goal with Ne : Int64.modu _ _ <> _ |- _ => exfalso; apply Ne; reflexivity end. }
                 forward. forward.
                 forward.
                 unfold Spawn, InnerState, Locals, Views, setup_literals, building, actor_table, actor_count.
                 Exists (i + 1). cbn [app].
                 assert (NextRows : Rows (i + 1) = Rows i ++ [new_actor g i]).
                 { unfold Rows. fold g. replace (i + 1 - 1) with (i - 1 + 1) by lia.
                   rewrite group_actors_next by lia. rewrite app_assoc. f_equal. f_equal. f_equal. lia. }
                 rewrite NextRows, actor_array_add, Zlength_app, Zlength_cons, Zlength_nil.
                 change (Z.succ 0) with 1. fold pos.
                 unfold_data_at (data_at Tsh t_actor (actor_rep (new_actor g i)) (actor_address cfg pos)).
                 rewrite actor_rep_new by lia. cbn [fst snd].
                 unfold size_word. rewrite add_repr, add64_repr.
                 entailer!.
                 destruct (group_indices g Group) as [G | [G | [G | G]]]; rewrite G; apply derives_refl.
              ** assert (i = n + 1) as -> by (unfold vord in *; rep_lia).
                 forward.
                 unfold InnerState, Locals; cbn [app]. rewrite init_actors_next, Z.add_0_l.
                 unfold Rows. replace (n + 1 - 1) with n by lia. entailer!.
           ++ unfold InnerState, Locals. cbn [app]. forward.
              unfold Setup, State; cbn [app]. Exists (counts ++ [n]) e' (vord n).
              rewrite Zlength_app, Zlength_cons, Zlength_nil. change (Z.succ 0) with 1.
              unfold size_word. rewrite add64_repr. entailer!.
        -- forward_if; try solve [invalid_number_guard].
           assert (Invalid : init_reply_ok ws None).
           { cbn [init_reply_ok]. intros (conf & _ & Legal).
             specialize (Legal (Zlength counts) Group). fold field in Legal.
             match goal with Fail : ConfigNumber.number_outcome (chars field) _ _ None |- _ => apply Fail in Legal; exact Legal end. }
           forward. Exists (@None Input.Configuration) (vord k) counts e'.
           unfold setup_fields_at. rewrite GroupText. unfold word_at, word_bytes. entailer!.
      * assert (Complete : Zlength counts = 4).
        { rewrite (Int64.unsigned_repr (Zlength counts)) in H3
            by (change Int64.max_unsigned with 18446744073709551615; lia).
          change (Int64.unsigned (Int64.repr 4)) with 4 in H3. lia. }
        forward. unfold State; cbn [app]. Exists counts e scratch. entailer!.
    + unfold State, Views; cbn [app]. Intros counts e scratch.
      set (conf := completed_config k counts).
      assert (CountList : configuration_counts conf = counts) by (apply configuration_count_list; assumption).
      assert (Good : init_reply_ok ws (Some conf)).
      { cbn [init_reply_ok]. unfold config_header. rewrite CountList. split; [assumption |].
        intros g GroupIndex. match goal with Prefix : parsed_counts ws counts |- _ => apply Prefix; lia end. }
      forward. Exists (Some conf) (vord k) counts e. rewrite CountList. entailer!.
  - forward_if; try solve [invalid_number_guard].
    assert (Invalid : init_reply_ok ws None).
    { cbn [init_reply_ok]. intros (conf & Cap & _).
      match goal with Fail : ConfigNumber.number_outcome _ _ _ None |- _ => apply Fail in Cap; exact Cap end. }
    forward. Exists (@None Input.Configuration) (vord 0) (@nil Z) er.
    unfold setup_fields_at. rewrite CapText. unfold word_at, word_bytes. entailer!.
  Unshelve. all: make_cs_preserve ConfigNumber.CompSpecs ConfigWords.CompSpecs.
Qed.
