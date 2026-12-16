From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto Component.
From SemFlow Require Import ConfigClight ConfigActors ConfigDelay.
From SemFlow Require ConfigTask ConfigTaskRefinement Input.
Import ConfigTask (chars, word_bytes).
#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

#[local] Instance actor_key_default : Inhabitant Input.ActorKey := actor_key default.
#[local] Instance string_default : Inhabitant string := EmptyString.

Definition listed_actors conf actors :=
  (forall k, In k (map actor_key actors) <-> Input.actor_exists conf k) /\
  NoDup (map (fun a => Input.actor_name (actor_key a)) actors).
Definition current_delays records actors :=
  Forall (fun a => actor_delay a = Input.effective_delay records (actor_key a)) actors.
Definition legal_delay conf target start work a d :=
  Input.data_records conf
    ["DELAY"%string; string_of_list_ascii (chars target); string_of_list_ascii (chars start);
     string_of_list_ascii (chars work)] [Input.DelayOf a d].

Lemma name_token_exact raw a :
  word_bytes raw = actor_name_bytes a <-> string_of_list_ascii (chars raw) = Input.actor_name (actor_key a).
Proof.
  change (ConfigNumber.token_bytes (chars raw) =
    ConfigNumber.token_bytes (list_ascii_of_string (Input.actor_name (actor_key a))) <->
    string_of_list_ascii (chars raw) = Input.actor_name (actor_key a)).
  split.
  - intro Equal. apply ConfigTaskRefinement.token_bytes_injective in Equal.
    now rewrite Equal, string_of_list_ascii_of_string.
  - intro Equal. rewrite <- Equal. now rewrite list_ascii_of_string_of_list_ascii.
Qed.

Lemma delay_candidate_legal conf actors target start work i u v :
  listed_actors conf actors -> delay_candidate actors target start work i u v ->
  legal_delay conf target start work (actor_key (Znth i actors)) (Input.delay u v).
Proof.
  intros [Listed _] (Index & Name & Start & Work).
  unfold legal_delay. apply Input.DelayRecord; [now apply name_token_exact | | exact Start | exact Work | constructor].
  apply Listed, in_map. now apply Znth_In.
Qed.

Lemma legal_delay_candidate conf actors target start work k d :
  listed_actors conf actors -> legal_delay conf target start work k d ->
  exists i, actor_key (Znth i actors) = k /\
    delay_candidate actors target start work i (Input.startup_ms d) (Input.work_ms d).
Proof.
  intros [Listed _] Legal. inversion Legal; subst.
  match goal with H : Input.actor_exists conf k |- _ => apply Listed in H end.
  match goal with H : In k (map actor_key actors) |- _ =>
    apply in_map_iff in H; destruct H as (cell & Key & Member)
  end.
  apply In_Znth in Member as (i & Index & At). exists i. rewrite At. split; [exact Key |].
  unfold delay_candidate. rewrite At. refine (conj Index (conj _ (conj _ _))); try assumption.
  apply name_token_exact. now rewrite Key.
Qed.

Lemma delay_actor_keys_unchanged actors i u v : 0 <= i < Zlength actors ->
  map actor_key (delay_actors actors (Some (i, u, v))) = map actor_key actors.
Proof.
  intro Index. cbn [delay_actors]. rewrite <- upd_Znth_map. cbn [update_delay actor_key].
  rewrite <- Znth_map by lia. apply upd_Znth_triv; [now rewrite Zlength_map | reflexivity].
Qed.

Lemma configured_delay_update conf records actors i u v :
  listed_actors conf actors -> current_delays records actors -> 0 <= i < Zlength actors ->
  listed_actors conf (delay_actors actors (Some (i, u, v))) /\
  current_delays (records ++ [Input.DelayOf (actor_key (Znth i actors)) (Input.delay u v)])
    (delay_actors actors (Some (i, u, v))).
Proof.
  intros [Listed Unique] Previous Index. split.
  - unfold listed_actors. rewrite <- (map_map actor_key Input.actor_name (delay_actors actors (Some (i, u, v)))).
    rewrite delay_actor_keys_unchanged by exact Index. rewrite map_map. auto.
  - unfold current_delays. apply Forall_Znth. cbn [delay_actors].
    intros j Range. rewrite Zlength_upd_Znth in Range by lia.
    unfold Input.effective_delay. rewrite fold_left_app. cbn [fold_left].
    destruct (Z.eq_dec j i) as [-> | Different].
    + rewrite Znth_upd_Znth_same by lia. cbn [update_delay actor_delay actor_key].
      unfold Input.actor_key_eqb. now rewrite String.eqb_refl.
    + rewrite Znth_upd_Znth_diff by lia.
      assert (NamesDifferent : Input.actor_name (actor_key (Znth j actors)) <>
                 Input.actor_name (actor_key (Znth i actors))).
      { intro Eq. apply Different. eapply NoDup_Znth_inj with
          (l := map (fun a => Input.actor_name (actor_key a)) actors); try exact Unique;
          rewrite ?Zlength_map, ?Znth_map by lia; try lia; exact Eq. }
      unfold Input.actor_key_eqb. apply String.eqb_neq in NamesDifferent. rewrite NamesDifferent.
      now apply Forall_Znth.
Qed.

Theorem parse_delay_reply_refines conf records actors target start work reply :
  listed_actors conf actors -> current_delays records actors ->
  delay_ok actors target start work reply ->
  match reply with
  | None => forall k d, ~ legal_delay conf target start work k d
  | Some (i, u, v) =>
      let k := actor_key (Znth i actors) in
      let d := Input.delay u v in
      legal_delay conf target start work k d /\
      listed_actors conf (delay_actors actors reply) /\
      current_delays (records ++ [Input.DelayOf k d]) (delay_actors actors reply)
  end.
Proof.
  intros Listed Previous Reply. destruct reply as [[[i u] v] |]; cbn [delay_ok] in Reply.
  - cbn. split.
    + eapply delay_candidate_legal; [exact Listed | exact (proj1 Reply)].
    + apply configured_delay_update; [exact Listed | exact Previous | exact (proj1 (proj1 Reply))].
  - intros k d Valid. destruct (legal_delay_candidate _ _ _ _ _ _ _ Listed Valid) as (i & _ & Found).
    apply Reply. now exists i, (Input.startup_ms d), (Input.work_ms d).
Qed.

Definition record_parser_environment : funspecs :=
  ConfigTaskRefinement.task_parser_environment ++ [parse_delay_spec; ConfigWords.record_size_spec].

Lemma record_parser_names : list_norepet (map fst ConfigWords.Vprog ++ map fst record_parser_environment).
Proof.
  vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
  apply list_norepet_nil.
Qed.

Local Ltac extend_record_parser Body :=
  eapply ConfigTaskRefinement.config_body_extension; [exact Body | | |exact record_parser_names];
  [ intros i s Member; apply in_or_app;
    first [solve [left; exact Member] |
      cbn [ConfigDelay.Gprog ConfigWords.Gprog ConfigTaskRefinement.task_parser_environment
           ConfigTask.Gprog app In] in *; tauto]
  | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]);
    apply list_norepet_nil ].

Lemma number_in_record_parser :
  semax_body ConfigWords.Vprog record_parser_environment f_number ConfigNumber.number_spec.
Proof. extend_record_parser ConfigTaskRefinement.number_in_task_parser. Qed.
Lemma normalize_in_record_parser :
  semax_body ConfigWords.Vprog record_parser_environment f_normalize_task_id ConfigId.normalize_spec.
Proof. extend_record_parser ConfigTaskRefinement.normalize_in_task_parser. Qed.
Lemma task_in_record_parser :
  semax_body ConfigWords.Vprog record_parser_environment f_parse_task ConfigTask.parse_task_spec.
Proof. extend_record_parser ConfigTaskRefinement.parse_task_in_environment. Qed.
Lemma delay_in_record_parser :
  semax_body ConfigWords.Vprog record_parser_environment f_parse_delay parse_delay_spec.
Proof. extend_record_parser body_parse_delay. Qed.
Lemma size_in_record_parser :
  semax_body ConfigWords.Vprog record_parser_environment f_record_size ConfigWords.record_size_spec.
Proof. extend_record_parser ConfigWords.body_record_size. Qed.

Definition record_parser_functions :=
  filter (fun d => existsb (Pos.eqb (fst d)) [_number; _parse_delay; _normalize_task_id; _parse_task; _record_size])
    (prog_funct prog).

Theorem record_parser_composition : forall Espec : OracleKind,
  @semax_func Espec ConfigWords.Vprog record_parser_environment ConfigWords.CompSpecs
    (Genv.globalenv prog) record_parser_functions
    [ConfigNumber.number_spec; parse_delay_spec; ConfigId.normalize_spec;
     ConfigTask.parse_task_spec; ConfigWords.record_size_spec].
Proof.
  intros Espec.
  semax_func_cons number_in_record_parser.
  semax_func_cons delay_in_record_parser.
  semax_func_cons normalize_in_record_parser.
  semax_func_cons task_in_record_parser.
  semax_func_cons size_in_record_parser.
Qed.
