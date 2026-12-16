From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto Component.
From SemFlow Require Import ConfigClight ConfigTask ConfigOwned.
From SemFlow Require Import Input IdNormalization.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Lemma token_bytes_injective xs ys :
  ConfigNumber.token_bytes xs = ConfigNumber.token_bytes ys -> xs = ys.
Proof.
  intro Equal.
  set (decode := map (fun b => ascii_of_nat (Z.to_nat (Byte.unsigned b)))).
  assert (Roundtrip : forall t, decode (ConfigNumber.token_bytes t) = t).
  { intro t. unfold decode, ConfigNumber.token_bytes. rewrite map_map.
    induction t as [|c t IH]; [reflexivity |]. cbn [map].
    rewrite Byte.unsigned_repr by (pose proof (nat_ascii_bounded c); change Byte.max_unsigned with 255; lia).
    now rewrite Nat2Z.id, ascii_nat_embedding, IH. }
  rewrite <- (Roundtrip xs), <- (Roundtrip ys), Equal. reflexivity.
Qed.

Theorem canonical_bytes_detects_duplicate x y n m :
  Input.integer (string_of_list_ascii (chars x)) n -> 0 < n ->
  Input.integer (string_of_list_ascii (chars y)) m -> 0 < m ->
  (canonical_bytes x = canonical_bytes y <-> n = m).
Proof.
  intros X PosX Y PosY.
  unfold canonical_bytes, ConfigId.canonical.
  rewrite <- (IdNormalization.canonical_id_detects_duplicate _ _ _ _ X PosX Y PosY).
  split; [apply token_bytes_injective | congruence].
Qed.

Lemma type_word_exact raw lane :
  word_bytes raw = lane_token lane <-> string_of_list_ascii (chars raw) = type_name lane.
Proof.
  change (ConfigNumber.token_bytes (chars raw) = ConfigNumber.token_bytes (list_ascii_of_string (type_name lane)) <->
    string_of_list_ascii (chars raw) = type_name lane).
  split.
  - intro Equal. apply token_bytes_injective in Equal. now rewrite Equal, string_of_list_ascii_of_string.
  - intro Equal. rewrite <- Equal. now rewrite list_ascii_of_string_of_list_ascii.
Qed.

Definition entry_has_id e n := exists source,
  Input.integer (string_of_list_ascii (chars source)) n /\ 0 < n /\ key e = canonical_bytes source.

Definition entry_matches pa e j :=
  entry_extent e /\ entry_has_id e (Input.task_id j) /\
  task_type (slot e) = vord (lane_index (Input.task_kind j)) /\
  ConfigOwned.task_value (slot e) = vord (Input.task_value j) /\
  task_producer (slot e) = size_word (producer_base pa (Input.task_kind j) + Input.producer j - 1).

Lemma table_id_membership pa entries jobs id n :
  Forall2 (entry_matches pa) entries jobs ->
  Input.integer (string_of_list_ascii (chars id)) n -> 0 < n ->
  (In (canonical_bytes id) (map key entries) <-> In n (map Input.task_id jobs)).
Proof.
  intros Match Value Positive. induction Match as [|entry job entries jobs Match Rest IH]; simpl; [tauto |].
  destruct Match as [_ [(source & V & P & Key) _]].
  rewrite Key, (canonical_bytes_detects_duplicate _ _ _ _ V P Value Positive), IH. reflexivity.
Qed.

(* A TASK record in the input grammar, with the file-level bounds and ID
   uniqueness specialized to adding one record after an accepted prefix. *)
Definition legal_task conf jobs id typ p v j :=
  Input.data_records conf
    ["TASK"%string; string_of_list_ascii (chars id); string_of_list_ascii (chars typ);
     string_of_list_ascii (chars p); string_of_list_ascii (chars v)]
    [Input.Assigned j] /\
  Zlength jobs < 100 /\ ~ In (Input.task_id j) (map Input.task_id jobs).

Lemma candidate_is_legal conf entries jobs id typ p v lane ordinal value n :
  Forall2 (entry_matches (pa_count conf)) entries jobs ->
  candidate (pa_count conf) (pb_count conf) entries id typ p v lane ordinal value ->
  Input.integer (string_of_list_ascii (chars id)) n -> 0 < n ->
  legal_task conf jobs id typ p v (Input.task n lane ordinal value).
Proof.
  intros Match (Room & TypeToken & Ordinal & Value & _ & Fresh) Number Positive.
  unfold legal_task. cbn [Input.task_id]. split.
  - apply Input.TaskRecord; try assumption.
    + now apply type_word_exact.
    + constructor.
  - split.
    + rewrite !Zlength_correct in *. apply Forall2_length in Match. lia.
    + now rewrite <- (table_id_membership _ _ _ _ _ Match Number Positive).
Qed.

Lemma legal_is_candidate conf entries jobs id typ p v j :
  Forall2 (entry_matches (pa_count conf)) entries jobs ->
  legal_task conf jobs id typ p v j ->
  candidate (pa_count conf) (pb_count conf) entries id typ p v (Input.task_kind j) (Input.producer j) (Input.task_value j).
Proof.
  intros Match (Parsed & Room & Fresh).
  inversion Parsed as [| | wi wt wp wv n lane ordinal value rest rs Number Pos TypeToken Ordinal Value Tail]; subst.
  unfold candidate. cbn [Input.task_kind Input.producer Input.task_value Input.task_id] in *.
  refine (conj _ (conj _ (conj _ (conj Value (conj _ _))))).
  - rewrite !Zlength_correct in *. apply Forall2_length in Match. lia.
  - now apply type_word_exact.
  - destruct lane; exact Ordinal.
  - now exists n.
  - now rewrite (table_id_membership _ _ _ _ _ Match Number Pos).
Qed.

Theorem parse_task_reply_refines conf entries jobs id typ p v reply :
  Forall2 (entry_matches (pa_count conf)) entries jobs ->
  reply_ok (pa_count conf) (pb_count conf) entries id typ p v reply ->
  match reply with
  | Reject _ => forall j, ~ legal_task conf jobs id typ p v j
  | NoMemory => exists j, legal_task conf jobs id typ p v j
  | Added e => exists j, legal_task conf jobs id typ p v j /\
      Forall2 (entry_matches (pa_count conf)) (entries ++ [e]) (jobs ++ [j])
  end.
Proof.
  intros Match Reply. destruct reply as [why | |e]; cbn [reply_ok] in Reply.
  - intros j Legal. apply Reply. apply legal_is_candidate with (entries := entries) in Legal; [|exact Match].
    eauto.
  - destruct Reply as (lane & ord & value & Valid).
    assert (positive id) as (n & Number & Pos) by (unfold candidate in Valid; tauto).
    exists (Input.task n lane ord value). eapply candidate_is_legal; eassumption.
  - destruct Reply as (lane & ord & value & Valid & Extent & Key & TypeToken & Value & Prod).
    assert (positive id) as (n & Number & Pos) by (unfold candidate in Valid; tauto).
    exists (Input.task n lane ord value). split; [eapply candidate_is_legal; eassumption |].
    apply Forall2_app; [exact Match |]. constructor; [|constructor].
    unfold entry_matches. cbn [Input.task_id Input.task_kind Input.task_value Input.producer].
    repeat split; try assumption. now exists id.
Qed.

Theorem task_diagnostics_match_clight :
  map (@gvar_init type) [v___stringlit_3; v___stringlit_4; v___stringlit_5; v___stringlit_6;
                 v___stringlit_7; v___stringlit_8; v___stringlit_9; v___stringlit_10] =
  map (fun text => map (fun b => Init_int8 (Int.repr (Byte.unsigned b)))
                       (ConfigWords.bytes text ++ [Byte.zero]))
    ["too many tasks"%string; type_name Protocol.A; type_name Protocol.B; "invalid task type"%string;
     "invalid producer or value"%string; "task ID must be a positive decimal integer"%string;
     "duplicate task ID"%string; "cannot allocate task ID"%string].
Proof. reflexivity. Qed.

Definition task_parser_environment : funspecs :=
  ConfigTask.Gprog ++ [ConfigNumber.errno_location_spec; ConfigNumber.strtol_spec; ConfigId.strspn_spec].

(* Lift the independent body proofs to one environment with the exact
   internal contracts used at the call sites. *)
Lemma config_body_extension {cs G Full f spec} :
  @semax_body ConfigWords.Vprog G cs f spec ->
  (forall i s, In (i, s) G -> In (i, s) Full) ->
  list_norepet (map fst G) ->
  list_norepet (map fst ConfigWords.Vprog ++ map fst Full) ->
  @semax_body ConfigWords.Vprog Full cs f spec.
Proof.
  intros Body Included Unique Names.
  assert (Lookup : forall i fs, initial_world.find_id i G = Some fs ->
                   initial_world.find_id i Full = Some fs).
  { intros i fs From. apply initial_world.find_id_i.
    - apply initial_world.find_id_e in From. now apply Included.
    - now apply list_norepet_append_inv in Names as [_ [UniqueBig _]]. }
  eapply semax_body_subsumespec; [exact Body | |].
  - apply semax_prog.suboption_make_tycontext_s_g; [|exact Names|exact Unique].
    intros i. rewrite !initial_world.make_tycontext_s_find_id.
    destruct (initial_world.find_id i G) as [fs |] eqn:At; [rewrite (Lookup i fs At); apply sub_option_refl | exact I].
  - intro i. destruct (initial_world.find_id i G) as [fs |] eqn:At;
      [rewrite (Lookup i fs At); apply expr.subsumespec_refl | exact I].
Qed.

Lemma task_parser_environment_names :
  list_norepet (map fst ConfigWords.Vprog ++ map fst task_parser_environment).
Proof.
  vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
  apply list_norepet_nil.
Qed.

Lemma number_in_task_parser :
  semax_body ConfigWords.Vprog task_parser_environment f_number ConfigNumber.number_spec.
Proof.
  eapply config_body_extension; [exact ConfigNumber.body_number | | |exact task_parser_environment_names].
  - intros i fs Member. cbn [ConfigNumber.Gprog task_parser_environment ConfigTask.Gprog app In] in *. tauto.
  - vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
    apply list_norepet_nil.
Qed.

Lemma normalize_in_task_parser :
  semax_body ConfigWords.Vprog task_parser_environment f_normalize_task_id ConfigId.normalize_spec.
Proof.
  eapply config_body_extension; [exact ConfigId.body_normalize_task_id | | |exact task_parser_environment_names].
  - intros i fs Member. cbn [ConfigId.Gprog task_parser_environment ConfigTask.Gprog app In] in *. tauto.
  - vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
    apply list_norepet_nil.
Qed.

Lemma parse_task_in_environment :
  semax_body ConfigWords.Vprog task_parser_environment f_parse_task parse_task_spec.
Proof.
  eapply config_body_extension; [exact body_parse_task | | |exact task_parser_environment_names].
  - intros i s Member. apply in_or_app. now left.
  - vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
    apply list_norepet_nil.
Qed.

Definition task_parser_functions :=
  filter (fun d => existsb (Pos.eqb (fst d)) [_number; _normalize_task_id; _parse_task]) (prog_funct prog).

Theorem task_parser_composition : forall Espec : OracleKind,
  @semax_func Espec ConfigWords.Vprog task_parser_environment ConfigWords.CompSpecs
    (Genv.globalenv prog) task_parser_functions
    [ConfigNumber.number_spec; ConfigId.normalize_spec; parse_task_spec].
Proof.
  intros Espec.
  semax_func_cons number_in_task_parser.
  semax_func_cons normalize_in_task_parser.
  semax_func_cons parse_task_in_environment.
Qed.
