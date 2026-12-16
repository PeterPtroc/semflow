From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto Component.
From SemFlow Require Import ConfigClight ConfigOwned ConfigActors ConfigTask ConfigDelay ConfigInit.
From SemFlow Require ConfigDelayRefinement ConfigTaskRefinement ConfigInitRefinement ConfigWords ConfigNumber ConfigId DecimalPrefix Input.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

(* The caller selects an arm by the width returned by record_size. The three
   calls own only the used prefix of the caller's six-element fields array. *)
Inductive RecordRequest :=
| Setup (keyword capacity pa pb ca cb : Word)
| SetDelay (actors : list ActorCell) (keyword target start work : Word)
| AddTask (conf : Input.Configuration) (tasks : list TaskEntry) (other : list IdAllocation)
    (keyword id kind producer value : Word).

Definition width req : Z := match req with Setup _ _ _ _ _ _ => 6 | SetDelay _ _ _ _ _ => 4 | _ => 5 end.
Definition words req := match req with
  | Setup k c pa pb ca cb => [k; c; pa; pb; ca; cb]
  | SetDelay _ k a u v => [k; a; u; v]
  | AddTask _ _ _ k id t p v => [k; id; t; p; v]
  end.
Definition fields_at sh fields req :=
  data_at sh (tarray (tptr tuchar) (width req)) (map address (words req)) fields.
Definition no_space w := DecimalPrefix.token_has_no_space (chars w).
Definition pa := Input.pa_count.
Definition pb := Input.pb_count.
Definition ca := Input.ca_count.
Definition cb := Input.cb_count.

Definition ready req := match req with
  | Setup k c a b x y => Forall no_space [k; c; a; b; x; y]
  | SetDelay actors _ _ u v => 0 <= Zlength actors <= 32 /\ Forall valid_actor actors /\ no_space u /\ no_space v
  | AddTask conf tasks _ _ _ _ p v =>
      1 <= pa conf <= 8 /\ 1 <= pb conf <= 8 /\ 1 <= ca conf <= 8 /\ 1 <= cb conf <= 8 /\
      0 <= Zlength tasks <= 100 /\ Forall entry_extent tasks /\ no_space p /\ no_space v
  end.
Definition task_state cfg conf tasks other gv :=
  [task_table tasks cfg; task_texts tasks; heap_ids (other ++ known_allocations tasks);
   group_counts (pa conf) (pb conf) (ca conf) (cb conf) cfg;
   type_literals gv; ConfigId.id_literals gv; task_diagnostics gv].
Definition record_state cfg gv req := match req with
  | Setup _ _ _ _ _ _ => [building cfg (vord 0) [] []; setup_literals gv]
  | SetDelay actors _ _ _ _ => [actor_table actors cfg]
  | AddTask conf tasks other _ _ _ _ _ => task_state cfg conf tasks other gv
  end.

Definition diagnostic gv req := match req with
  | Setup _ _ _ _ _ _ => [literal_text gv ___stringlit_14 "invalid CONFIG"%string]
  | SetDelay _ _ _ _ _ => [literal_text gv ___stringlit_15 "invalid DELAY"%string]
  | AddTask _ _ _ _ _ _ _ _ => []
  end.

Inductive RecordReply :=
| SetupReply (r : option Input.Configuration) (capacity : val) (counts : list Z)
| DelayReply (r : option (Z * Z * Z))
| TaskReply (r : Reply).
Definition record_reply_ok req reply := match req, reply with
  | Setup k c p q s t, SetupReply r capacity counts =>
      init_reply_ok [k; c; p; q; s; t] r /\
      match r with Some conf => capacity = vord (Input.capacity conf) /\ counts = configuration_counts conf | None => True end
  | SetDelay actors _ a u v, DelayReply r => delay_ok actors a u v r
  | AddTask conf tasks _ _ id t p v, TaskReply r => reply_ok (pa conf) (pb conf) tasks id t p v r
  | _, _ => False
  end.
Definition final_record_state cfg gv req reply := match req, reply with
  | Setup _ _ _ _ _ _, SetupReply _ capacity counts => [building cfg capacity counts (init_actors 0 counts); setup_literals gv]
  | SetDelay actors _ _ _ _, DelayReply r => [actor_table (delay_actors actors r) cfg]
  | AddTask conf tasks other _ _ _ _ _, TaskReply r => task_state cfg conf (reply_tasks tasks r) other gv
  | _, _ => []
  end.
Definition record_result gv reply := match reply with
  | SetupReply r _ _ => if r then nullval else gv ___stringlit_14
  | DelayReply r => if r then nullval else gv ___stringlit_15
  | TaskReply r => reply_pointer gv r
  end.
Definition record_resources sh fields ep er gv req :=
  [fields_at sh fields req; ConfigNumber.errno_at ep er] ++
  map (word_at sh) (words req) ++ diagnostic gv req.

Definition parse_record_spec := DECLARE _parse_record
  WITH cfg : val, fields : val, sh : share, ep : val, old : int, gv : globals, req : RecordRequest
  PRE [ tptr t_config, tulong, tptr (tptr tuchar) ]
    PROP (readable_share sh; ready req) PARAMS (cfg; size_word (width req); fields) GLOBALS (gv)
    (SEPx (record_state cfg gv req ++ record_resources sh fields ep old gv req))
  POST [ tptr tuchar ] EX reply : RecordReply, EX e : int,
    PROP (record_reply_ok req reply) RETURN (record_result gv reply)
    (SEPx (final_record_state cfg gv req reply ++ record_resources sh fields ep e gv req)).

Definition parser_environment : funspecs :=
  ConfigDelayRefinement.record_parser_environment ++ [parse_config_spec; parse_record_spec].

Lemma parser_environment_names : list_norepet (map fst ConfigWords.Vprog ++ map fst parser_environment).
Proof.
  vm_compute. repeat (apply list_norepet_cons; [simpl; intuition discriminate |]).
  apply list_norepet_nil.
Qed.

Local Ltac unfold_record :=
  cbn [width ready record_state task_state record_resources words diagnostic app map
    final_record_state record_reply_ok record_result];
  unfold fields_at; cbn [width words map]; normalize.

Local Ltac impossible_width :=
  first [ discriminate | congruence | exfalso; first [eassumption | congruence] ].

Theorem body_parse_record : semax_body ConfigWords.Vprog parser_environment f_parse_record parse_record_spec.
Proof.
  start_function.
  destruct req as [kw cap p q s t | actors kw actor u v | conf tasks other kw id k p v].
  - unfold_record. forward_if; [|solve [impossible_width]].
    unfold field_texts. cbn [map fold_right_sepcon].
    repeat progress flatten_sepcon_in_SEP.
    forward_call (cfg, fields, sh, [kw; cap; p; q; s; t], ep, old, gv).
    { unfold field_texts. cbn [map fold_right_sepcon]. instantiate (Frame := [literal_text gv ___stringlit_14 "invalid CONFIG"%string]). cancel. }
    Intros result. destruct result as [[[reply k] counts] er]. Intros. cbn [fst snd] in *.
    set (reply' := SetupReply reply k counts).
    set (views := final_record_state cfg gv (Setup kw cap p q s t) reply' ++
         record_resources sh fields ep er gv (Setup kw cap p q s t)).
    destruct reply as [conf |]; forward_if (PROP () LOCAL (temp _t'2 (record_result gv reply')) (SEPx views));
      try solve [impossible_width].
    + forward. unfold views, reply'. unfold_record. unfold setup_fields_at, field_texts.
      cbn [map fold_right_sepcon]. repeat progress flatten_sepcon_in_SEP. entailer!.
    + forward. Exists reply' er. unfold views, reply'. unfold_record; try entailer!.
    + unfold literal_text. forward. unfold views, reply'. unfold_record. unfold setup_fields_at, field_texts, literal_text.
      cbn [map fold_right_sepcon]. repeat progress flatten_sepcon_in_SEP. entailer!.
    + forward. Exists reply' er. unfold views, reply'. unfold_record; try entailer!.
  - unfold_record. forward_if; [solve [impossible_width]|].
    forward_if; [|solve [impossible_width]].
    unfold delay_fields_at.
    forward_call (cfg, fields, sh, actors, kw, actor, u, v, ep, old).
    Intros result. destruct result as [reply er]. Intros. cbn [fst snd] in *.
    set (reply' := DelayReply reply).
    set (views := final_record_state cfg gv (SetDelay actors kw actor u v) reply' ++
         record_resources sh fields ep er gv (SetDelay actors kw actor u v)).
    destruct reply as [update |]; forward_if (PROP () LOCAL (temp _t'4 (record_result gv reply')) (SEPx views));
      try solve [impossible_width].
    + forward. unfold views, reply'. unfold_record. unfold delay_fields_at. entailer!.
    + forward. Exists reply' er. unfold views, reply'. unfold_record; try entailer!.
    + unfold literal_text. forward. unfold views, reply'. unfold_record. unfold delay_fields_at, literal_text. entailer!.
    + forward. Exists reply' er. unfold views, reply'. unfold_record; try entailer!.
  - unfold_record. forward_if; [solve [impossible_width]|].
    forward_if; [solve [impossible_width]|].
    unfold task_fields_at.
    forward_call (cfg, fields, sh, gv, pa conf, pb conf, ca conf, cb conf, tasks, other, kw, id, k, p, v, ep, old).
    Intros result. destruct result as [reply er]. Intros. cbn [fst snd] in *.
    forward. Exists (TaskReply reply) er. unfold_record. unfold task_fields_at. entailer!.
    cbn [fold_right_sepcon]. cancel.
Qed.

Local Ltac extend_parser Body :=
  eapply ConfigTaskRefinement.config_body_extension; [exact Body | | |exact parser_environment_names];
  [ intros i s Member; apply in_or_app;
    first [solve [left; exact Member] |
      cbn [ConfigInit.Gprog ConfigDelayRefinement.record_parser_environment
           ConfigTaskRefinement.task_parser_environment ConfigTask.Gprog app In] in *; tauto]
  | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]);
    apply list_norepet_nil ].

Lemma number_in_parser : semax_body ConfigWords.Vprog parser_environment f_number ConfigNumber.number_spec.
Proof. extend_parser ConfigDelayRefinement.number_in_record_parser. Qed.
Lemma config_in_parser : semax_body ConfigWords.Vprog parser_environment f_parse_config parse_config_spec.
Proof. extend_parser body_parse_config. Qed.
Lemma delay_in_parser : semax_body ConfigWords.Vprog parser_environment f_parse_delay parse_delay_spec.
Proof. extend_parser ConfigDelayRefinement.delay_in_record_parser. Qed.
Lemma normalize_in_parser : semax_body ConfigWords.Vprog parser_environment f_normalize_task_id ConfigId.normalize_spec.
Proof. extend_parser ConfigDelayRefinement.normalize_in_record_parser. Qed.
Lemma task_in_parser : semax_body ConfigWords.Vprog parser_environment f_parse_task parse_task_spec.
Proof. extend_parser ConfigDelayRefinement.task_in_record_parser. Qed.
Lemma size_in_parser : semax_body ConfigWords.Vprog parser_environment f_record_size ConfigWords.record_size_spec.
Proof. extend_parser ConfigDelayRefinement.size_in_record_parser. Qed.

Definition parser_functions :=
  filter (fun d => existsb (Pos.eqb (fst d))
    [_number; _parse_config; _parse_delay; _normalize_task_id; _parse_task; _record_size; _parse_record]) (prog_funct prog).

Theorem complete_record_parser_composition : forall Espec : OracleKind,
  @semax_func Espec ConfigWords.Vprog parser_environment ConfigWords.CompSpecs
    (Genv.globalenv prog) parser_functions
    [ConfigNumber.number_spec; parse_config_spec; parse_delay_spec; ConfigId.normalize_spec;
     parse_task_spec; ConfigWords.record_size_spec; parse_record_spec].
Proof.
  intros Espec.
  semax_func_cons number_in_parser.
  semax_func_cons config_in_parser.
  semax_func_cons delay_in_parser.
  semax_func_cons normalize_in_parser.
  semax_func_cons task_in_parser.
  semax_func_cons size_in_parser.
  semax_func_cons body_parse_record.
Qed.

Theorem dispatch_diagnostics_match_clight :
  map (@gvar_init type) [v___stringlit_14; v___stringlit_15] =
  map (fun s => map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) (ConfigWords.bytes s ++ [Byte.zero]))
    ["invalid CONFIG"%string; "invalid DELAY"%string].
Proof. reflexivity. Qed.

Definition leading_word req := match req with
  | Setup k _ _ _ _ _ | SetDelay _ k _ _ _ | AddTask _ _ _ k _ _ _ _ => k
  end.
Definition expected_keyword req := match req with
  | Setup _ _ _ _ _ _ => "CONFIG"%string
  | SetDelay _ _ _ _ _ => "DELAY"%string
  | AddTask _ _ _ _ _ _ _ _ => "TASK"%string
  end.
Definition requires_config req := match req with Setup _ _ _ _ _ _ => false | _ => true end.

Lemma word_bytes_exact w s : word_bytes w = ConfigWords.bytes s <-> ConfigInitRefinement.spelling w = s.
Proof.
  change (ConfigNumber.token_bytes (chars w) = ConfigNumber.token_bytes (list_ascii_of_string s) <->
    string_of_list_ascii (chars w) = s).
  split.
  - intro Equal. apply ConfigTaskRefinement.token_bytes_injective in Equal.
    now rewrite Equal, string_of_list_ascii_of_string.
  - intro Equal. rewrite <- Equal. now rewrite list_ascii_of_string_of_list_ascii.
Qed.

Theorem record_size_selects_dispatch req configured :
  ConfigWords.arity configured (word_bytes (leading_word req)) = width req <->
  configured = requires_config req /\ ConfigInitRefinement.spelling (leading_word req) = expected_keyword req.
Proof.
  assert (Distinct : ConfigWords.delay_word <> ConfigWords.task_word) by (vm_compute; discriminate).
  destruct req, configured; cbn [leading_word width requires_config expected_keyword];
    rewrite <- word_bytes_exact; unfold ConfigWords.arity;
    fold ConfigWords.config_word ConfigWords.delay_word ConfigWords.task_word;
    repeat match goal with
    | |- context [ConfigWords.word_eq_dec ?w ?k] => destruct (ConfigWords.word_eq_dec w k)
    end; intuition congruence.
Qed.

Lemma record_width_matches_words req : Zlength (words req) = width req.
Proof. destruct req; reflexivity. Qed.

Theorem fields_prefix_and_tail sh fields req tail : Zlength tail = 6 - width req ->
  data_at sh (tarray (tptr tuchar) 6) (map address (words req) ++ tail) fields =
  (fields_at sh fields req *
   data_at sh (tarray (tptr tuchar) (6 - width req)) tail
     (field_address0 (tarray (tptr tuchar) 6) [ArraySubsc (width req)] fields))%logic.
Proof.
  intros Extent. unfold fields_at. apply split2_data_at_Tarray_app; [|exact Extent].
  now rewrite Zlength_map, record_width_matches_words.
Qed.
