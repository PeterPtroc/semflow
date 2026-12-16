From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigDispatch ConfigTask ConfigActors ConfigDelay ConfigInit ConfigReadRecords ConfigReadStart ConfigOwned.
From SemFlow Require ConfigWords ConfigNumber ConfigInitRefinement ConfigDelayRefinement ConfigTaskRefinement Input InputPrefix Protocol.
Import ConfigInitRefinement (spelling).
Import ConfigDelayRefinement (listed_actors, current_delays, legal_delay).
Import ConfigTaskRefinement (entry_matches, legal_task).

#[local] Existing Instance ConfigWords.CompSpecs.
Local Close Scope string_scope.

Inductive ReaderPrefix := BeforeHeader | AfterHeader
  (conf : Input.Configuration) (history : list Input.InputRecord)
  (actors : list ActorCell) (entries : list TaskEntry).

Definition prefix_matches accepted prefix := match prefix with
  | BeforeHeader => accepted = []
  | AfterHeader conf history actors entries =>
      Input.input_tokens accepted conf history /\
      listed_actors conf actors /\ current_delays history actors /\
      map actor_key actors = map actor_key (init_actors 0 (configuration_counts conf)) /\
      Forall2 (entry_matches (Input.pa_count conf)) entries (Input.tasks history) /\
      Forall entry_extent entries
  end.

Definition configured prefix := match prefix with BeforeHeader => false | _ => true end.

(* Tie the request's configuration and table witnesses to the same prefix.
   The separate width theorem supplies the keyword equality at dispatch. *)
Inductive reader_request : ReaderPrefix -> RecordRequest -> Prop :=
| HeaderRequest kw cap pa pb ca cb : spelling kw = "CONFIG"%string ->
    reader_request BeforeHeader (Setup kw cap pa pb ca cb)
| DelayRequest conf history actors entries kw target u v : spelling kw = "DELAY"%string ->
    reader_request (AfterHeader conf history actors entries) (SetDelay actors kw target u v)
| TaskRequest conf history actors entries other kw id k p v : spelling kw = "TASK"%string ->
    reader_request (AfterHeader conf history actors entries) (AddTask conf entries other kw id k p v).

Definition record_words req := map spelling (words req).

Local Ltac compare_keyword kw tag :=
  let Same := fresh "Same" in
  let Different := fresh "Different" in
  let Eq := fresh "Eq" in
  destruct (ConfigWords.word_eq_dec (word_bytes kw) (ConfigWords.bytes tag)) as [Same | Different];
  [ apply (proj1 (word_bytes_exact kw tag)), String.eqb_eq in Same; rewrite Same
  | assert (String.eqb (spelling kw) tag = false) as Eq
      by (apply String.eqb_neq; intro Equal; apply Different; now apply word_bytes_exact);
    rewrite Eq ].

Theorem record_size_matches_grammar prefix kw :
  ConfigWords.arity (configured prefix) (word_bytes kw) =
  Z.of_nat (InputPrefix.keyword_width (configured prefix) (spelling kw)).
Proof.
  unfold ConfigWords.arity, InputPrefix.keyword_width, ConfigWords.config_word,
    ConfigWords.delay_word, ConfigWords.task_word.
  destruct (configured prefix).
  - compare_keyword kw "DELAY"%string; [reflexivity |].
    compare_keyword kw "TASK"%string; reflexivity.
  - compare_keyword kw "CONFIG"%string; reflexivity.
Qed.

Lemma configuration_bounds accepted conf rs : Input.input_tokens accepted conf rs ->
  InputPrefix.bounded_groups conf /\ (List.length (Input.tasks rs) <= 100)%nat.
Proof.
  destruct 1; split; [|assumption]. unfold InputPrefix.bounded_groups.
  intros [] []; cbn [Input.group_size Input.pa_count Input.pb_count Input.ca_count Input.cb_count];
    unfold Input.bounded in *; tauto.
Qed.

Lemma ordered_actors_fit conf actors : InputPrefix.bounded_groups conf ->
  listed_actors conf actors ->
  map actor_key actors = map actor_key (init_actors 0 (configuration_counts conf)) ->
  0 <= Zlength actors <= 32 /\ Forall valid_actor actors.
Proof.
  intros Bounds [Listed _] Order.
  apply (f_equal (@Zlength Input.ActorKey)) in Order. rewrite !Zlength_map in Order.
  split.
  - rewrite Order.
    pose proof (init_actors_bound 0 (configuration_counts conf)) as Size.
    change (Zlength (configuration_counts conf)) with 4 in Size. apply Size.
    unfold configuration_counts.
    repeat (apply Forall_cons; [first [exact (Bounds Input.Produces Protocol.A) |
      exact (Bounds Input.Produces Protocol.B) | exact (Bounds Input.Consumes Protocol.A) |
      exact (Bounds Input.Consumes Protocol.B)] |]). apply Forall_nil.
  - apply Forall_forall. intros a Present. unfold valid_actor.
    assert (Input.actor_exists conf (actor_key a)) as Exists by (apply Listed, in_map; assumption).
    specialize (Bounds (Input.role (actor_key a)) (Input.kind (actor_key a))). unfold Input.actor_exists in Exists. lia.
Qed.

Theorem prefix_supplies_record_preconditions accepted prefix req :
  prefix_matches accepted prefix -> reader_request prefix req -> Forall no_space (words req) -> ready req.
Proof.
  intros Prefix Req Clean. destruct Req; cbn [prefix_matches words ready] in *; [exact Clean | |].
  all: repeat match goal with H : Forall _ (_ :: _) |- _ => inversion H; clear H; subst end.
  all: destruct Prefix as (Tokens & Listed & Delays & Order & Entries & Extents).
  all: pose proof (configuration_bounds _ _ _ Tokens) as (Bounds & Count).
  - pose proof (ordered_actors_fit _ _ Bounds Listed Order) as [Range Valid]. tauto.
  - pose proof (Bounds Input.Produces Protocol.A); pose proof (Bounds Input.Produces Protocol.B).
    pose proof (Bounds Input.Consumes Protocol.A); pose proof (Bounds Input.Consumes Protocol.B).
    cbn [Input.group_size] in *. apply Forall2_length in Entries.
    pose proof (Zlength_nonneg entries). rewrite Zlength_correct in *. unfold pa, pb, ca, cb. intuition lia.
Qed.

Theorem accepted_header_starts_prefix kw cap pa pb ca cb conf k counts :
  spelling kw = "CONFIG"%string -> record_reply_ok (Setup kw cap pa pb ca cb) (SetupReply (Some conf) k counts) ->
  prefix_matches (record_words (Setup kw cap pa pb ca cb))
    (AfterHeader conf [] (init_actors 0 (configuration_counts conf)) []).
Proof.
  intros Keyword (Reply & -> & ->).
  pose proof (ConfigInitRefinement.parse_config_reply_refines _ _ _ _ _ _ _ Keyword Reply) as
    (Tokens & Listed & Delays & Valid).
  cbn [prefix_matches].
  refine (conj Tokens (conj Listed (conj Delays (conj eq_refl (conj _ _))))); constructor.
Qed.

Theorem accepted_delay_extends_prefix accepted conf history actors entries kw target u v i start work :
  prefix_matches accepted (AfterHeader conf history actors entries) -> spelling kw = "DELAY"%string ->
  record_reply_ok (SetDelay actors kw target u v) (DelayReply (Some (i, start, work))) ->
  prefix_matches (accepted ++ record_words (SetDelay actors kw target u v))
    (AfterHeader conf (history ++ [Input.DelayOf (actor_key (Znth i actors)) (Input.delay start work)])
      (delay_actors actors (Some (i, start, work))) entries).
Proof.
  intros (Tokens & Listed & Delays & Order & Entries & Extents) Keyword Reply.
  pose proof (ConfigDelayRefinement.parse_delay_reply_refines _ _ _ _ _ _ _ Listed Delays Reply) as
    (Legal & Listed' & Delays').
  cbn [prefix_matches].
  refine (conj _ (conj Listed' (conj Delays' (conj _ (conj _ Extents))))).
  - apply InputPrefix.prefix_accepts_delay; [exact Tokens |].
    unfold record_words. cbn [words map]. now rewrite Keyword.
  - rewrite ConfigDelayRefinement.delay_actor_keys_unchanged; [exact Order | exact (proj1 (proj1 Reply))].
  - now rewrite InputPrefix.tasks_append, app_nil_r.
Qed.

Theorem accepted_task_extends_prefix accepted conf history actors entries other kw id k p v entry :
  prefix_matches accepted (AfterHeader conf history actors entries) -> spelling kw = "TASK"%string ->
  record_reply_ok (AddTask conf entries other kw id k p v) (TaskReply (Added entry)) ->
  exists j, prefix_matches (accepted ++ record_words (AddTask conf entries other kw id k p v))
    (AfterHeader conf (history ++ [Input.Assigned j]) actors (entries ++ [entry])).
Proof.
  intros (Tokens & Listed & Delays & Order & Entries & Extents) Keyword Reply.
  pose proof (ConfigTaskRefinement.parse_task_reply_refines _ _ _ _ _ _ _ _ Entries Reply) as
    (j & (Legal & Room & Fresh) & Entries').
  exists j. cbn [prefix_matches].
  refine (conj _ (conj Listed (conj _ (conj Order (conj _ _))))).
  - apply InputPrefix.prefix_accepts_task; try assumption.
    + unfold record_words. cbn [words map]. now rewrite Keyword.
    + rewrite Zlength_correct in Room. lia.
  - unfold current_delays in *. eapply Forall_impl; [|exact Delays].
    intros a Current. unfold Input.effective_delay. rewrite fold_left_app. exact Current.
  - now rewrite InputPrefix.tasks_append.
  - apply Forall_app. split; [assumption |].
    destruct Reply as (lane & ord & value & Candidate & Extent & _). now constructor.
Qed.

Definition grammar_rejection reply := match reply with
  | SetupReply None _ _ | DelayReply None | TaskReply (Reject _) => True
  | _ => False
  end.

Theorem rejected_record_excludes_legal_extension accepted prefix req reply rest conf rs :
  prefix_matches accepted prefix -> reader_request prefix req -> record_reply_ok req reply ->
  grammar_rejection reply -> ~ Input.input_tokens (accepted ++ record_words req ++ rest) conf rs.
Proof.
  intros Prefix Req Reply Rejected Whole. destruct Req as
    [kw cap pa pb ca cb Keyword | cfg history actors entries kw target u v Keyword |
     cfg history actors entries other kw id k p v Keyword].
  all: unfold record_words in Whole; cbn [words map] in Whole; rewrite Keyword in Whole.
  - cbn [prefix_matches] in Prefix. subst accepted.
    destruct reply as [[cfg |] k counts | r | r]; cbn [grammar_rejection record_reply_ok] in *; try contradiction.
    destruct Reply as [Reply _].
    pose proof (ConfigInitRefinement.parse_config_reply_refines _ _ _ _ _ _ _ Keyword Reply) as Invalid.
    apply (Invalid conf). cbn [map]. rewrite Keyword.
    exact (proj1 (InputPrefix.legal_header_exact "CONFIG"%string (map spelling [cap; pa; pb; ca; cb])
      rest conf rs eq_refl Whole)).
  - destruct reply as [r capacity counts | [r |] | r]; cbn [grammar_rejection record_reply_ok] in *; try contradiction.
    destruct Prefix as (Tokens & Listed & Delays & _).
    destruct (InputPrefix.configured_prefix_split _ _ _ _ _ _ Tokens Whole) as (Equal & future & _ & Legal). subst conf.
    destruct (InputPrefix.legal_data_exact cfg "DELAY"%string (map spelling [target; u; v]) rest future eq_refl Legal)
      as ([a d | j] & later & _ & Next & _); [|inversion Next].
    pose proof (ConfigDelayRefinement.parse_delay_reply_refines _ _ _ _ _ _ _ Listed Delays Reply) as Invalid.
    exact (Invalid a d Next).
  - destruct reply as [r capacity counts | r | [why | | entry]]; cbn [grammar_rejection record_reply_ok] in *; try contradiction.
    destruct Prefix as (Tokens & _ & _ & _ & Entries & _).
    destruct (InputPrefix.configured_prefix_split _ _ _ _ _ _ Tokens Whole) as (Equal & future & -> & Legal). subst conf.
    destruct (InputPrefix.legal_data_exact cfg "TASK"%string (map spelling [id; k; p; v]) rest future eq_refl Legal)
      as ([a d | j] & later & -> & Next & _); [inversion Next |].
    pose proof (ConfigTaskRefinement.parse_task_reply_refines _ _ _ _ _ _ _ _ Entries Reply) as Invalid.
    apply (Invalid j). split; [exact Next |].
    destruct (InputPrefix.legal_task_extension_room _ _ _ _ _ _ Whole) as (Room & Fresh).
    split; [rewrite Zlength_correct; lia | exact Fresh].
Qed.

Theorem task_allocation_failure_has_legal_record accepted conf history actors entries other kw id k p v :
  prefix_matches accepted (AfterHeader conf history actors entries) -> spelling kw = "TASK"%string ->
  record_reply_ok (AddTask conf entries other kw id k p v) (TaskReply NoMemory) ->
  exists j, Input.input_tokens (accepted ++ record_words (AddTask conf entries other kw id k p v))
    conf (history ++ [Input.Assigned j]).
Proof.
  intros (Tokens & _ & _ & _ & Entries & _) Keyword Reply.
  pose proof (ConfigTaskRefinement.parse_task_reply_refines _ _ _ _ _ _ _ _ Entries Reply) as
    (j & Legal & Room & Fresh).
  exists j. apply InputPrefix.prefix_accepts_task; try assumption.
  - unfold record_words. cbn [words map]. now rewrite Keyword.
  - rewrite Zlength_correct in Room. lia.
Qed.

Definition success_extends_prefix accepted prefix req reply :=
  let extended := accepted ++ record_words req in
  match prefix, reply with
  | BeforeHeader, SetupReply (Some conf) _ _ =>
      prefix_matches extended (AfterHeader conf [] (init_actors 0 (configuration_counts conf)) [])
  | AfterHeader conf history actors entries, DelayReply (Some (i, start, work)) =>
      prefix_matches extended
        (AfterHeader conf (history ++ [Input.DelayOf (actor_key (Znth i actors)) (Input.delay start work)])
          (delay_actors actors (Some (i, start, work))) entries)
  | AfterHeader conf history actors entries, TaskReply (Added new_entry) =>
      exists j, prefix_matches extended (AfterHeader conf (history ++ [Input.Assigned j]) actors (entries ++ [new_entry]))
  | _, _ => True
  end.

Definition reply_refines_prefix accepted prefix req reply :=
  success_extends_prefix accepted prefix req reply /\
  (grammar_rejection reply -> forall rest conf rs,
    ~ Input.input_tokens (accepted ++ record_words req ++ rest) conf rs) /\
  match prefix, reply with
  | AfterHeader conf history _ _, TaskReply NoMemory =>
      exists j, Input.input_tokens (accepted ++ record_words req) conf (history ++ [Input.Assigned j])
  | _, _ => True
  end.

Lemma reply_refines_prefix_of_call accepted prefix req reply :
  prefix_matches accepted prefix -> reader_request prefix req -> record_reply_ok req reply ->
  reply_refines_prefix accepted prefix req reply.
Proof.
  intros Prefix Req Reply. unfold reply_refines_prefix.
  refine (conj _ (conj _ _)).
  - destruct Req as [kw cap pa pb ca cb Keyword | cfg history actors entries kw target u v Keyword |
      cfg history actors entries other kw id k p v Keyword].
    + destruct reply as [[cfg |] k counts | r | r]; cbn [success_extends_prefix record_reply_ok] in *;
        try exact I. cbn [prefix_matches] in Prefix. subst accepted.
      exact (accepted_header_starts_prefix kw cap pa pb ca cb cfg k counts Keyword Reply).
    + destruct reply as [r capacity counts | [[[i s] w] |] | r]; cbn [success_extends_prefix record_reply_ok] in *;
        try exact I; try contradiction. now apply accepted_delay_extends_prefix.
    + destruct reply as [r capacity counts | r | [why | | entry]]; cbn [success_extends_prefix record_reply_ok] in *;
        try exact I; try contradiction. now apply accepted_task_extends_prefix.
  - intros Rejected rest conf rs. eapply rejected_record_excludes_legal_extension; eassumption.
  - destruct Req; destruct reply as [r capacity counts | r | [why | | entry]];
      cbn [record_reply_ok] in *; try exact I; try contradiction. eapply task_allocation_failure_has_legal_record; eassumption.
Qed.

(* This is the actual call and return-value assignment from config_read.
   The libc and internal function contracts are supplied by records_context. *)
Theorem config_read_commit_refines {Espec : OracleKind} cfg p sh ep old gv accepted prefix req tail :
  Zlength tail = 6 - width req ->
  prefix_matches accepted prefix -> reader_request prefix req -> Forall no_space (words req) ->
  semax records_context
    (PROP (readable_share sh)
     LOCAL (lvar _fields field_array p; temp _config cfg; temp _count (size_word (width req)); gvars gv)
     (SEPx (full_fields sh p req tail :: record_state cfg gv req ++
            ConfigNumber.errno_at ep old :: map (word_at sh) (words req) ++ diagnostic gv req)))
    (nth 1 (find_record_calls (fn_body f_config_read)) Sskip)
    (normal_ret_assert
      (EX reply : RecordReply, EX e : int, PROP (record_reply_ok req reply; reply_refines_prefix accepted prefix req reply)
       LOCAL (temp _error (record_result gv reply); lvar _fields field_array p;
              temp _config cfg; temp _count (size_word (width req)); gvars gv)
       (SEPx (full_fields sh p req tail :: final_record_state cfg gv req reply ++
              ConfigNumber.errno_at ep e :: map (word_at sh) (words req) ++ diagnostic gv req)))).
Proof.
  intros Extent Prefix Req Clean.
  pose proof (prefix_supplies_record_preconditions _ _ _ Prefix Req Clean) as Ready.
  eapply semax_pre_post'; [ | |exact (@config_read_calls_record_parser Espec cfg p sh ep old gv req tail Extent)].
  - entailer!.
  - Intros reply e. Exists reply e. entailer!.
    eapply reply_refines_prefix_of_call; eassumption.
Qed.
