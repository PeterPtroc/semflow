From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigReadPrefix ConfigReadAssembly ConfigReadOpen ConfigDispatch.
From SemFlow Require Input InputPrefix ConfigTask ConfigInitRefinement ConfigWords ConfigNumber DecimalPrefix.
Import ConfigTask (Word, chars, word_bytes).
Import ConfigInitRefinement (spelling).
Local Close Scope string_scope.

Definition grammar_width prefix w :=
  Z.of_nat (InputPrefix.keyword_width (configured prefix) (spelling w)).

Definition pending_fields prefix saved expected :=
  match saved with
  | [] => True
  | x :: _ => expected = grammar_width prefix (saved_word x) /\ Zlength saved < expected
  end.

Definition pending_words saved := map (fun x => spelling (saved_word x)) saved.

Lemma word_spacing_saved xs : Forall (fun x => DecimalPrefix.token_has_no_space (text x)) xs ->
  Forall no_space (map saved_word xs).
Proof. induction 1; cbn [map]; constructor; auto. Qed.

Lemma grammar_width_fits prefix w : 0 <= grammar_width prefix w <= 6.
Proof. unfold grammar_width. rewrite <- record_size_matches_grammar. apply arity_bounded. Qed.

Lemma pending_fields_fit prefix saved expected : pending_fields prefix saved expected -> 0 <= Zlength saved < 6.
Proof.
  intro Pending. pose proof (Zlength_nonneg saved). destruct saved as [|x xs].
  - rewrite Zlength_nil in *; lia.
  - cbn [pending_fields] in Pending. pose proof (grammar_width_fits prefix (saved_word x)). lia.
Qed.

Lemma first_field_opened prefix saved fresh expected :
  pending_fields prefix saved expected ->
  let width := choose_new (Zlength saved) expected (grammar_width prefix (saved_word fresh)) in
  width = grammar_width prefix (saved_word (hd fresh saved)) /\
  0 <= Zlength saved /\ (saved <> [] -> Zlength saved < width) /\ width <= 6.
Proof.
  intro Pending. cbn zeta. pose proof (Zlength_nonneg saved) as Nonneg.
  assert (Pick : choose_new (Zlength saved) expected (grammar_width prefix (saved_word fresh)) =
                 grammar_width prefix (saved_word (hd fresh saved))).
  { unfold choose_new. destruct saved as [|x xs]; cbn [hd pending_fields] in *.
    - rewrite Zlength_nil. destruct (Z.eq_dec 0 0); congruence.
    - rewrite Zlength_cons. pose proof (Zlength_nonneg xs).
      destruct (Z.eq_dec (Z.succ (Zlength xs)) 0); [lia | tauto]. }
  rewrite Pick. refine (conj eq_refl (conj Nonneg (conj _ _))).
  - destruct saved; cbn [hd pending_fields] in *; [contradiction | intuition lia].
  - apply grammar_width_fits.
Qed.

Local Ltac take_arg args arg Size :=
  destruct args as [|arg args]; [rewrite Zlength_nil in Size; lia | rewrite Zlength_cons in Size].
Local Ltac end_args args Size :=
  destruct args as [|extra args];
  [|rewrite Zlength_cons in Size; pose proof (Zlength_nonneg args); lia].

Lemma grammar_dispatch prefix kw args other :
  Zlength (kw :: args) = grammar_width prefix kw ->
  exists req, reader_request prefix req /\ words req = kw :: args /\
    match req with AddTask _ _ allocs _ _ _ _ _ => allocs = other | _ => True end.
Proof.
  unfold grammar_width, InputPrefix.keyword_width. destruct prefix as [|conf history actors entries];
    cbn [configured]; intro Size; rewrite Zlength_cons in Size.
  - destruct (String.eqb (spelling kw) "CONFIG"%string) eqn:Tag;
      [apply String.eqb_eq in Tag | pose proof (Zlength_nonneg args); lia].
    take_arg args cap Size. take_arg args arg_pa Size. take_arg args arg_pb Size.
    take_arg args arg_ca Size. take_arg args arg_cb Size. end_args args Size.
    exists (Setup kw cap arg_pa arg_pb arg_ca arg_cb). split; [now constructor | auto].
  - destruct (String.eqb (spelling kw) "DELAY"%string) eqn:Delay.
    + apply String.eqb_eq in Delay.
      take_arg args target Size. take_arg args start Size. take_arg args work Size. end_args args Size.
      exists (SetDelay actors kw target start work). split; [now constructor | auto].
    + destruct (String.eqb (spelling kw) "TASK"%string) eqn:Tag;
        [apply String.eqb_eq in Tag | pose proof (Zlength_nonneg args); lia].
      take_arg args id_word Size. take_arg args kind Size. take_arg args p Size. take_arg args value_word Size. end_args args Size.
      exists (AddTask conf entries other kw id_word kind p value_word). split; [now constructor | auto].
Qed.

(* The updated count either identifies a complete dispatch request or is
   the size of the strict prefix to carry to the next word or line. *)
Theorem pending_field_push prefix saved fresh expected others :
  let width := choose_new (Zlength saved) expected (grammar_width prefix (saved_word fresh)) in
  let filled := saved ++ [fresh] in
  pending_fields prefix saved expected -> 0 < width ->
  Zlength filled <= width <= 6 /\
  (Zlength filled < width -> pending_fields prefix filled width) /\
  (Zlength filled = width -> exists req, reader_request prefix req /\
     words req = map saved_word filled /\ width = ConfigDispatch.width req /\
     match req with AddTask _ _ allocs _ _ _ _ _ => allocs = others | _ => True end).
Proof.
  cbn zeta. intros Pending Positive.
  pose proof (first_field_opened prefix saved fresh expected Pending) as Open. cbn zeta in Open.
  set (width := choose_new _ _ _) in *. destruct Open as (Key & Nonnegative & Within & Bound).
  assert (NewSize : Zlength (saved ++ [fresh]) = Zlength saved + 1)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  assert (Room : Zlength (saved ++ [fresh]) <= width).
  { rewrite NewSize. destruct saved as [|x xs].
    - rewrite Zlength_nil. lia.
    - assert (Zlength (x :: xs) < width) by (apply Within; discriminate). lia. }
  refine (conj (conj Room Bound) (conj _ _)).
  - intro Short. destruct saved; cbn [app pending_fields hd] in *; tauto.
  - intro Full.
    assert (Select : exists rest, map saved_word (saved ++ [fresh]) = saved_word (hd fresh saved) :: rest).
    { destruct saved; cbn [map app hd]; eauto. }
    destruct Select as (rest & Words).
    assert (Arity : Zlength (saved_word (hd fresh saved) :: rest) = grammar_width prefix (saved_word (hd fresh saved))).
    { rewrite <- Words, Zlength_map, Full. exact Key. }
    destruct (grammar_dispatch prefix _ rest others Arity) as (req & Request & Eq & Ledger).
    exists req. split; [exact Request |]. rewrite Words. split; [exact Eq |].
    split; [|exact Ledger]. rewrite <- record_width_matches_words, Eq, <- Words, Zlength_map. symmetry; exact Full.
Qed.

(* Keyword rejection is local to the current record boundary. A legal
   continuation cannot supply a different first token at that boundary. *)
Theorem impossible_keyword accepted prefix w rest conf rs :
  prefix_matches accepted prefix -> grammar_width prefix w = 0 ->
  ~ Input.input_tokens (accepted ++ spelling w :: rest) conf rs.
Proof.
  intros Prefix Zero Whole. unfold grammar_width in Zero.
  destruct prefix as [|cfg past actors entries]; cbn [configured prefix_matches] in *.
  - subst accepted. destruct (InputPrefix.legal_header_width _ _ _ Whole) as (tag & payload & tail & Words & Width).
    injection Words as Tag _. rewrite Tag, Width in Zero. lia.
  - destruct Prefix as (Prior & _).
    destruct (InputPrefix.configured_prefix_split _ _ _ _ _ _ Prior Whole) as (_ & future & _ & Legal).
    destruct (InputPrefix.legal_data_width _ _ _ Legal ltac:(discriminate)) as (tag & payload & tail & Words & Width).
    injection Words as Tag _. rewrite Tag, Width in Zero. lia.
Qed.

Theorem no_header_at_eof conf rs : ~ Input.input_tokens [] conf rs.
Proof. inversion 1. Qed.

Lemma partial_record_short prefix w args expected :
  expected = grammar_width prefix w -> Zlength (w :: args) < expected ->
  forall tag payload rest, (spelling w :: map spelling args = tag :: payload ++ rest)%list ->
    InputPrefix.keyword_width (configured prefix) tag = S (List.length payload) -> False.
Proof.
  intros -> Short tag payload rest Eq Width.
  injection Eq as <- Tail. unfold grammar_width in Short. rewrite Width, Zlength_correct in Short.
  apply (f_equal (@List.length string)) in Tail. rewrite map_length, app_length in Tail. cbn [List.length] in Short. lia.
Qed.

Theorem pending_fields_at_eof_invalid accepted prefix saved expected conf rs :
  prefix_matches accepted prefix -> pending_fields prefix saved expected -> saved <> [] ->
  ~ Input.input_tokens (accepted ++ pending_words saved) conf rs.
Proof.
  intros Prefix Pending Nonempty Whole. destruct saved as [|x xs]; [contradiction |].
  assert (Words : pending_words (x :: xs) = spelling (saved_word x) :: map spelling (map saved_word xs))
    by (unfold pending_words; cbn [map]; now rewrite map_map).
  destruct Pending as (Key & Short).
  assert (Bound : Zlength (saved_word x :: map saved_word xs) < expected).
  { change (Zlength (map saved_word (x :: xs)) < expected). now rewrite Zlength_map. }
  rewrite Words in Whole. destruct prefix as [|cfg past actors entries]; cbn [prefix_matches] in Prefix.
  - subst accepted. destruct (InputPrefix.legal_header_width _ _ _ Whole) as (tag & payload & tail & Eq & Width).
    eapply partial_record_short; eassumption.
  - destruct Prefix as (Prior & _).
    destruct (InputPrefix.configured_prefix_split _ _ _ _ _ _ Prior Whole) as (_ & future & _ & Legal).
    destruct (InputPrefix.legal_data_width _ _ _ Legal ltac:(discriminate)) as (tag & payload & tail & Eq & Width).
    eapply partial_record_short; eassumption.
Qed.
