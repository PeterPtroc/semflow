From Coq Require Import List ZArith Lia Strings.Ascii Strings.String.
From SemFlow Require Import Input IdNormalization.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition token_has_no_space := Forall (fun c => whitespace c = false).

Theorem lex_token_spacing bytes rev_word :
  token_has_no_space rev_word ->
  Forall (fun word => token_has_no_space (list_ascii_of_string word)) (lex rev_word bytes).
Proof.
  revert rev_word; induction bytes as [|c tail IH]; intros rev_word Clean.
  - destruct rev_word; cbn [lex]; [apply Forall_nil |].
    apply Forall_cons; [|apply Forall_nil].
    rewrite list_ascii_of_string_of_list_ascii. now apply Forall_rev.
  - cbn [lex]. destruct (whitespace c) eqn:Space.
    + destruct rev_word; [apply IH, Forall_nil |].
      apply Forall_cons; [|apply IH, Forall_nil].
      rewrite list_ascii_of_string_of_list_ascii. now apply Forall_rev.
    + apply IH, Forall_cons; assumption.
Qed.

Definition token_value word :=
  match word with
  | EmptyString => 0
  | String c tail =>
      if Ascii.eqb c "+" then digits_value (list_ascii_of_string tail)
      else if Ascii.eqb c "-" then -digits_value (list_ascii_of_string tail)
      else digits_value (list_ascii_of_string word)
  end.

Lemma integer_properties word n : integer word n ->
  word <> EmptyString /\ n = token_value word.
Proof.
  destruct 1 as [chars n D | chars n D | chars n D];
    destruct (proj1 (decimal_as_fold _ _) D) as [Nonempty [Range Value]].
  - destruct chars as [|c tail]; [contradiction |].
    pose proof (Forall_inv Range) as Digit.
    unfold decimal_byte in Digit.
    assert (c <> "+"%char /\ c <> "-"%char) as [Plus Minus].
    { split; intro Bad; subst c; vm_compute in Digit; intuition discriminate. }
    split; [discriminate |].
    cbn [string_of_list_ascii token_value].
    rewrite (proj2 (Ascii.eqb_neq _ _) Plus), (proj2 (Ascii.eqb_neq _ _) Minus).
    change (n = digits_value (list_ascii_of_string (string_of_list_ascii (c :: tail)))).
    now rewrite list_ascii_of_string_of_list_ascii.
  - split; [discriminate |].
    cbn [token_value]. now rewrite list_ascii_of_string_of_list_ascii.
  - split; [discriminate |].
    cbn [token_value]. now rewrite list_ascii_of_string_of_list_ascii, <- Value.
Qed.

Lemma integer_unique word n m : integer word n -> integer word m -> n = m.
Proof.
  intros A B. now rewrite (proj2 (integer_properties _ _ A)), (proj2 (integer_properties _ _ B)).
Qed.

(* The initial decimal sequence recognized by base-ten strtol in the C
   locale on a token without whitespace. Rest starts at its end pointer. *)
Inductive decimal_scan (text : list ascii) : option (nat * Z) -> Prop :=
| NoDecimal :
    (forall prefix rest n, text = (prefix ++ rest)%list ->
                           ~ integer (string_of_list_ascii prefix) n) ->
    decimal_scan text None
| DecimalPrefix prefix rest n :
    text = (prefix ++ rest)%list ->
    integer (string_of_list_ascii prefix) n ->
    (forall prefix' rest' n', text = (prefix' ++ rest')%list ->
      integer (string_of_list_ascii prefix') n' -> (List.length prefix' <= List.length prefix)%nat) ->
    decimal_scan text (Some (List.length prefix, n)).

Lemma scan_end_in_token text cut n : decimal_scan text (Some (cut, n)) ->
  (0 < cut <= List.length text)%nat.
Proof.
  intro Scan; inversion Scan as [|prefix rest m Text Prefix Maximal]; subst.
  rewrite app_length; split; [|lia].
  destruct prefix; [|cbn; lia].
  now destruct (integer_properties _ _ Prefix).
Qed.

Theorem scan_valid_token text n : integer (string_of_list_ascii text) n ->
  decimal_scan text (Some (List.length text, n)).
Proof.
  intro Value; apply (DecimalPrefix text text [] n); [now rewrite app_nil_r | exact Value |].
  intros prefix rest n' Cut Whole. rewrite Cut, app_length; lia.
Qed.

Theorem scan_full_integer text result n : decimal_scan text result ->
  integer (string_of_list_ascii text) n <-> result = Some (List.length text, n).
Proof.
  destruct 1 as [NoneRead | prefix rest m Text Prefix Maximal].
  - split; [intro Whole | discriminate].
    exfalso. eapply (NoneRead text [] n); [now rewrite app_nil_r | exact Whole].
  - split.
    + intro Whole. assert (List.length rest = 0)%nat as Empty.
      { specialize (Maximal text [] n ltac:(now rewrite app_nil_r) Whole).
        rewrite Text, app_length in Maximal. lia. }
      apply length_zero_iff_nil in Empty; subst rest.
      rewrite app_nil_r in Text; subst text. now rewrite (integer_unique _ _ _ Prefix Whole).
    + intro Eq. inversion Eq as [[SameLength SameValue]].
      rewrite Text, app_length in SameLength.
      assert (List.length rest = 0)%nat as Empty by lia.
      apply length_zero_iff_nil in Empty; subst rest.
      rewrite Text, app_nil_r, <- SameValue. exact Prefix.
Qed.

Lemma decimal_presence chars :
  decimal chars (digits_value chars) \/ (forall n, ~ decimal chars n).
Proof.
  destruct chars as [|c rest].
  - right. intros n D. apply decimal_as_fold in D. intuition.
  - assert (forall c, {decimal_byte c} + {~ decimal_byte c}) as Dec.
    { intro d. unfold decimal_byte.
      destruct (Z_le_dec 0 (digit_value d)), (Z_le_dec (digit_value d) 9);
        first [left; lia | right; lia]. }
    destruct (Forall_dec decimal_byte Dec (c :: rest)) as [Digits | Invalid].
    + left. apply decimal_as_fold. intuition discriminate.
    + right. intros n D. apply decimal_as_fold in D. intuition.
Qed.

Lemma decimal_does_not_start_with_sign c tail n :
  c = "+"%char \/ c = "-"%char -> ~ decimal (c :: tail) n.
Proof.
  intros [-> | ->] D; apply decimal_as_fold in D as [_ [Digits _]];
    pose proof (Forall_inv Digits) as First; vm_compute in First; intuition discriminate.
Qed.

Lemma integer_presence text :
  (exists n, integer (string_of_list_ascii text) n) \/
  (forall n, ~ integer (string_of_list_ascii text) n).
Proof.
  destruct text as [|c tail].
  - right. intros n H. apply integer_properties in H. intuition.
  - destruct (ascii_dec c "+") as [-> | OtherPlus].
    + destruct (decimal_presence tail) as [Valid | Invalid].
      * left. exists (digits_value tail). now apply PositiveSign.
      * right. intros n H. inversion H as [xs m D Same | xs m D Same | xs m D Same].
        -- apply (f_equal list_ascii_of_string) in Same.
           rewrite !list_ascii_of_string_of_list_ascii in Same. subst xs.
           exact (decimal_does_not_start_with_sign _ _ _ (or_introl eq_refl) D).
        -- apply (f_equal list_ascii_of_string) in Same.
           rewrite !list_ascii_of_string_of_list_ascii in Same. subst xs.
           exact (Invalid _ D).
    + destruct (ascii_dec c "-") as [-> | OtherMinus].
      * destruct (decimal_presence tail) as [Valid | Invalid].
        -- left. exists (-digits_value tail). now apply NegativeSign.
        -- right. intros n H. inversion H as [xs m D Same | xs m D Same | xs m D Same].
           ++ apply (f_equal list_ascii_of_string) in Same.
              rewrite !list_ascii_of_string_of_list_ascii in Same. subst xs.
              exact (decimal_does_not_start_with_sign _ _ _ (or_intror eq_refl) D).
           ++ apply (f_equal list_ascii_of_string) in Same.
              rewrite !list_ascii_of_string_of_list_ascii in Same. subst xs.
              exact (Invalid _ D).
      * destruct (decimal_presence (c :: tail)) as [Valid | Invalid].
        -- left. exists (digits_value (c :: tail)). now apply UnsignedDigits.
        -- right. intros n H. inversion H as [xs m D Same | xs m D Same | xs m D Same].
           ++ apply (f_equal list_ascii_of_string) in Same.
              rewrite !list_ascii_of_string_of_list_ascii in Same. subst xs.
              change (decimal (list_ascii_of_string (string_of_list_ascii (c :: tail))) n) in D.
              rewrite list_ascii_of_string_of_list_ascii in D. exact (Invalid _ D).
           ++ congruence.
           ++ congruence.
Qed.

Lemma omit_last_of_proper_prefix {X : Type} (text prefix rest : list X) last :
  text ++ [last] = prefix ++ rest -> rest <> [] -> exists suffix, text = prefix ++ suffix.
Proof.
  intros Split Nonempty.
  assert (List.length prefix <= List.length text)%nat as Len.
  { apply (f_equal (@List.length X)) in Split. rewrite !app_length in Split.
    destruct rest; [contradiction | cbn in Split; lia]. }
  assert (firstn (List.length prefix) (text ++ [last]) = prefix) as Prefix.
  { rewrite Split, firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r. }
  rewrite firstn_app in Prefix.
  replace (List.length prefix - List.length text)%nat with 0%nat in Prefix by lia.
  cbn in Prefix. rewrite app_nil_r in Prefix.
  exists (skipn (List.length prefix) text).
  rewrite <- Prefix at 1. symmetry. apply firstn_skipn.
Qed.

Theorem decimal_scan_total text : exists answer, decimal_scan text answer.
Proof.
  induction text as [|last text [answer Scan]] using rev_ind.
  - exists None. constructor. intros prefix rest n Split Value.
    symmetry in Split. apply app_eq_nil in Split as [-> _].
    apply integer_properties in Value. intuition.
  - destruct (integer_presence (text ++ [last])) as [[n Whole] | NoWhole].
    + exists (Some (List.length (text ++ [last]), n)). apply scan_valid_token, Whole.
    + assert (forall prefix rest n, text ++ [last] = prefix ++ rest ->
          integer (string_of_list_ascii prefix) n -> exists suffix, text = prefix ++ suffix) as Shorter.
      { intros prefix rest n Split Int.
        eapply omit_last_of_proper_prefix; [exact Split |].
        intro Empty. subst rest. rewrite app_nil_r in Split.
        subst prefix. exact (NoWhole _ Int). }
      destruct Scan as [NoneRead | prefix rest n Split Value Max].
      * exists None. constructor. intros pre suf m Eq IsInt.
        destruct (Shorter _ _ _ Eq IsInt) as [tail Earlier]. exact (NoneRead _ _ _ Earlier IsInt).
      * exists (Some (List.length prefix, n)). apply (DecimalPrefix _ prefix (rest ++ [last])).
        -- now rewrite app_assoc, <- Split.
        -- assumption.
        -- intros pre suf m Eq IsInt. destruct (Shorter _ _ _ Eq IsInt) as [tail Earlier].
           exact (Max _ _ _ Earlier IsInt).
Qed.
