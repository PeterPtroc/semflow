From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight.
From SemFlow Require ConfigWords ConfigNumber Input DecimalPrefix.
Local Close Scope string_scope.

Definition lf := ascii_of_nat 10.
Definition nul := ascii_of_nat 0.
Definition delimiters : list ascii := map ascii_of_nat [32; 9; 13; 10; 11; 12]%nat.

Theorem delimiters_match_clight : gvar_init v_whitespace =
  map (fun b => Init_int8 (Int.repr (Byte.unsigned b)))
    (ConfigNumber.token_bytes delimiters ++ [Byte.zero]).
Proof. reflexivity. Qed.

Theorem delimiter_membership c : In c delimiters <-> Input.whitespace c = true.
Proof.
  unfold Input.whitespace. rewrite existsb_exists. split.
  - unfold delimiters. rewrite in_map_iff. intros (n & <- & N).
    exists n. split.
    + cbn in N |- *. tauto.
    + rewrite nat_ascii_embedding by (cbn in N; intuition lia). apply Nat.eqb_refl.
  - intros (n & N & Eq). apply Nat.eqb_eq in Eq. unfold delimiters.
    rewrite in_map_iff. exists n. split.
    + now rewrite <- Eq, ascii_nat_embedding.
    + cbn in N |- *. tauto.
Qed.

Definition is_space c := Input.whitespace c = true.
Definition is_word c := Input.whitespace c = false.

(* Outcome of one glibc strtok_r call starting at a saved position in a
   NUL-terminated line. The final delimiter, when present, is overwritten. *)
Inductive TokenReply :=
| NoToken
| LastWord (skipped word : list ascii)
| MoreWords (skipped word : list ascii) (delimiter : ascii) (suffix : list ascii).

Inductive token_call : list ascii -> TokenReply -> Prop :=
| OnlySpaces rest : Forall is_space rest -> token_call rest NoToken
| AtEnd skip word : Forall is_space skip -> Forall is_word word -> word <> [] ->
    token_call (skip ++ word) (LastWord skip word)
| BeforeSpace skip word delimiter rest :
    Forall is_space skip -> Forall is_word word -> word <> [] -> is_space delimiter ->
    token_call (skip ++ word ++ delimiter :: rest) (MoreWords skip word delimiter rest).

Definition token_words r := match r with
  | NoToken => []
  | LastWord _ w => [string_of_list_ascii w]
  | MoreWords _ w _ rest => string_of_list_ascii w :: Input.lex [] rest
  end.

Lemma skip_spaces skip rest : Forall is_space skip -> Input.lex [] (skip ++ rest) = Input.lex [] rest.
Proof.
  intro Spaces. induction Spaces as [|c skip C Spaces IH]; cbn [app Input.lex]; [reflexivity |].
  unfold is_space in C. now rewrite C.
Qed.

Lemma read_word word rev_word rest : Forall is_word word ->
  Input.lex rev_word (word ++ rest) = Input.lex (rev word ++ rev_word) rest.
Proof.
  intro Word. revert rev_word. induction Word as [|c word C Word IH]; intro rev_word;
    cbn [app Input.lex rev]; [reflexivity |].
  unfold is_word in C. rewrite C, IH, <- app_assoc. reflexivity.
Qed.

Theorem token_call_lex rest reply : token_call rest reply -> Input.lex [] rest = token_words reply.
Proof.
  intro Call. destruct Call as [space Space | skip w Skip W Nonempty |skip w sep tail Skip W Nonempty Sep].
  - rewrite <- (app_nil_r space), skip_spaces by exact Space. reflexivity.
  - rewrite skip_spaces by exact Skip. rewrite <- (app_nil_r w) at 1.
    rewrite read_word, app_nil_r by exact W. cbn [Input.lex token_words].
    destruct (rev w) as [|c rr] eqn:Rev; [apply (f_equal (@rev ascii)) in Rev; rewrite rev_involutive in Rev; contradiction |].
    now rewrite <- Rev, rev_involutive.
  - rewrite skip_spaces by exact Skip. rewrite read_word, app_nil_r by exact W.
    cbn [Input.lex token_words]. unfold is_space in Sep. rewrite Sep.
    destruct (rev w) as [|c rr] eqn:Rev; [apply (f_equal (@rev ascii)) in Rev; rewrite rev_involutive in Rev; contradiction |].
    now rewrite <- Rev, rev_involutive.
Qed.

Lemma split_run p (s : list ascii) :
  exists yes no, s = yes ++ no /\ Forall (fun c => p c = true) yes /\
    match no with [] => True | c :: _ => p c = false end.
Proof.
  induction s as [|c rest (yes & no & R & All & Stop)].
  - exists [], []. repeat constructor.
  - destruct (p c) eqn:C.
    + exists (c :: yes), no. cbn [app]. split; [now rewrite <- R | split; [now constructor | exact Stop]].
    + exists [], (c :: rest). repeat split; [constructor | assumption].
Qed.

Theorem token_call_exists rest : exists reply, token_call rest reply.
Proof.
  destruct (split_run Input.whitespace rest) as (skip & [|c tail] & Rest & Skip & C).
  - rewrite Rest, app_nil_r. exists NoToken. now constructor.
  - destruct (split_run (fun ch => negb (Input.whitespace ch)) (c :: tail)) as (w & [|sep suffix] & Word & W & Sep).
    all: assert (Nonempty : w <> []) by (intro E; subst w; cbn [app] in Word; try discriminate;
      inversion Word; subst; change (negb (Input.whitespace sep) = false) in Sep;
      rewrite C in Sep; discriminate).
    all: assert (N : Forall is_word w) by
      (eapply Forall_impl; [intros x Hx; unfold is_word; exact (proj1 (Bool.negb_true_iff _) Hx) | exact W]).
    + rewrite Rest, Word, app_nil_r. exists (LastWord skip w). now constructor.
    + rewrite Rest, Word. exists (MoreWords skip w sep suffix). constructor; auto.
      now apply Bool.negb_false_iff in Sep.
Qed.

Theorem token_call_progress s skip w delimiter rest : token_call s (MoreWords skip w delimiter rest) ->
  (length rest < length s)%nat /\ w <> [] /\ DecimalPrefix.token_has_no_space w.
Proof. intro Call. inversion Call; subst. rewrite !app_length. cbn [length]. intuition lia. Qed.

(* An EOF without a newline may still deliver the final nonempty chunk. *)
Inductive normal_lines : list ascii -> list (list ascii) -> Prop :=
| EndOfFile : normal_lines [] []
| UnterminatedLine line : line <> [] -> ~ In lf line -> normal_lines line [line]
| TerminatedLine front rest lines : ~ In lf front -> normal_lines rest lines ->
    normal_lines (front ++ lf :: rest) ((front ++ [lf]) :: lines).

Lemma lex_split_newline front rest current :
  Input.lex current (front ++ lf :: rest) = Input.lex current (front ++ [lf]) ++ Input.lex [] rest.
Proof.
  revert current. induction front as [|c front IH]; intros [|d current]; cbn [app Input.lex].
  - reflexivity.
  - reflexivity.
  - destruct (Input.whitespace c); apply IH.
  - destruct (Input.whitespace c); cbn [app]; rewrite IH; reflexivity.
Qed.

Theorem lex_normal_lines input lines : normal_lines input lines ->
  Input.lex [] input = concat (map (Input.lex []) lines).
Proof.
  intro Lines. induction Lines; cbn [map concat]; [reflexivity | apply eq_sym, app_nil_r |].
  now rewrite lex_split_newline, IHLines.
Qed.

Theorem normal_lines_source_bytes input lines : normal_lines input lines -> input = concat lines.
Proof.
  intro Lines. induction Lines; cbn [concat]; [reflexivity | apply eq_sym, app_nil_r |].
  now rewrite <- app_assoc, <- IHLines.
Qed.

Theorem line_nul_scans_exact input lines : normal_lines input lines ->
  (Forall (fun l => ~ In nul l) lines <-> ~ In nul input).
Proof.
  intro Lines. rewrite (normal_lines_source_bytes _ _ Lines), Forall_forall, in_concat.
  firstorder.
Qed.
