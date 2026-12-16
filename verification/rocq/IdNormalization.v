From Coq Require Import List ZArith Lia Bool Strings.Ascii Strings.String.
From SemFlow Require Import Input.
Import ListNotations.
Local Open Scope char_scope.
Local Open Scope Z_scope.

Definition digit_value c := Z.of_nat (nat_of_ascii c) - 48.
Definition decimal_byte c := 0 <= digit_value c <= 9.
Definition digits_value xs := fold_left (fun n c => 10 * n + digit_value c) xs 0.

Lemma decimal_as_fold xs n :
  decimal xs n <-> xs <> [] /\ Forall decimal_byte xs /\ n = digits_value xs.
Proof.
  split.
  - intro D; induction D as [c d Hd | c tail d m Hd D [Ne [Digits ->]]];
      destruct Hd as [-> Dc].
    + split; [discriminate |]. split.
      * constructor; [exact Dc | constructor].
      * unfold digits_value, digit_value; cbn [fold_left]; lia.
    + split; [intro Abs; apply app_eq_nil in Abs as [_ Abs]; discriminate |].
      split.
      * apply Forall_app; split; [assumption | constructor; [exact Dc | constructor]].
      * unfold digits_value; rewrite fold_left_app; reflexivity.
  - revert n; induction xs as [|c tail IH] using rev_ind.
    + intros ? [Abs _]; contradiction.
    + intros n [_ [Digits ->]]. apply Forall_app in Digits as [Prefix Last].
      inversion Last as [|? ? DC _]; clear Last.
      destruct tail as [|b tail].
      * constructor; unfold digit, digits_value; cbn [app fold_left Z.mul Z.add]; auto.
      * replace (digits_value ((b :: tail) ++ [c])) with (10 * digits_value (b :: tail) + digit_value c)
          by (unfold digits_value; rewrite fold_left_app; reflexivity).
        apply MoreDigits; [split; [reflexivity | exact DC] |].
        apply IH; split; [discriminate | auto].
Qed.

Definition id_digits xs :=
  match xs with c :: rest => if ascii_dec c "+" then rest else xs | [] => [] end.
Fixpoint strip_zeroes xs :=
  match xs with
  | [] => []
  | x :: rest => if ascii_dec x "0" then strip_zeroes rest else xs
  end.
Definition canonical_id xs := strip_zeroes (id_digits xs).

Lemma zeroes_split xs :
  exists zeroes, Forall (fun c => c = "0") zeroes /\ xs = zeroes ++ strip_zeroes xs.
Proof.
  induction xs as [|c rest IH].
  - exists []; split; constructor || reflexivity.
  - cbn [strip_zeroes]. destruct (ascii_dec c "0") as [-> | NotZero].
    + destruct IH as [zs [Zeroes Same]]. exists ("0" :: zs); split; [constructor; auto | now rewrite <- app_comm_cons, <- Same].
    + exists []; split; [constructor | reflexivity].
Qed.

Lemma zeroes_stripped xs c rest : strip_zeroes xs = c :: rest -> c <> "0".
Proof.
  induction xs as [|x tail IH]; cbn [strip_zeroes]; [discriminate |].
  destruct (ascii_dec x "0"); [apply IH | congruence].
Qed.

Lemma zeros_evaluate_empty xs : Forall (fun c => c = "0") xs -> digits_value xs = 0.
Proof.
  induction 1; [reflexivity |]. subst x.
  unfold digits_value in *; change (fold_left (fun n c => 10*n + digit_value c) l 0 = 0).
  exact IHForall.
Qed.

Lemma canonical_digits_value xs :
  digits_value xs = digits_value (strip_zeroes xs) /\
  (Forall decimal_byte xs <-> Forall decimal_byte (strip_zeroes xs)).
Proof.
  destruct (zeroes_split xs) as [zs [Zeroes Same]].
  assert (Forall decimal_byte zs).
  { clear Same; induction Zeroes; [constructor |]. subst x; constructor; [vm_compute; intuition discriminate | exact IHZeroes]. }
  split; rewrite Same at 1.
  - unfold digits_value at 1; rewrite fold_left_app.
    fold (digits_value zs). rewrite (zeros_evaluate_empty _ Zeroes); reflexivity.
  - rewrite Forall_app. tauto.
Qed.

Lemma evaluation_at_least xs start :
  Forall decimal_byte xs -> 0 <= start ->
  start <= fold_left (fun n c => 10*n + digit_value c) xs start.
Proof.
  intros D; revert start. induction D; intros start Nonneg; cbn [fold_left]; [lia |].
  unfold decimal_byte in H. specialize (IHD (10*start + digit_value x) ltac:(lia)); lia.
Qed.

Lemma positive_canonical_digits xs :
  Forall decimal_byte (strip_zeroes xs) -> strip_zeroes xs <> [] ->
  0 < digits_value (strip_zeroes xs).
Proof.
  destruct (strip_zeroes xs) as [|c rest] eqn:Strip; [contradiction |].
  intros Digits _. pose proof (zeroes_stripped _ _ _ Strip) as Nonzero.
  inversion Digits as [|? ? First Tail].
  assert (digit_value c <> 0) as NonzeroDigit.
  { intro Eq. apply Nonzero. rewrite <- (ascii_nat_embedding c), <- (ascii_nat_embedding "0"). f_equal.
    unfold digit_value in Eq. change (nat_of_ascii "0") with 48%nat. lia. }
  unfold decimal_byte in First. unfold digits_value; cbn [fold_left].
  replace (10*0 + digit_value c) with (digit_value c) by lia.
  pose proof (evaluation_at_least rest (digit_value c) Tail ltac:(lia)). lia.
Qed.

Lemma valid_digits_unchanged_by_plus ds :
  Forall decimal_byte ds -> id_digits ds = ds.
Proof.
  intros D; destruct ds as [|c tail]; [reflexivity |]. cbn [id_digits].
  destruct (ascii_dec c "+") as [-> | Other]; [| reflexivity].
  inversion D as [|? ? Bad _]. vm_compute in Bad. intuition discriminate.
Qed.

Lemma positive_digits_canonical ds n :
  decimal ds n -> 0 < n ->
  strip_zeroes ds <> [] /\ Forall decimal_byte (strip_zeroes ds) /\ n = digits_value (strip_zeroes ds).
Proof.
  intros D P. apply decimal_as_fold in D as [_ [Digits E]].
  destruct (canonical_digits_value ds) as [Value All].
  rewrite Value in E. split.
  - intro Empty. rewrite Empty in E. change (n = 0) in E. lia.
  - split; [now apply All | exact E].
Qed.

(* Trim exactly the optional '+' and leading '0's, without an integer size
   bound. This is the pure counterpart of the string operations in parse_task. *)
Theorem id_normalization_spec token n :
  (canonical_id token <> [] /\ Forall decimal_byte (canonical_id token) /\ n = digits_value (canonical_id token)) <->
  integer (string_of_list_ascii token) n /\ 0 < n.
Proof.
  split.
  - intros (Ne & Digits & ->).
    unfold canonical_id in *.
    destruct (canonical_digits_value (id_digits token)) as [Value All].
    split; [|exact (positive_canonical_digits _ Digits Ne)].
    rewrite <- Value.
    assert (Dec : decimal (id_digits token) (digits_value (id_digits token))).
    { apply decimal_as_fold. split.
      - intro Empty. rewrite Empty in Ne. contradiction.
      - split; [now apply All | reflexivity]. }
    destruct token as [|c rest]; [cbn in Ne; contradiction |].
    cbn [id_digits string_of_list_ascii] in *. destruct (ascii_dec c "+") as [-> | Plus].
    + now apply PositiveSign.
    + change (integer (string_of_list_ascii (c :: rest)) (digits_value (c :: rest))). now apply UnsignedDigits.
  - intros [Int Positive].
    remember (string_of_list_ascii token) as text eqn:Text in Int.
    destruct Int as [ds n D | ds n D | ds n D].
    + apply (f_equal list_ascii_of_string) in Text.
      rewrite !list_ascii_of_string_of_list_ascii in Text; subst token.
      unfold canonical_id.
      rewrite valid_digits_unchanged_by_plus by (apply decimal_as_fold in D; tauto).
      now apply positive_digits_canonical.
    + apply (f_equal list_ascii_of_string) in Text.
      cbn [list_ascii_of_string] in Text; rewrite !list_ascii_of_string_of_list_ascii in Text.
      subst token. unfold canonical_id. change (id_digits ("+" :: ds)) with ds.
      now apply positive_digits_canonical.
    + exfalso. apply decimal_as_fold in D as [_ [Digits ->]].
      unfold digits_value in Positive. pose proof (evaluation_at_least ds 0 Digits ltac:(lia)); lia.
Qed.

Definition canonical_digits xs :=
  Forall decimal_byte xs /\ match xs with [] => True | c :: _ => c <> "0" end.
Lemma strip_zeroes_canonical xs : Forall decimal_byte (strip_zeroes xs) -> canonical_digits (strip_zeroes xs).
Proof.
  intro D; split; [exact D |].
  destruct (strip_zeroes xs) eqn:E; [exact I | eapply zeroes_stripped; exact E].
Qed.
Lemma canonical_positive xs : canonical_digits xs -> xs <> [] -> 0 < digits_value xs.
Proof.
  intros [Digits First] Nonempty.
  assert (strip_zeroes xs = xs) as E.
  { destruct xs; [reflexivity | cbn [strip_zeroes]; destruct (ascii_dec a "0"); tauto]. }
  pose proof (positive_canonical_digits xs ltac:(now rewrite E) ltac:(now rewrite E)) as P. now rewrite E in P.
Qed.
Lemma canonical_prefix xs c : canonical_digits (xs ++ [c]) -> canonical_digits xs /\ decimal_byte c.
Proof.
  intros [D H]. apply Forall_app in D as [D Last]. inversion Last.
  split; [now split; destruct xs | assumption].
Qed.
Lemma digits_value_snoc xs c : digits_value (xs ++ [c]) = 10 * digits_value xs + digit_value c.
Proof. unfold digits_value; rewrite fold_left_app; reflexivity. Qed.
Lemma digit_value_injective c d : digit_value c = digit_value d -> c = d.
Proof.
  intro Eq; rewrite <- (ascii_nat_embedding c), <- (ascii_nat_embedding d).
  f_equal; unfold digit_value in Eq; lia.
Qed.

Theorem canonical_digits_injective xs ys :
  canonical_digits xs -> canonical_digits ys -> digits_value xs = digits_value ys -> xs = ys.
Proof.
  revert ys; induction xs as [|c xs IH] using rev_ind; intros ys X Y Equal.
  - destruct ys as [|d ys]; [reflexivity |].
    pose proof (canonical_positive _ Y ltac:(discriminate)) as Pos. change (0 = digits_value (d :: ys)) in Equal. lia.
  - destruct (rev ys) as [|d r] eqn:R; apply (f_equal (@rev ascii)) in R;
      rewrite rev_involutive in R; cbn [rev] in R; subst ys.
    + assert (xs ++ [c] <> []) by (intro E; apply app_eq_nil in E as [_ Bad]; discriminate).
      pose proof (canonical_positive _ X H) as Pos. change (digits_value (xs ++ [c]) = 0) in Equal. lia.
    + destruct (canonical_prefix _ _ X) as [PrefixX DigitX].
      destruct (canonical_prefix _ _ Y) as [PrefixY DigitY].
      rewrite !digits_value_snoc in Equal. unfold decimal_byte in *.
      assert (c = d) as -> by (apply digit_value_injective; lia).
      rewrite (IH _ PrefixX PrefixY ltac:(lia)); reflexivity.
Qed.

Theorem canonical_id_detects_duplicate x y nx ny :
  integer (string_of_list_ascii x) nx -> 0 < nx ->
  integer (string_of_list_ascii y) ny -> 0 < ny ->
  canonical_id x = canonical_id y <-> nx = ny.
Proof.
  intros X PX Y PY.
  destruct (proj2 (id_normalization_spec x nx) (conj X PX)) as [_ [Dx ->]].
  destruct (proj2 (id_normalization_spec y ny) (conj Y PY)) as [_ [Dy ->]].
  split; [congruence |].
  apply canonical_digits_injective; now apply strip_zeroes_canonical.
Qed.
