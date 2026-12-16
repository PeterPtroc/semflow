From Coq Require Import Strings.Ascii Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition bytes (word : string) := map (fun c => Byte.repr (Z.of_nat (nat_of_ascii c))) (list_ascii_of_string word).
Local Open Scope string_scope.
Definition config_word := bytes "CONFIG".
Definition delay_word := bytes "DELAY".
Definition task_word := bytes "TASK".

Definition word_eq_dec : forall (x y : list byte), {x = y} + {x <> y}.
Proof. decide equality. apply Byte.eq_dec. Defined.
Definition arity (has_config : bool) word : Z :=
  if has_config then
    if word_eq_dec word delay_word then 4
    else if word_eq_dec word task_word then 5 else 0
  else if word_eq_dec word config_word then 6 else 0.

(* Only the equality/non-equality part of libc strcmp is used here. *)
Definition strcmp_spec :=
  DECLARE _strcmp
  WITH sh1 : share, sh2 : share, p : val, q : val, x : list byte, y : list byte
  PRE [ tptr tuchar, tptr tuchar ]
    PROP (readable_share sh1; readable_share sh2)
    PARAMS (p; q) SEP (cstring sh1 x p; cstring sh2 y q)
  POST [ tint ] EX r : int,
    PROP (r = Int.zero <-> x = y) RETURN (Vint r)
    SEP (cstring sh1 x p; cstring sh2 y q).

Definition keywords gv :=
  [cstring Ers config_word (gv ___stringlit_11);
   cstring Ers delay_word (gv ___stringlit_12);
   cstring Ers task_word (gv ___stringlit_13)].

Definition record_size_spec :=
  DECLARE _record_size
  WITH sh : share, p : val, word : list byte, has_config : bool, gv : globals
  PRE [ tptr tuchar, tbool ]
    PROP (readable_share sh) PARAMS (p; Val.of_bool has_config) GLOBALS (gv)
    SEP (cstring sh word p; fold_right_sepcon (keywords gv))
  POST [ tulong ]
    PROP () RETURN (Vlong (Int64.repr (arity has_config word)))
    SEP (cstring sh word p; fold_right_sepcon (keywords gv)).

Definition Gprog : funspecs := ltac:(with_library prog [strcmp_spec; record_size_spec]).

Lemma literals_match_grammar :
  gvar_init v___stringlit_11 = map (fun c => Init_int8 (Int.repr (Byte.unsigned c))) (config_word ++ [Byte.zero]) /\
  gvar_init v___stringlit_12 = map (fun c => Init_int8 (Int.repr (Byte.unsigned c))) (delay_word ++ [Byte.zero]) /\
  gvar_init v___stringlit_13 = map (fun c => Init_int8 (Int.repr (Byte.unsigned c))) (task_word ++ [Byte.zero]).
Proof. repeat split. Qed.

Ltac literal_resources := unfold keywords, fold_right_sepcon; entailer!.
Ltac evaluate_arity :=
  cbn [arity]; repeat match goal with
  | |- context [word_eq_dec ?word ?key] => destruct (word_eq_dec word key); try solve [exfalso; intuition congruence]
  end; literal_resources.

Lemma arity_fits_int has_config word :
  Int.min_signed <= arity has_config word <= Int.max_signed.
Proof.
  destruct has_config; cbn [arity];
    repeat match goal with |- context [word_eq_dec ?x ?y] => destruct (word_eq_dec x y) end; rep_lia.
Qed.

Ltac last_keyword result id sh word p gv :=
  forward_if (PROP () LOCAL (temp id (Vint (Int.repr result)))
                 SEP (cstring sh word p; fold_right_sepcon (keywords gv)));
  [ forward; evaluate_arity
  | forward; evaluate_arity
  | forward; literal_resources; rewrite Int.signed_repr by apply arity_fits_int; reflexivity ].

Theorem body_record_size : semax_body Vprog Gprog f_record_size record_size_spec.
Proof.
  start_function. forward.
  unfold keywords, fold_right_sepcon.
  repeat progress flatten_sepcon_in_SEP. normalize.
  destruct has_config.
  - forward_if.
    + match goal with H : Int.repr (Z.b2z true) = Int.zero |- _ => discriminate H end.
    + forward_call (sh, Ers, p, gv ___stringlit_12, word, delay_word).
      Intros r. forward_if.
      * assert (word = delay_word) by intuition.
        forward. evaluate_arity.
      * assert (word <> delay_word) by intuition.
        forward_call (sh, Ers, p, gv ___stringlit_13, word, task_word).
        Intros v.
        last_keyword (arity true word) _t'5 sh word p gv.
  - forward_if.
    + forward_call (sh, Ers, p, gv ___stringlit_11, word, config_word).
      Intros v.
      last_keyword (arity false word) _t'2 sh word p gv.
    + match goal with H : Int.repr (Z.b2z false) <> Int.zero |- _ => elim H; reflexivity end.
Qed.
