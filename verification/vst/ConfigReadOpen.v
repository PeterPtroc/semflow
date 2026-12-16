From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadRecords.
From SemFlow Require ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition bad_keyword_message (configured : bool) :=
  if configured then "expected DELAY or TASK"%string else "expected CONFIG"%string.
Definition bad_keyword_symbol (configured : bool) := if configured then ___stringlit_21 else ___stringlit_20.
Definition keyword_error_at gv configured :=
  cstring Ers (ConfigWords.bytes (bad_keyword_message configured)) (gv (bad_keyword_symbol configured)).

Theorem keyword_error_generated (configured : bool) :
  gvar_init (if configured then v___stringlit_21 else v___stringlit_20) =
  map (fun b => Init_int8 (Int.repr (Byte.unsigned b)))
      (ConfigWords.bytes (bad_keyword_message configured) ++ [Byte.zero]).
Proof. now destruct configured. Qed.

Definition bad_keyword_choice := Sifthenelse (Etempvar _has_config tbool)
  (Sset _t'9 (Ecast (Evar ___stringlit_21 (tarray tuchar 23)) uchar_ptr))
  (Sset _t'9 (Ecast (Evar ___stringlit_20 (tarray tuchar 16)) uchar_ptr)).
Definition check_width := Sifthenelse (Ebinop Oeq (Etempvar _expected tulong) (Econst_int Int.zero tint) tint)
  (Ssequence (Ssequence bad_keyword_choice (Sset _error (Etempvar _t'9 uchar_ptr))) Sbreak) Sskip.
Definition open_record := Sifthenelse (Ebinop Oeq (Etempvar _count tulong) (Econst_int Int.zero tint) tint)
  (Ssequence (Sset _start_line (Etempvar _line_no tulong)) (Ssequence select_width check_width)) Sskip.

Fixpoint find_open_record (s : statement) : list statement :=
  match s with
  | Sifthenelse (Ebinop Oeq (Etempvar id _) _ _) (Ssequence (Sset dst _) _) Sskip =>
      if andb (Pos.eqb id _count) (Pos.eqb dst _start_line) then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_open_record p ++ find_open_record q
  | _ => []
  end.

Theorem open_record_generated : find_open_record (fn_body f_config_read) = [open_record].
Proof. reflexivity. Qed.

Lemma arity_bounded configured word : 0 <= ConfigWords.arity configured word <= 6.
Proof.
  unfold ConfigWords.arity. destruct configured;
    repeat match goal with |- context [ConfigWords.word_eq_dec ?x ?y] => destruct (ConfigWords.word_eq_dec x y) end; lia.
Qed.

Definition choose_new n (original fresh : Z) := if Z.eq_dec n 0 then fresh else original.

Local Ltac solve_bad_test := first [discriminate | congruence | exfalso; lia].

Theorem config_read_opens_record {Espec : OracleKind} sh p bytes gv configured n first current old_width :
  let res := [cstring sh bytes p; fold_right_sepcon (ConfigWords.keywords gv);
               keyword_error_at gv false; keyword_error_at gv true] in
  let width := choose_new n old_width (ConfigWords.arity configured bytes) in
  let saved_line := choose_new n first current in
  semax records_context
    (PROP (readable_share sh; 0 <= n < 6; n <> 0 -> n < old_width <= 6)
     LOCAL (temp _word p; temp _has_config (Val.of_bool configured); temp _line_no (size_word current);
            temp _start_line (size_word first); temp _count (size_word n); temp _expected (size_word old_width);
            temp _error nullval; gvars gv)
     (SEPx res))
    (hd Sskip (find_open_record (fn_body f_config_read)))
    {| RA_normal := PROP (n < width <= 6)
       LOCAL (temp _expected (size_word width); temp _start_line (size_word saved_line); temp _error nullval)
       (SEPx res);
       RA_break := PROP (n = 0; width = 0)
       LOCAL (temp _expected (size_word 0); temp _start_line (size_word current);
              temp _error (gv (bad_keyword_symbol configured)))
       (SEPx res);
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. rewrite open_record_generated. cbn [hd].
  unfold open_record, check_width, select_width, records_context, uchar_ptr, choose_new, size_word.
  simplify_func_tycontext. abbreviate_semax. Intros.
  destruct (Z.eq_dec n 0) as [-> | Nonzero].
  - forward_if.
    + forward. apply seq_assoc1. forward_call (sh, p, bytes, configured, gv).
      { destruct configured; entailer!. }
      forward.
      pose proof (arity_bounded configured bytes) as Bound.
      destruct (Z.eq_dec (ConfigWords.arity configured bytes) 0) as [Zero | Nonzero].
      * rewrite Zero. forward_if.
        -- unfold bad_keyword_choice. apply seq_assoc1.
           forward_if (PROP () LOCAL (temp _t'9 (gv (bad_keyword_symbol configured));
                   temp _start_line (Vlong (Int64.repr current)); temp _expected (Vlong Int64.zero); gvars gv)
             SEP (cstring sh bytes p; fold_right_sepcon (ConfigWords.keywords gv);
                  keyword_error_at gv false; keyword_error_at gv true)).
           ++ destruct configured; try solve [solve_bad_test].
              unfold keyword_error_at, bad_keyword_message, bad_keyword_symbol. forward. entailer!.
           ++ destruct configured; try solve [solve_bad_test].
              unfold keyword_error_at, bad_keyword_message, bad_keyword_symbol. forward. entailer!.
           ++ forward.
              { destruct configured; unfold keyword_error_at, bad_keyword_message, bad_keyword_symbol; entailer!. }
              forward. apply andp_left2. intro rho.
              unfold PROPx, LOCALx, local, lift1. cbn [fold_right map]. unfold_lift. normalize.
              change Int64.zero with (Int64.repr 0) in *.
              repeat match goal with
              | |- context [((?A && ?B) : environ -> mpred) ?r] =>
                  change (((A && B) : environ -> mpred) r) with ((A r) && (B r))%logic
              end.
              change ((!! (0 = 0 /\ ConfigWords.arity configured bytes = 0 /\ True)) rho)
                with ((!! (0 = 0 /\ ConfigWords.arity configured bytes = 0 /\ True)) : mpred).
              cbn [locald_denote]. unfold_lift.
              repeat match goal with
              | |- context [((!! ?fact) : environ -> mpred) ?r] =>
                   change (((!! fact) : environ -> mpred) r) with ((!! fact) : mpred)
              | |- context [((fun r : environ => !! ?body) ?arg) && _] => cbn beta
              end.
              apply andp_right; [apply prop_right; auto |].
              apply andp_right; [| apply andp_left2, derives_refl].
              apply andp_left1, prop_left. intro Locals. apply prop_right. tauto.
        -- solve_bad_test.
      * forward_if.
        -- exfalso. apply Nonzero. match goal with Eq : Int64.repr (ConfigWords.arity configured bytes) = _ |- _ =>
             change (Int64.repr (ConfigWords.arity configured bytes) = Int64.repr 0) in Eq;
             apply (f_equal Int64.unsigned) in Eq; now rewrite !Int64.unsigned_repr in Eq by rep_lia
           end.
        -- forward. entailer!; lia.
    + solve_bad_test.
  - forward_if.
    + exfalso. apply Nonzero. match goal with Eq : Int64.repr n = _ |- _ =>
        change (Int64.repr n = Int64.repr 0) in Eq; apply (f_equal Int64.unsigned) in Eq;
        now rewrite !Int64.unsigned_repr in Eq by rep_lia
      end.
    + forward. entailer!; intuition.
Qed.
