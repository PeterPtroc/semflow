From Coq Require Import Lia Strings.String.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigOwned ConfigReadStart.
From SemFlow Require ConfigNumber ConfigWords.

#[local] Existing Instance ConfigWords.CompSpecs.

Definition read_label := "read input"%string.
Definition missing_text := ("input: missing CONFIG" ++ String (Ascii.ascii_of_nat 10) EmptyString)%string.
Definition partial_record := "incomplete record"%string.

Definition literal_bytes s := map (fun b => Init_int8 (Int.repr (Byte.unsigned b)))
  (ConfigWords.bytes s ++ [Byte.zero]).

Theorem end_literals_generated :
  map (@gvar_init type) [v___stringlit_18; v___stringlit_17; v___stringlit_16] =
  map literal_bytes [read_label; missing_text; partial_record].
Proof. reflexivity. Qed.

Definition diagnostic_literal (gv : globals) symbol text := cstring Ers (ConfigWords.bytes text) (gv symbol).
Definition end_literals gv := [diagnostic_literal gv ___stringlit_18 read_label;
  diagnostic_literal gv ___stringlit_17 missing_text;
  diagnostic_literal gv ___stringlit_16 partial_record].

Definition stderr_cell gv f := data_at Ers (tptr t_file) f (gv _stderr).
Definition fprintf_cc := {| cc_vararg := Some 2; cc_unproto := false; cc_structret := false |}.

Inductive ReadEnd := FailedRead | MissingHeader | PartialRecord | CompleteInput.
Definition finish_read state configured count :=
  if bad_read state then FailedRead
  else if negb configured then MissingHeader else if Z.eqb count 0 then CompleteInput else PartialRecord.
Definition end_result why := match why with CompleteInput => Vint Int.zero | _ => Vint Int.mone end.
Definition end_error gv why := match why with PartialRecord => gv ___stringlit_16 | _ => nullval end.

Inductive DiagnosticAttempt :=
| ReadDiagnostic (err : int)
| MissingConfigDiagnostic
| FileDiagnostic (label : string) (err : int).
Definition end_attempt why old := match why with
  | FailedRead => [ReadDiagnostic old]
  | MissingHeader => [MissingConfigDiagnostic]
  | _ => []
  end.

Definition handle_end := Sifthenelse (Etempvar _t'3 tint)
  (Scall None (Evar _perror (Tfunction [uchar_ptr] tvoid cc_default)) [Evar ___stringlit_18 (tarray tuchar 11)])
  (Sifthenelse (Eunop Onotbool (Etempvar _has_config tbool) tint)
    (Ssequence (Sset _t'22 (Evar _stderr (tptr t_file)))
      (Scall None (Evar _fprintf (Tfunction [tptr t_file; uchar_ptr] tint fprintf_cc))
        [Etempvar _t'22 (tptr t_file); Evar ___stringlit_17 (tarray tuchar 23)]))
    (Sifthenelse (Ebinop Cop.One (Etempvar _count tulong) (Econst_int Int.zero tint) tint)
      (Sset _error (Evar ___stringlit_16 (tarray tuchar 18)))
      (Sset _result (Econst_int Int.zero tint)))).

Fixpoint find_handle_end (s : statement) : list statement :=
  match s with
  | Ssequence (Ssequence _ (Sifthenelse (Etempvar id _) _ _ as e)) Sbreak =>
      if Pos.eqb id _t'3 then [Ssequence e Sbreak] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_handle_end p ++ find_handle_end q
  | _ => []
  end.

Theorem handle_end_generated : find_handle_end (fn_body f_config_read) = [Ssequence handle_end Sbreak].
Proof. reflexivity. Qed.

Section Diagnostics.
Context (diagnostics_at : val -> list DiagnosticAttempt -> mpred).

(* The attempted diagnostic may succeed or fail. The C parser ignores the
   write result and neither diagnostic changes its input stream. *)
Definition perror_read_spec := DECLARE _perror
  WITH gv : globals, f : val, past : list DiagnosticAttempt, ep : val, old : int
  PRE [ uchar_ptr ] PROP () PARAMS (gv ___stringlit_18)
    SEP (diagnostic_literal gv ___stringlit_18 read_label; diagnostics_at f past;
         ConfigNumber.errno_at ep old)
  POST [ tvoid ] EX e : int, PROP () RETURN ()
    SEP (diagnostic_literal gv ___stringlit_18 read_label; diagnostics_at f (past ++ [ReadDiagnostic old]);
         ConfigNumber.errno_at ep e).

Definition fprintf_missing_spec := DECLARE _fprintf
  (NDmk_funspec ([tptr t_file; uchar_ptr], tint) fprintf_cc
    (globals * val * list DiagnosticAttempt * val * int)%type
    (fun '(gv, f, past, ep, old) =>
      (PROP () PARAMS (f; gv ___stringlit_17)
       SEP (diagnostic_literal gv ___stringlit_17 missing_text;
            diagnostics_at f past; ConfigNumber.errno_at ep old))%argsassert)
    (fun '(gv, f, past, ep, _) =>
      (EX ret : int, EX e : int, PROP () RETURN (Vint ret)
       SEP (diagnostic_literal gv ___stringlit_17 missing_text;
            diagnostics_at f (past ++ [MissingConfigDiagnostic]); ConfigNumber.errno_at ep e))%assert)).

Local Ltac impossible_read_branch :=
  first [discriminate | match goal with H : ?x <> ?x |- _ => exfalso; apply H; reflexivity end].

Definition end_context := func_tycontext f_config_read ConfigWords.Vprog [perror_read_spec; fprintf_missing_spec] nil.

Theorem config_read_finishes_read {Espec : OracleKind} gv f past ep old state configured count :
  let why := finish_read state configured count in
  let resources e log := stderr_cell gv f :: diagnostics_at f log :: ConfigNumber.errno_at ep e :: end_literals gv in
  semax end_context
    (PROP (0 <= count <= 6; isptr f)
     LOCAL (temp _t'3 (Val.of_bool (bad_read state)); temp _has_config (Val.of_bool configured);
            temp _count (size_word count); temp _error nullval; temp _result (Vint Int.mone); gvars gv)
     (SEPx (resources old past)))
    (hd Sskip (find_handle_end (fn_body f_config_read)))
    {| RA_normal := VST.msl.seplog.FF;
       RA_break := EX e : int, PROP () LOCAL (temp _error (end_error gv why); temp _result (end_result why))
                   (SEPx (resources e (past ++ end_attempt why old)));
       RA_continue := VST.msl.seplog.FF; RA_return := fun _ => VST.msl.seplog.FF |}.
Proof.
  cbn zeta. rewrite handle_end_generated. cbn [hd].
  unfold end_context, handle_end, end_literals, stderr_cell, uchar_ptr, t_file, size_word.
  simplify_func_tycontext. abbreviate_semax. Intros.
  forward_seq (EX e : int, PROP ()
     LOCAL (temp _error (end_error gv (finish_read state configured count));
            temp _result (end_result (finish_read state configured count)))
     SEP (stderr_cell gv f; diagnostics_at f (past ++ end_attempt (finish_read state configured count) old);
          ConfigNumber.errno_at ep e; diagnostic_literal gv ___stringlit_18 read_label;
          diagnostic_literal gv ___stringlit_17 missing_text; diagnostic_literal gv ___stringlit_16 partial_record)).
  - unfold stderr_cell, t_file.
    destruct (bad_read state) eqn:Bad.
    + forward_if.
      * forward_call (gv, f, past, ep, old). Intros e.
        Exists e. unfold finish_read. rewrite Bad. entailer!.
      * impossible_read_branch.
    + forward_if.
      * impossible_read_branch.
      * destruct configured; forward_if; try impossible_read_branch.
        -- forward_if.
           ++ forward. Exists old. unfold finish_read. rewrite Bad.
              assert (Z.eqb count 0 = false) as Count.
              { apply Z.eqb_neq. intro Zero. subst count. congruence. }
              cbn [negb end_attempt]. rewrite Count, app_nil_r. entailer!.
           ++ forward. Exists old. unfold finish_read. rewrite Bad.
              assert (count = 0) as ->.
              { match goal with Eq : Int64.repr count = _ |- _ =>
                 change (Int64.repr count = Int64.repr 0) in Eq;
                 apply (f_equal Int64.unsigned) in Eq;
                 rewrite !Int64.unsigned_repr in Eq by rep_lia; exact Eq
                end. }
              cbn [negb Z.eqb end_attempt]. rewrite app_nil_r. entailer!.
        -- unfold diagnostic_literal. forward.
           forward_call (gv, f, past, ep, old). Intros replies. destruct replies as [ret e]. cbn [fst snd] in *.
           Exists e. unfold finish_read. rewrite Bad. entailer!.
  - Intros e. forward. Exists e. unfold stderr_cell, t_file. entailer!.
Qed.

End Diagnostics.

Theorem successful_read_end s after status configured count :
  getline_effect s None after status ->
  end_result (finish_read after configured count) = Vint Int.zero <->
    unread s = [] /\ status = CleanRead /\ configured = true /\ count = 0.
Proof.
  intro Read. unfold finish_read, bad_read.
  pose proof (getline_only_clean_eof _ _ _ Read) as Clean.
  destruct (at_eof after), (has_error after), configured; cbn [negb orb] in *;
    try (split; [discriminate | intros (Empty & Status & _); specialize (proj2 Clean (conj Empty Status)); intuition discriminate]);
    try (split; [discriminate | intuition discriminate]).
  destruct (Z.eqb count 0) eqn:Count.
  - apply Z.eqb_eq in Count. pose proof (proj1 Clean ltac:(auto)); cbn [end_result]. intuition.
  - apply Z.eqb_neq in Count. cbn [end_result]. split; [discriminate | intuition].
Qed.
