From Coq Require Import List ZArith Lia Strings.String.
From compcert Require Import AST Ctypes Clight Clightdefs Values Integers Memory Events Globalenvs Maps Cop.
From SemFlow Require Import ConfigClight ConfigReadStart ConfigGetline ConfigReadEOF ProcessCore.
From SemFlow Require ClightLocal.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Definition report_format := "input line %zu: %s" ++ String (Ascii.ascii_of_nat 10) EmptyString.
Definition report_format_type := tarray tuchar 20.
Definition report_fixed_types := [tptr t_file; uchar_ptr].
Definition report_target := Evar _fprintf (Tfunction report_fixed_types tint fprintf_cc).
Definition report_actual fmt :=
  [Etempvar _t'17 (tptr t_file); Evar fmt report_format_type;
   Etempvar _start_line tulong; Etempvar _error uchar_ptr].
Definition report_call fmt := Scall None report_target (report_actual fmt).
Definition report_guard := Ebinop One (Etempvar _error uchar_ptr)
  (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint.
Definition report_stderr := Sset _t'17 (Evar _stderr (tptr t_file)).
Definition report_statement_at fmt := Sifthenelse report_guard (Ssequence report_stderr (report_call fmt)) Sskip.
Definition report_statement := report_statement_at ___stringlit_23.

Fixpoint find_line_report (s : statement) : list statement :=
  match s with
  | Sifthenelse (Ebinop One (Etempvar err _) _ _)
      (Ssequence (Sset _ (Evar stream _)) (Scall _ (Evar fn _) _)) Sskip =>
      if andb (Pos.eqb err _error) (andb (Pos.eqb stream _stderr) (Pos.eqb fn _fprintf)) then [s] else []
  | Ssequence p q | Sifthenelse _ p q | Sloop p q => find_line_report p ++ find_line_report q
  | _ => []
  end.

Theorem line_report_generated : find_line_report (fn_body f_config_read) = [report_statement].
Proof. reflexivity. Qed.

Theorem line_report_format_generated : gvar_init v___stringlit_23 = literal_bytes report_format.
Proof. reflexivity. Qed.

Definition report_sig := mksignature [Xptr; Xptr] Xint fprintf_cc.
Definition report_external : Clight.fundef := External (EF_external "fprintf" report_sig) report_fixed_types tint fprintf_cc.

Theorem line_report_external_generated : PTree.get _fprintf (prog_defmap ConfigClight.prog) = Some (Gfun report_external).
Proof. vm_compute. reflexivity. Qed.

Local Lemma eval_global_reference (ge : genv) ve te m id t b :
  PTree.get id ve = None -> Genv.find_symbol ge id = Some b -> access_mode t = By_reference ->
  eval_expr ge ve te m (Evar id t) (Vptr b Ptrofs.zero).
Proof.
  intros Unshadowed Symbol Access. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_global.
  - now apply deref_loc_reference.
Qed.

Local Lemma report_null_operand ge ve te m :
  eval_expr ge ve te m (Ecast (Econst_int Int.zero tint) (tptr tvoid)) (Vptrofs Ptrofs.zero).
Proof. eapply eval_Ecast with (v1 := Vint Int.zero); constructor. Qed.

Theorem line_report_skips_empty_error ge f k ve te m :
  PTree.get _error te = Some (Vptrofs Ptrofs.zero) ->
  clight_internal_step ge (Clight.State f report_statement k ve te m) (Clight.State f Sskip k ve te m).
Proof.
  intro Empty. unfold clight_internal_step, report_statement.
  eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool false) (b := false); [|reflexivity].
  unfold report_guard. eapply eval_Ebinop with (v1 := Vptrofs Ptrofs.zero) (v2 := Vptrofs Ptrofs.zero).
  - now apply eval_Etempvar.
  - apply report_null_operand.
  - reflexivity.
Qed.

Theorem line_report_selects_diagnostic_at ge f k ve te m b ofs fmt :
  PTree.get _error te = Some (Vptr b ofs) ->
  Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true ->
  clight_internal_step ge (Clight.State f (report_statement_at fmt) k ve te m)
    (Clight.State f (Ssequence report_stderr (report_call fmt)) k ve te m).
Proof.
  intros Error Valid. unfold clight_internal_step, report_statement_at.
  eapply ClightLocal.step_ifthenelse with (v1 := Val.of_bool true) (b := true); [|reflexivity].
  unfold report_guard. eapply eval_Ebinop with (v1 := Vptr b ofs) (v2 := Vptrofs Ptrofs.zero).
  - now apply eval_Etempvar.
  - apply report_null_operand.
  - change (option_map Val.of_bool (if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs)
            then Some true else None) = Some (Val.of_bool true)).
    now rewrite Valid.
Qed.

Theorem line_report_selects_diagnostic ge f k ve te m b ofs :
  PTree.get _error te = Some (Vptr b ofs) ->
  Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true ->
  clight_internal_step ge (Clight.State f report_statement k ve te m)
    (Clight.State f (Ssequence report_stderr (report_call ___stringlit_23)) k ve te m).
Proof. exact (line_report_selects_diagnostic_at ge f k ve te m b ofs ___stringlit_23). Qed.

Theorem line_report_loads_stderr (ge : genv) f k ve te m stderr_block stream :
  PTree.get _stderr ve = None -> Genv.find_symbol ge _stderr = Some stderr_block ->
  Mem.loadv Mptr m (Vptr stderr_block Ptrofs.zero) = Some stream ->
  clight_internal_step ge (Clight.State f report_stderr k ve te m)
    (Clight.State f Sskip k ve (PTree.set _t'17 stream te) m).
Proof.
  intros Unshadowed Symbol Load. unfold clight_internal_step, report_stderr.
  apply ClightLocal.step_set. eapply eval_Elvalue with (loc := stderr_block) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_global.
  - eapply deref_loc_value; [reflexivity | exact Load].
Qed.

(* The format symbol is a parameter so the same argument proof also applies
   to the private format identifier after translation-unit scoping. *)
Theorem line_report_arguments (ge : genv) ve te m fmt fb sb so number eb eo :
  PTree.get fmt ve = None -> Genv.find_symbol ge fmt = Some fb ->
  PTree.get _t'17 te = Some (Vptr sb so) ->
  PTree.get _start_line te = Some (Vlong number) ->
  PTree.get _error te = Some (Vptr eb eo) ->
  eval_exprlist ge ve te m (report_actual fmt)
    (report_fixed_types ++ map (fun e => default_argument_conversion (typeof e)) (skipn 2 (report_actual fmt)))%list
    [Vptr sb so; Vptr fb Ptrofs.zero; Vlong number; Vptr eb eo].
Proof.
  intros Format Symbol Stderr Number Error.
  change (eval_exprlist ge ve te m (report_actual fmt) [tptr t_file; uchar_ptr; tulong; uchar_ptr]
    [Vptr sb so; Vptr fb Ptrofs.zero; Vlong number; Vptr eb eo]).
  unfold report_actual.
  eapply eval_Econs with (v1 := Vptr sb so); [now apply eval_Etempvar | reflexivity |].
  eapply eval_Econs with (v1 := Vptr fb Ptrofs.zero); [now apply eval_global_reference | reflexivity |].
  eapply eval_Econs with (v1 := Vlong number); [now apply eval_Etempvar | reflexivity |].
  eapply eval_Econs with (v1 := Vptr eb eo); [now apply eval_Etempvar | reflexivity | constructor].
Qed.

Theorem line_report_enters_external transition (ge : genv) pid p w f k ve te m fmt fb fn sb so number eb eo :
  PTree.get _fprintf ve = None -> Genv.find_symbol ge _fprintf = Some fn ->
  Genv.find_funct_ptr ge fn = Some report_external ->
  PTree.get fmt ve = None -> Genv.find_symbol ge fmt = Some fb ->
  PTree.get _t'17 te = Some (Vptr sb so) ->
  PTree.get _start_line te = Some (Vlong number) ->
  PTree.get _error te = Some (Vptr eb eo) ->
  reduce transition ge pid p w (Clight.State f (report_call fmt) k ve te m) CStep
    (Running (Callstate report_external
      [Vptr sb so; Vptr fb Ptrofs.zero; Vlong number; Vptr eb eo] (Kcall None f ve te k) m)) w.
Proof.
  intros Global Symbol ExternalDef Unshadowed Format Stderr Number Error.
  unfold report_call, report_external.
  eapply ReduceVararg with (ptr := Vptr fn Ptrofs.zero); try reflexivity.
  - cbn [report_fixed_types report_actual List.length]. lia.
  - unfold report_target. now apply eval_global_reference.
  - exact ExternalDef.
  - now apply line_report_arguments.
Qed.

Local Lemma eval_arguments_equal_length ge ve te m exprs ts vs :
  eval_exprlist ge ve te m exprs ts vs -> List.length exprs = List.length ts.
Proof. induction 1; cbn; congruence. Qed.

Theorem line_report_requires_variadic_rule ge f k ve te m fmt s' :
  ~ clight_internal_step ge (Clight.State f (report_call fmt) k ve te m) s'.
Proof.
  unfold clight_internal_step, report_call. intro Step.
  inversion Step; subst; try solve [intuition discriminate].
  match goal with
  | Classifies : classify_fun (typeof (report_target)) = _,
    Args : eval_exprlist _ _ _ _ (report_actual fmt) _ _ |- _ =>
      let Length := fresh "Length" in
      pose proof (eval_arguments_equal_length _ _ _ _ _ _ _ Args) as Length;
      cbn [report_target typeof classify_fun] in Classifies;
      inversion Classifies; subst;
      discriminate Length
  end.
Qed.
