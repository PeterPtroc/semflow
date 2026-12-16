From Coq Require Import Lia List ZArith Strings.String Numbers.DecimalString.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Clightdefs Ctypes Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require ConfigLibc ConfigWords TraceClight.
Import ListNotations.
Local Open Scope Z_scope.
Local Close Scope string_scope.

Definition snprintf_cc := {| cc_vararg := Some 3; cc_unproto := false; cc_structret := false |}.
Definition snprintf_fn : Clight.fundef := External
  (EF_external "snprintf"%string (mksignature [AST.Xptr; AST.Xlong; AST.Xptr] AST.Xint snprintf_cc))
  [tptr tuchar; tulong; tptr tuchar] tint snprintf_cc.
Definition strlen_fn : Clight.fundef := External
  (EF_external "strlen"%string (mksignature [AST.Xptr] AST.Xlong cc_default)) [tptr tuchar] tulong cc_default.

Theorem generated_format_declarations :
  PTree.get TraceClight._snprintf (prog_defmap TraceClight.prog) = Some (Gfun snprintf_fn) /\
  PTree.get TraceClight._strlen (prog_defmap TraceClight.prog) = Some (Gfun strlen_fn).
Proof. vm_compute. split; reflexivity. Qed.

Definition number z := ConfigWords.bytes (NilZero.string_of_int (Z.to_int z)).
Definition comma := Byte.repr 44.
Definition lf := Byte.repr 10.
Definition dash := Byte.repr 45.
Definition prefix_format := ConfigWords.bytes "%u,%s,%s,%jd,"%string.
Definition counts_format := ConfigWords.bytes ",%c,%u,%u,-"%string ++ [lf].
Definition value_format := ConfigWords.bytes ",%c,-,-,%d"%string ++ [lf].
Definition request_format := ConfigWords.bytes ",%c,-,-,-"%string ++ [lf].
Definition prefix seq event actor pid :=
  number seq ++ [comma] ++ event ++ [comma] ++ actor ++ [comma] ++ number pid ++ [comma].
Definition suffix kind a b value := [comma;Byte.repr kind;comma] ++ a ++ [comma] ++ b ++ [comma] ++ value ++ [lf].

(* Each conversion uses the actual promoted variadic operands and the
   NUL-terminated format and %s strings in the calling process's memory. *)
Inductive render m fmt : list val -> list byte -> Prop :=
| RenderPrefix seq event actor pid name who :
    ConfigLibc.dry_cstring m fmt prefix_format -> ConfigLibc.dry_cstring m event name ->
    ConfigLibc.dry_cstring m actor who -> render m fmt [Vint seq; event; actor; Vlong pid]
      (prefix (Int.unsigned seq) name who (Int64.signed pid))
| RenderCounts kind a b : ConfigLibc.dry_cstring m fmt counts_format ->
    render m fmt [Vint kind; Vint a; Vint b]
      (suffix (Int.unsigned kind) (number (Int.unsigned a)) (number (Int.unsigned b)) [dash])
| RenderValue kind value : ConfigLibc.dry_cstring m fmt value_format ->
    render m fmt [Vint kind; Vint value] (suffix (Int.unsigned kind) [dash] [dash] (number (Int.signed value)))
| RenderRequest kind : ConfigLibc.dry_cstring m fmt request_format ->
    render m fmt [Vint kind] (suffix (Int.unsigned kind) [dash] [dash] [dash]).

Lemma render_unique m fmt args x y : render m fmt args x -> render m fmt args y -> x = y.
Proof.
  intros X Y. destruct X; inversion Y; subst; try reflexivity.
  f_equal; eapply ConfigLibc.dry_cstring_unique; eassumption.
Qed.

(* The destination sizes in trace.c are positive. Account for truncation
   before storing, but return the length before truncation, excluding NUL. *)
Definition stored_text size out := ConfigLibc.terminated_bytes (firstn (Z.to_nat (Int64.unsigned size - 1)) out).
Inductive format_reply : Clight.state -> Clight.state -> Prop :=
| Snprintf b ofs size fmt args k m out after :
    0 < Int64.unsigned size -> render m fmt args out -> Zlength out <= Int.max_signed ->
    Mem.storebytes m b (Ptrofs.unsigned ofs) (stored_text size out) = Some after ->
    format_reply (Callstate snprintf_fn (Vptr b ofs :: Vlong size :: fmt :: args) k m)
      (Returnstate (Vint (Int.repr (Zlength out))) k after)
| Strlen p k m xs : ConfigLibc.dry_cstring m p xs ->
    format_reply (Callstate strlen_fn [p] k m) (Returnstate (Vlong (Int64.repr (Zlength xs))) k m).

Theorem format_reply_unique st a b : format_reply st a -> format_reply st b -> a = b.
Proof.
  intros X Y. destruct X as [block ofs size fmt args k m out after Pos Print Fit Store|p k m xs Read]; inversion Y; subst.
  - match goal with Other : render m fmt args ?y |- _ =>
      assert (y = out) as -> by (eapply render_unique; [exact Other|exact Print]) end. congruence.
  - f_equal. do 3 f_equal. eapply ConfigLibc.dry_cstring_unique; eassumption.
Qed.

Lemma stored_text_complete size out : Zlength out < Int64.unsigned size ->
  stored_text size out = ConfigLibc.terminated_bytes out.
Proof.
  unfold stored_text. rewrite Zlength_correct. intro Bound. rewrite firstn_all2; [reflexivity|lia].
Qed.
