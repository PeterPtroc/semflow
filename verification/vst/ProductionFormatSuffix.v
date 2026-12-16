From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessReadOnly ProductionCsvRecord ProductionFormat ProductionFormatBranch
  ProductionFormatLiterals ProductionFormatPrefix ProductionFormatStore ProductionRecordImage ProductionTraceStorage
  TraceCall TraceClight TraceFormatEntry TraceRecordProof.
From SemFlow Require ClightLocal ProductionMainSignal ProgramLink TraceRecordWrite TraceRowsCall.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Definition suffix_id code := if counts_case code then ___stringlit_11 else if value_case code then ___stringlit_10 else ___stringlit_9.
Definition suffix_args code kind x y result := vint kind :: (if counts_case code then [vint x;vint y] else
  if value_case code then [Vint result] else []).
Definition suffix_cont caller ve regs ret := Kcall (Some ret) fn ve regs
  (Kseq (Sset _m (Etempvar ret tint)) (Kseq after_suffix caller)).
Definition suffix_stmt ret fmt size args :=
  Scall (Some ret) (Evar (trace_rename _snprintf) (Tfunction print_types tint snprintf_cc))
    (field_expr _text __1595 _suffix (tarray tuchar 48) :: Esizeof (tarray tuchar 48) tulong ::
      Evar (trace_rename fmt) (tarray tuchar size) :: args).
Definition promoted args := map (fun x => default_argument_conversion (typeof x)) args.
Local Lemma suffix_invoke p ep root proc w u v s te m caller text row ret fmt size args vals fmtbytes :
  ProgramLink.linked = Some p -> trace_image p ep m -> te ! _text = Some (Vptr text (Ptrofs.repr (144*row))) ->
  In (fmt,fmtbytes) format_texts -> (format_env u v s) ! (trace_rename fmt) = None -> args <> [] ->
  @Clight.eval_exprlist (globalenv p) (format_env u v s) te m args (promoted args) vals ->
  readonly_c_steps (globalenv p) root proc w
    (State fn (suffix_stmt ret fmt size args) (Kseq (Sset _m (Etempvar ret tint)) (Kseq after_suffix caller))
      (format_env u v s) te m)
    (print_call text (144*row+96) 48 (literal_ptr p fmt) vals (suffix_cont caller (format_env u v s) te ret) m).
Proof.
  intros Link Image Text Listed Local Nonempty Args.
  pose proof format_symbols as Symbols. rewrite Link in Symbols. destruct Symbols as (Print & _ & _ & Suffix & _).
  destruct (trace_literal p ep m fmt fmtbytes Link Image Listed) as (Fmt & _).
  destruct (ProductionMainSignal.linked_function_value p (format_env u v s) te m (trace_rename _snprintf)
    print_types tint snprintf_cc _ eq_refl Print) as (f & Expr & Find).
  eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl]. split; [reflexivity|].
  eapply ReduceVararg with (ptr := Vptr f Ptrofs.zero) (fixed := print_types) (rty := tint) (cc := snprintf_cc);
    [reflexivity|reflexivity|destruct args; [contradiction|cbn;lia]|exact Expr|exact Find|].
  eapply eval_Econs with (v1 := Vptr text (Ptrofs.repr (144*row+96)));
    [eapply array_field; [exact Suffix|exact Text]|reflexivity|].
  eapply eval_Econs with (v1 := Vlong (Int64.repr 48)); [constructor|reflexivity|].
  eapply eval_Econs with (v1 := literal_ptr p fmt); [eapply format_global; [exact Local|exact Fmt|reflexivity]|reflexivity|exact Args].
Qed.

Local Ltac load_record layout range rec offset chunk load :=
  eapply record_get with (z := offset) (ch := chunk); [exact layout|cbn [TraceRecordWrite.trace_members In];tauto|
    repeat rewrite PTree.gso by discriminate;exact rec|exact range|lia|reflexivity|exact load].
Local Ltac get_arg val0 := eapply eval_Econs with (v1 := val0);
  [try (eapply eval_Ecast with (v1 := val0); [|reflexivity]); apply eval_Etempvar;
   repeat first [apply PTree.gss | rewrite PTree.gso by discriminate]|reflexivity|].
Local Ltac preserve := repeat (apply scratch_set; [repeat split; discriminate|]); assumption.

Theorem linked_suffix_call p root proc w ep caller b r text row parts u v s m a id pid code result kind x y te pre :
  ProgramLink.linked = Some p -> trace_image p ep m -> 0 <= r < trace_cap -> 0 <= code <= 5 ->
  image_at m b r a id pid code result kind x y -> row_regs te b r text row parts ->
  exists regs ret, suffix_regs regs b r text row parts (vint (Zlength pre)) /\ scratch ret /\
    readonly_c_steps (globalenv p) root proc w
      (print_done pre (prefix_cont caller (format_env u v s) te) m)
      (print_call text (144*row+96) 48 (literal_ptr p (suffix_id code)) (suffix_args code kind x y result)
        (suffix_cont caller (format_env u v s) regs ret) m).
Proof.
  intros Link Image Range Bound (_ & _ & _ & Event & Value & Kind & Na & Nb) Reg.
  pose proof TraceRecordWrite.linked_layout as Layout. rewrite Link in Layout.
  destruct (linked_suffix_branch p root proc w (format_env u v s) te m caller b r text row parts code pre Link Reg Range Bound Event)
    as (mid & Mid & Path). pose proof Mid as [[Rec [Text _]] _].
  unfold selected_suffix in Path. unfold suffix_args,suffix_id. destruct (counts_case code).
  - exists (PTree.set _t'21 (vint y) (PTree.set _t'20 (vint x) (PTree.set _t'19 (vint kind) mid))),_t'2.
    split; [preserve|]. split; [repeat split;discriminate|]. eapply readonly_then; [exact Path|].
    fmt_seq. fmt_seq. fmt_set (vint kind); [load_record Layout Range Rec 28 Mint8unsigned Kind|]. fmt_skip.
    fmt_seq. fmt_set (vint x); [load_record Layout Range Rec 29 Mint8unsigned Na|]. fmt_skip.
    fmt_seq. fmt_set (vint y); [load_record Layout Range Rec 30 Mint8unsigned Nb|]. fmt_skip.
    eapply (suffix_invoke p ep root proc w u v s _ m caller text row _t'2 ___stringlit_11 13
      [Etempvar _t'19 tuchar; Ecast (Etempvar _t'20 tuchar) tuint; Ecast (Etempvar _t'21 tuchar) tuint] _ counts_format);
      [exact Link|exact Image|repeat rewrite PTree.gso by discriminate; exact Text|do 4 right;left;reflexivity|reflexivity|discriminate|].
    get_arg (vint kind). get_arg (vint x). get_arg (vint y). constructor.
  - destruct (value_case code).
    + exists (PTree.set _t'16 (Vint result) (PTree.set _t'15 (vint kind) mid)),_t'3.
      split; [preserve|]. split; [repeat split;discriminate|]. eapply readonly_then; [exact Path|].
      fmt_seq. fmt_seq. fmt_set (vint kind); [load_record Layout Range Rec 28 Mint8unsigned Kind|]. fmt_skip.
      fmt_seq. fmt_set (Vint result); [load_record Layout Range Rec 24 Mint32 Value|]. fmt_skip.
      eapply (suffix_invoke p ep root proc w u v s _ m caller text row _t'3 ___stringlit_10 12
        [Etempvar _t'15 tuchar; Etempvar _t'16 tint] _ value_format);
        [exact Link|exact Image|repeat rewrite PTree.gso by discriminate;exact Text|do 3 right;left;reflexivity|reflexivity|discriminate|].
      get_arg (vint kind). get_arg (Vint result). constructor.
    + exists (PTree.set _t'14 (vint kind) mid),_t'4.
      split; [preserve|]. split; [repeat split;discriminate|]. eapply readonly_then; [exact Path|].
      fmt_seq. fmt_seq. fmt_set (vint kind); [load_record Layout Range Rec 28 Mint8unsigned Kind|]. fmt_skip.
      eapply (suffix_invoke p ep root proc w u v s _ m caller text row _t'4 ___stringlit_9 11
        [Etempvar _t'14 tuchar] _ request_format);
        [exact Link|exact Image|repeat rewrite PTree.gso by discriminate;exact Text|do 2 right;left;reflexivity|reflexivity|discriminate|].
      get_arg (vint kind). constructor.
  Unshelve. all: reflexivity.
Qed.
