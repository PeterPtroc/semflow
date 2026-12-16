From Coq Require Import Lia Relation_Operators Operators_Properties Strings.String.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore TraceClight TraceWriteAll TraceWriteHeaderCall.
From SemFlow Require ClightLocal ProcessLinuxFile ProgramLink.

Local Definition loop_stmt := match fn_body write_all_func with Ssequence loop _ => loop | _ => Sskip end.
Local Definition loop_body := match loop_stmt with Sloop body _ => body | _ => Sskip end.
Local Definition after_loop := match fn_body write_all_func with Ssequence _ finish => finish | _ => Sskip end.
Local Definition after_write_pair := match loop_body with
  | Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Local Definition save_write_count := Sset _n (Etempvar _t'1 tlong).
Local Definition loop_cont caller := Kseq after_loop caller.
Definition write_all_regs fd parts count := PTree.set _count (Vint count)
  (PTree.set _parts parts (PTree.set _fd (Vint fd) (create_undef_temps (fn_temps write_all_func)))).
Definition at_write_all caller fd parts count m := Callstate (Ctypes.Internal write_all_func) [Vint fd; parts; Vint count] caller m.
Definition at_write_all_test caller regs m := State write_all_func loop_stmt (loop_cont caller) empty_env regs m.

Local Definition writev_types := [tint; tptr t_iovec; tint].
Definition writev_signature := AST.mksignature [AST.Xint; AST.Xptr; AST.Xint] AST.Xlong cc_default.
Definition writev_cont caller regs :=
  Kcall (Some _t'1) write_all_func empty_env regs
    (Kseq save_write_count (Kseq after_write_pair (Kloop1 loop_body Sskip (loop_cont caller)))).
Definition at_write_all_writev caller regs fd parts count m :=
  syscall "writev" writev_signature writev_types tlong cc_default [Vint fd; parts; Vint count]
    (writev_cont caller regs) m.

Local Lemma linked_writev_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) _writev = Some block /\
    Genv.find_funct_ptr (globalenv program) block =
      Some (Ctypes.External (AST.EF_external "writev" writev_signature) writev_types tlong cc_default)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Theorem linked_write_all_enters_loop ge caller fd parts count m :
  ProcessLinuxFile.unchanged_c_steps ge (at_write_all caller fd parts count m)
    (at_write_all_test caller (write_all_regs fd parts count) m).
Proof.
  unfold at_write_all, at_write_all_test, loop_cont.
  assert (Entry : function_entry2 ge write_all_func [Vint fd; parts; Vint count] m
    empty_env (write_all_regs fd parts count) m).
  { apply function_entry2_intro.
    - apply list_norepet_nil.
    - vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    - unfold list_disjoint. vm_compute. intros x y X Y ->. intuition congruence.
    - apply alloc_variables_nil.
    - reflexivity. }
  control ltac:(exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Entry)).
  seq. apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_write_all_loop_calls_writev program caller regs fd parts count m :
  ProgramLink.linked = Some program -> 1 <= Int.signed count <= 1024 -> isptr parts ->
  regs ! _fd = Some (Vint fd) -> regs ! _parts = Some parts -> regs ! _count = Some (Vint count) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (at_write_all_test caller regs m)
    (at_write_all_writev caller regs fd parts count m).
Proof.
  intros Linked Positive Pointer Fd Parts Count.
  assert (Diff : Int.eq count Int.zero = false).
  { apply Int.eq_false. intro Zero. rewrite Zero, Int.signed_zero in Positive. lia. }
  pose proof linked_writev_symbol as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Position & Function).
  unfold at_write_all_test. control ltac:(apply ClightLocal.step_loop). seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint count) (v2 := Vint Int.zero);
     [now apply eval_Etempvar | constructor
     | change (Some (Val.of_bool (negb (Int.eq count Int.zero))) = Some (Vint Int.one)); now rewrite Diff]
    | reflexivity]). skip. do 2 seq.
  unfold at_write_all_writev, syscall.
  eapply Relation_Operators.rt1n_trans; [split | apply Relation_Operators.rt1n_refl].
  - eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := writev_types) (tyres := tlong) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; [reflexivity | exact Position] | apply deref_loc_reference; reflexivity].
    + unfold writev_types. eapply eval_Econs with (v1 := Vint fd);
        [now apply eval_Etempvar | reflexivity |].
      eapply eval_Econs with (v1 := parts).
      * now apply eval_Etempvar.
      * destruct parts; try contradiction; reflexivity.
      * eapply eval_Econs with (v1 := Vint count); [now apply eval_Etempvar | reflexivity | constructor].
    + exact Function.
    + reflexivity.
  - reflexivity.
Qed.

Theorem linked_write_all_exhausted_returns_success ge caller regs m :
  is_call_cont caller -> regs ! _count = Some (Vint Int.zero) ->
  ProcessLinuxFile.unchanged_c_steps ge (at_write_all_test caller regs m)
    (Returnstate (Vint Int.zero) caller m).
Proof.
  intros Caller Count.
  assert (Call : call_cont caller = caller) by (destruct caller; try contradiction; reflexivity).
  unfold at_write_all_test. control ltac:(apply ClightLocal.step_loop). seq.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.zero);
     [now apply eval_Etempvar | constructor | reflexivity] | reflexivity]).
  control ltac:(apply ClightLocal.step_break_seq).
  control ltac:(apply ClightLocal.step_break_loop1). skip.
  eapply Relation_Operators.rt1n_trans; [split | apply Relation_Operators.rt1n_refl].
  - replace (Returnstate (Vint Int.zero) caller m) with (Returnstate (Vint Int.zero) (call_cont caller) m) by now rewrite Call.
    eapply ClightLocal.step_return_1 with (v := Vint Int.zero); [constructor | reflexivity | reflexivity].
  - reflexivity.
Qed.
