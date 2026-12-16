From Coq Require Import Lia Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessLinuxFile TraceClight TraceRecordProof TraceRowsCall TraceRowsEntry TraceWriteHeaderEntry.
From SemFlow Require ClightLocal MainCleanupTrace ProgramLink.
Local Open Scope Z_scope.
Local Notation fn := MainCleanupTrace.trace_write_func.
Definition outer_regs (te : temp_env) b fd n r := te ! _shared = Some (Vptr b Ptrofs.zero) /\
  te ! _fd = Some (Vint fd) /\ te ! _count = Some (vint n) /\ te ! _index = Some (vint r).
Definition inner_regs te b fd n r row := outer_regs te b fd n r /\ te ! _rows = Some (vint row).
Definition at_outer k ve te m := State fn TraceRowsEntry.rows_loop (Kseq TraceRowsEntry.rows_tail k) ve te m.
Definition next_regs te r row := PTree.set _rows (vint (row+1)) (PTree.set _index (vint (r+1))
  (PTree.set _t'4 (Vint Int.zero) (TraceRowsCall.batch_regs te))).
Ltac batch_control step := eapply Relation_Operators.rt1n_trans; [split;[step|reflexivity]|].
Ltac batch_seq := batch_control ltac:(apply ClightLocal.step_seq).
Ltac batch_skip := batch_control ltac:(apply ClightLocal.step_skip_seq).
Ltac batch_back := batch_control ltac:(apply ClightLocal.step_skip_or_continue_loop1;left;reflexivity);
  batch_control ltac:(apply ClightLocal.step_skip_loop2).
Ltac batch_success := batch_control ltac:(apply ClightLocal.step_returnstate);batch_skip;
  batch_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
       [apply eval_Etempvar,PTree.gss|eapply eval_Eunop;[constructor|reflexivity]|reflexivity]|reflexivity]).
Ltac batch_solve := repeat split;repeat first [apply PTree.gss|rewrite PTree.gso by discriminate];assumption.
Lemma first_outer b fd n : outer_regs (trace_rows_regs b fd n 0) b fd n 0.
Proof. unfold trace_rows_regs,trace_write_regs. batch_solve. Qed.
Lemma enter_batch ge k ve te m b fd n r : outer_regs te b fd n r -> 0 <= r < n -> n <= Int.max_unsigned ->
  exists regs, inner_regs regs b fd n r 0 /\ unchanged_c_steps ge (at_outer k ve te m) (at_trace_batch_test k ve regs m).
Proof.
  intros (B & F & N & R) Range Limit. exists (PTree.set _rows (Vint Int.zero) te). split;[batch_solve|].
  unfold at_outer. batch_control ltac:(apply ClightLocal.step_loop). batch_seq.
  batch_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply TraceRowsCall.eval_uint_lt;[exact R|exact N|exact Range|exact Limit]|reflexivity]).
  batch_skip. batch_seq. batch_control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);constructor).
  batch_skip. batch_seq. apply Relation_Operators.rt1n_refl.
Qed.
Lemma enter_row p k head te m b fd n r text table row : ProgramLink.linked = Some p ->
  inner_regs te b fd n r row -> 0 <= r < n -> n <= Int.max_unsigned -> 0 <= row < 32 ->
  let ve := trace_write_env head text table in unchanged_c_steps (globalenv p) (at_trace_batch_test k ve te m)
    (at_format_row k ve te b r text table row m).
Proof.
  intros Link [(B & F & N & R) Rows] Range Limit Row ve.
  exact (linked_trace_batch_calls_format_row p k ve te m b r n text table row Link Range Limit Row B R N Rows eq_refl eq_refl eq_refl).
Qed.
Lemma increment_batch ge k ve te m b fd n r row : inner_regs te b fd n r row -> 0 <= r < n -> n <= Int.max_unsigned ->
  0 <= row < 32 -> inner_regs (next_regs te r row) b fd n (r+1) (row+1) /\
  unchanged_c_steps ge (Returnstate (Vint Int.zero) (format_row_cont k ve te) m)
    (at_trace_batch_test k ve (next_regs te r row) m).
Proof.
  intros [(B & F & N & R) Rows] Range Limit Row. split;[unfold next_regs,TraceRowsCall.batch_regs;batch_solve|].
  unfold format_row_cont,TraceRowsCall.format_cont,TraceRowsCall.batch_regs. batch_success. batch_skip. batch_seq.
  batch_control ltac:(eapply ClightLocal.step_set with (v := vint (r+1));
    eapply eval_Ebinop with (v1 := vint r) (v2 := Vint Int.one);
      [apply eval_Etempvar;unfold set_opttemp;do 2 rewrite PTree.gso by discriminate;exact R|constructor|
       change (Some (Vint (Int.add (Int.repr r) Int.one)) = Some (vint (r+1)));unfold Int.add;rewrite Int.unsigned_repr by lia;reflexivity]).
  batch_skip. batch_control ltac:(eapply ClightLocal.step_set with (v := vint (row+1));
    eapply eval_Ebinop with (v1 := vint row) (v2 := Vint Int.one);
      [apply eval_Etempvar;unfold set_opttemp;do 3 rewrite PTree.gso by discriminate;exact Rows|constructor|
       change (Some (Vint (Int.add (Int.repr row) Int.one)) = Some (vint (row+1)));unfold Int.add;rewrite Int.unsigned_repr by rep_lia;reflexivity]).
  batch_back. apply Relation_Operators.rt1n_refl.
Qed.
