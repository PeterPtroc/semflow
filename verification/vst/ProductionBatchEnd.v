From Coq Require Import Lia Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessLinuxFile ProductionBatchControl TraceClight TraceRecordProof TraceRowsCall TraceRowsEntry
  TraceWriteHeaderCall TraceWriteHeaderEntry WriteAllEntry.
From SemFlow Require ClightLocal MainCleanupTrace ProgramLink.
Local Open Scope Z_scope.
Local Notation fn := MainCleanupTrace.trace_write_func.
Definition after_batch k := Kloop1 TraceRowsCall.rows_stmt Sskip (Kseq TraceRowsEntry.rows_tail k).
Definition stop_regs te := PTree.set _t'3 Vfalse te.
Definition batch_check := match TraceRowsCall.batch_tail with Ssequence _ t => t | _ => Sskip end.
Definition batch_return k ve te := Kcall (Some _t'5) fn ve (stop_regs te) (Kseq batch_check (after_batch k)).
Definition batch_end k ve te m := State fn TraceRowsCall.batch_tail (after_batch k) ve (stop_regs te) m.
Lemma count_end ge ve te m n : te ! _index = Some (vint n) -> te ! _count = Some (vint n) ->
  @Clight.eval_expr ge ve te m (Ebinop Olt (Etempvar _index tuint) (Etempvar _count tuint) tint) Vfalse.
Proof.
  intros Index Count. eapply eval_Ebinop with (v1 := vint n) (v2 := vint n);[now apply eval_Etempvar|now apply eval_Etempvar|].
  change (Some (Val.of_bool (Int.ltu (Int.repr n) (Int.repr n))) = Some Vfalse). unfold Int.ltu. destruct zlt;[lia|reflexivity].
Qed.
Lemma stop_batch ge k ve te m b fd n r row : inner_regs te b fd n r row -> 0 <= row <= 32 -> row = 32 \/ r = n ->
  unchanged_c_steps ge (at_trace_batch_test k ve te m) (batch_end k ve te m).
Proof.
  intros [(B & F & N & R) Rows] Row Stop. unfold at_trace_batch_test.
  batch_control ltac:(apply ClightLocal.step_loop). do 2 batch_seq.
  destruct (Z.eq_dec row 32) as [->|Ne].
  1: batch_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
      [eapply eval_Ebinop with (v1 := vint 32) (v2 := vint 32);[now apply eval_Etempvar|constructor|reflexivity]|reflexivity]).
  1: batch_control ltac:(eapply ClightLocal.step_set with (v := Vfalse);constructor).
  2: assert (Eq : r = n) by lia. 2: subst r.
  2: batch_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
      [eapply eval_Ebinop with (v1 := vint row) (v2 := vint 32);[now apply eval_Etempvar|constructor|
       change (Some (Val.of_bool (Int.lt (Int.repr row) (Int.repr 32))) = Some Vtrue);
       unfold Int.lt;rewrite !Int.signed_repr by rep_lia;destruct zlt;[reflexivity|lia]]|reflexivity]).
  2: batch_control ltac:(eapply ClightLocal.step_set with (v := Vfalse);eapply eval_Ecast with (v1 := Vfalse);
      [eapply count_end;[exact R|exact N]|reflexivity]).
  all: batch_skip;batch_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [apply eval_Etempvar,PTree.gss|reflexivity]);batch_control ltac:(apply ClightLocal.step_break_seq);
    batch_control ltac:(apply ClightLocal.step_break_loop1);batch_skip;apply Relation_Operators.rt1n_refl.
Qed.
Lemma batch_write_call p k head te m b fd n r row text table : ProgramLink.linked = Some p ->
  inner_regs te b fd n r row -> 0 <= row <= 32 -> let ve := trace_write_env head text table in
  unchanged_c_steps (globalenv p) (batch_end k ve te m)
    (at_write_all (batch_return k ve te) fd (Vptr table Ptrofs.zero) (Int.repr (3*row)) m).
Proof.
  intros Link [(B & F & N & R) Rows] Row ve.
  pose proof TraceWriteHeaderCall.linked_write_all_symbol as Symbols. rewrite Link in Symbols.
  destruct Symbols as (a & Position & Function). unfold batch_end. batch_seq.
  unfold at_write_all,batch_return. eapply Relation_Operators.rt1n_trans; [split | apply Relation_Operators.rt1n_refl].
  - eapply ClightLocal.step_call with (vf := Vptr a Ptrofs.zero)
      (tyargs := TraceWriteHeaderCall.write_all_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := a) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; [reflexivity|exact Position]|apply deref_loc_reference;reflexivity].
    + unfold TraceWriteHeaderCall.write_all_types. eapply eval_Econs with (v1 := Vint fd);
        [apply eval_Etempvar;unfold stop_regs;rewrite PTree.gso by discriminate;exact F|reflexivity|].
      eapply eval_Econs with (v1 := Vptr table Ptrofs.zero).
      * eapply eval_Elvalue with (loc := table) (ofs := Ptrofs.zero) (bf := Full);
          [apply eval_Evar_local;reflexivity|apply deref_loc_reference;reflexivity].
      * reflexivity.
      * eapply eval_Econs with (v1 := vint (3*row));[|reflexivity|constructor].
        eapply eval_Ebinop with (v1 := vint 3) (v2 := vint row);[constructor|apply eval_Etempvar;unfold stop_regs;
          rewrite PTree.gso by discriminate;exact Rows|].
        change (Some (Vint (Int.mul (Int.repr 3) (Int.repr row))) = Some (vint (3*row))).
        unfold Int.mul. rewrite (Int.unsigned_repr row) by rep_lia. reflexivity.
    + exact Function.
    + reflexivity.
  - reflexivity.
Qed.
Lemma batch_written ge k ve te m b fd n r row : inner_regs te b fd n r row ->
  exists regs, outer_regs regs b fd n r /\ unchanged_c_steps ge (Returnstate (Vint Int.zero) (batch_return k ve te) m)
    (at_outer k ve regs m).
Proof.
  intros [(B & F & N & R) Rows]. exists (PTree.set _t'5 (Vint Int.zero) (stop_regs te)). split;[unfold stop_regs;batch_solve|].
  unfold batch_return,batch_check,after_batch. batch_success. batch_back. apply Relation_Operators.rt1n_refl.
Qed.
Lemma outer_done ge k ve te m b fd n : outer_regs te b fd n n ->
  unchanged_c_steps ge (at_outer k ve te m) (State fn (Sreturn (Some (Econst_int Int.zero tint))) k ve te m).
Proof.
  intros (B & F & N & R). unfold at_outer. batch_control ltac:(apply ClightLocal.step_loop). batch_seq.
  batch_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply count_end;[exact R|exact N]|reflexivity]). batch_control ltac:(apply ClightLocal.step_break_seq).
  batch_control ltac:(apply ClightLocal.step_break_loop1). batch_skip. apply Relation_Operators.rt1n_refl.
Qed.
