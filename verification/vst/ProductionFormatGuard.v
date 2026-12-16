From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessReadOnly ProductionFormatBranch ProductionFormatPrefix ProductionFormatStore
  ProductionFormatSuffix TraceClight TraceRecordProof.
From SemFlow Require ClightLocal TraceRowsCall.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Definition vector_code := second_stmt after_suffix.
Definition vector_regs te b r text row parts n m := suffix_regs te b r text row parts (vint n) /\ te ! _m = Some (vint m).
Lemma length_cast ge ve te m t n : te ! t = Some (vint n) -> 0 <= n <= Int.max_signed ->
  @Clight.eval_expr ge ve te m (Ecast (Etempvar t tint) tulong) (Vlong (Int64.repr n)).
Proof.
  intros At Bound. eapply eval_Ecast with (v1 := vint n); [now apply eval_Etempvar|].
  change (Some (Vlong (Int64.repr (Int.signed (Int.repr n)))) = Some (Vlong (Int64.repr n))).
  now rewrite Int.signed_repr by rep_lia.
Qed.
Local Lemma nonnegative ge ve te m t n : te ! t = Some (vint n) -> 0 <= n <= Int.max_signed ->
  @Clight.eval_expr ge ve te m (Ebinop Olt (Etempvar t tint) (Econst_int Int.zero tint) tint) Vfalse.
Proof.
  intros At Bound. eapply eval_Ebinop with (v1 := vint n) (v2 := Vint Int.zero); [now apply eval_Etempvar|constructor|].
  change (Some (Val.of_bool (Int.lt (Int.repr n) Int.zero)) = Some Vfalse).
  unfold Int.lt. rewrite Int.signed_zero, Int.signed_repr by rep_lia. destruct zlt; [lia|reflexivity].
Qed.
Local Lemma within ge ve te m t n size : te ! t = Some (vint n) -> 0 <= n < size -> (size = 96 \/ size = 48) ->
  @Clight.eval_expr ge ve te m (Ecast (Ebinop Oge (Ecast (Etempvar t tint) tulong)
    (Esizeof (tarray tuchar size) tulong) tint) tbool) Vfalse.
Proof.
  intros At Bound Limit. eapply eval_Ecast with (v1 := Vfalse); [|reflexivity].
  eapply eval_Ebinop with (v1 := Vlong (Int64.repr n)) (v2 := Vlong (Int64.repr size)).
  - eapply length_cast; [exact At|rep_lia].
  - destruct Limit as [->| ->]; constructor.
  - change (Some (Val.of_bool (Int64.cmpu Cge (Int64.repr n) (Int64.repr size))) = Some Vfalse).
    unfold Int64.cmpu, Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia. destruct zlt; [reflexivity|lia].
Qed.
Local Ltac fmt_false := fmt_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
  [apply eval_Etempvar,PTree.gss|reflexivity]).

Theorem linked_format_guard ge root proc w caller ve te b r text row parts n post ret m :
  suffix_regs te b r text row parts (vint n) -> scratch ret -> 0 <= n < 96 -> Zlength post < 48 ->
  exists regs, vector_regs regs b r text row parts n (Zlength post) /\
  readonly_c_steps ge root proc w (print_done post (suffix_cont caller ve te ret) m)
    (State fn vector_code caller ve regs m).
Proof.
  intros Reg Tmp N M. pose proof (Zlength_nonneg post) as Pos.
  set (v := vint (Zlength post)). set (le := PTree.set _m v (PTree.set ret v te)).
  assert (Kept : suffix_regs le b r text row parts (vint n)).
  { apply scratch_set; [repeat split; discriminate|]. now apply scratch_set. }
  pose proof (proj2 Kept) as Len.
  exists (PTree.set _t'10 Vfalse (PTree.set _t'9 Vfalse (PTree.set _t'8 Vfalse le))). split.
  { split; [do 3 (apply scratch_set;[repeat split;discriminate|]); exact Kept|].
    do 3 rewrite PTree.gso by discriminate. apply PTree.gss. }
  fmt_control ltac:(apply ClightLocal.step_returnstate). fmt_skip.
  fmt_control ltac:(eapply ClightLocal.step_set with (v := v); apply eval_Etempvar,PTree.gss). fmt_skip.
  do 4 fmt_seq. fmt_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply nonnegative; [exact Len|rep_lia]|reflexivity]).
  fmt_set Vfalse. { eapply within; [exact Len|exact N|left;reflexivity]. }
  fmt_skip. fmt_false. fmt_set Vfalse.
  { eapply eval_Ecast with (v1 := Vfalse); [|reflexivity]. eapply nonnegative with (n := Zlength post);
      [rewrite PTree.gso by discriminate;apply PTree.gss|rep_lia]. }
  fmt_skip. fmt_false. fmt_set Vfalse.
  { eapply within with (n := Zlength post); [do 2 rewrite PTree.gso by discriminate;apply PTree.gss|lia|right;reflexivity]. }
  fmt_skip. fmt_false. fmt_skip. apply Relation_Operators.rt1n_refl.
  Unshelve. all: reflexivity.
Qed.
