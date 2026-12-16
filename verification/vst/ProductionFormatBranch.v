From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessReadOnly ProductionCsvRecord ProductionFormatPrefix ProductionFormatStore
  ProductionRecordImage TraceClight TraceFormatEntry TraceRecordProof.
From SemFlow Require ClightLocal TraceRecordWrite TraceRowsCall ProgramLink.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Definition second_stmt stmt := match stmt with Ssequence _ t => t | _ => Sskip end.
Definition first_stmt stmt := match stmt with Ssequence t _ => t | _ => Sskip end.
Definition yes_stmt stmt := match stmt with Sifthenelse _ t _ => t | _ => Sskip end.
Definition no_stmt stmt := match stmt with Sifthenelse _ _ t => t | _ => Sskip end.
Definition after_suffix := second_stmt after_prefix.
Definition counts_branch := second_stmt (first_stmt after_prefix).
Definition value_branch := second_stmt (no_stmt counts_branch).
Definition selected_suffix code := if counts_case code then yes_stmt counts_branch else
  if value_case code then yes_stmt value_branch else no_stmt value_branch.
Definition test_eq t z := Ebinop Oeq (Etempvar t tint) (Econst_int (Int.repr z) tint) tint.
Definition event_check a b d x y yes no :=
  let event := field_expr _record _TraceRecord _event tint in
  Ssequence (Ssequence (Sset a event) (Sifthenelse (test_eq a x) (Sset d (Econst_int Int.one tint))
    (Ssequence (Sset b event) (Sset d (Ecast (test_eq b y) tbool)))))
    (Sifthenelse (Etempvar d tint) yes no).
Definition suffix_regs regs b r text row parts n := row_regs regs b r text row parts /\ regs ! _n = Some n.
Definition scratch t := _record <> t /\ _text <> t /\ _parts <> t /\ _n <> t.
Lemma scratch_set regs b r text row parts n t v : scratch t -> suffix_regs regs b r text row parts n ->
  suffix_regs (PTree.set t v regs) b r text row parts n.
Proof.
  intros (A & B & C & D) [[R [T P]] N]. unfold suffix_regs,row_regs.
  repeat rewrite PTree.gso by assumption. exact (conj (conj R (conj T P)) N).
Qed.
Local Lemma eval_test ge ve te m t code z : te ! t = Some (vint code) -> 0 <= code <= 5 -> 0 <= z <= 5 ->
  @Clight.eval_expr ge ve te m (test_eq t z) (Val.of_bool (Z.eqb code z)).
Proof.
  intros At Bound Range. eapply eval_Ebinop with (v1 := vint code) (v2 := vint z);
    [now apply eval_Etempvar|constructor|].
  change (Some (Val.of_bool (Int.eq (Int.repr code) (Int.repr z))) = Some (Val.of_bool (Z.eqb code z))).
  unfold Int.eq. rewrite !Int.unsigned_repr by rep_lia. destruct zeq as [->|Ne];
    [now rewrite Z.eqb_refl|now rewrite (proj2 (Z.eqb_neq _ _) Ne)].
Qed.
Lemma readonly_then ge root proc w a b c : readonly_c_steps ge root proc w a b ->
  readonly_c_steps ge root proc w b c -> readonly_c_steps ge root proc w a c.
Proof. unfold readonly_c_steps. intros X Y. apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption. Qed.

Lemma dispatch_test ge root proc w ve te m k b r text row parts n code a c d x y yes no :
  TraceRecordWrite.trace_layout ge -> suffix_regs te b r text row parts n ->
  0 <= r < trace_cap -> 0 <= code <= 5 -> Mem.load Mint32 m b (row_offset r + 20) = Some (vint code) ->
  scratch a -> scratch c -> scratch d -> 0 <= x <= 5 -> 0 <= y <= 5 ->
  exists regs, suffix_regs regs b r text row parts n /\ readonly_c_steps ge root proc w
    (State fn (event_check a c d x y yes no) k ve te m)
    (State fn (if (Z.eqb code x || Z.eqb code y)%bool then yes else no) k ve regs m).
Proof.
  intros Layout Reg Range Bound Load A C D X Y.
  pose proof (scratch_set _ _ _ _ _ _ _ _ (vint code) A Reg) as R1.
  pose proof (scratch_set _ _ _ _ _ _ _ _ (vint code) C R1) as R2.
  assert (Get : forall te, suffix_regs te b r text row parts n ->
    @Clight.eval_expr ge ve te m (field_expr _record _TraceRecord _event tint) (vint code)).
  { intros le [[Rec _] _]. eapply record_get with (z := 20) (ch := Mint32); [exact Layout|
      cbn [TraceRecordWrite.trace_members In];tauto|exact Rec|exact Range|lia|reflexivity|exact Load]. }
  pose proof (eval_test ge ve (PTree.set a (vint code) te) m a code x (PTree.gss _ _ _) Bound X) as First.
  destruct (Z.eqb code x) eqn:E.
  - eexists. split; [exact (scratch_set _ _ _ _ _ _ _ _ Vtrue D R1)|].
    fmt_seq. fmt_seq. fmt_set (vint code); [exact (Get _ Reg)|]. fmt_skip.
    fmt_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true); [exact First|reflexivity]).
    fmt_control ltac:(eapply ClightLocal.step_set with (v := Vtrue); constructor). fmt_skip.
    fmt_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
      [apply eval_Etempvar,PTree.gss|reflexivity]). apply Relation_Operators.rt1n_refl.
  - set (flag := Z.eqb code y). eexists. split; [exact (scratch_set _ _ _ _ _ _ _ _ (Val.of_bool flag) D R2)|].
    fmt_seq. fmt_seq. fmt_set (vint code); [exact (Get _ Reg)|]. fmt_skip.
    fmt_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false); [exact First|reflexivity]).
    fmt_seq. fmt_set (vint code); [exact (Get _ R1)|]. fmt_skip.
    fmt_set (Val.of_bool flag).
    { eapply eval_Ecast with (v1 := Val.of_bool flag); [eapply eval_test; [apply PTree.gss|exact Bound|exact Y]|].
      destruct flag; reflexivity. }
    fmt_skip. fmt_control ltac:(eapply ClightLocal.step_ifthenelse with (b := flag) (v1 := Val.of_bool flag);
      [apply eval_Etempvar,PTree.gss|destruct flag;reflexivity]). apply Relation_Operators.rt1n_refl.
  Unshelve. all: reflexivity.
Qed.

Theorem linked_suffix_branch p root proc w ve te m caller b r text row parts code pre :
  ProgramLink.linked = Some p -> row_regs te b r text row parts -> 0 <= r < trace_cap -> 0 <= code <= 5 ->
  Mem.load Mint32 m b (row_offset r + 20) = Some (vint code) ->
  exists regs, suffix_regs regs b r text row parts (vint (Zlength pre)) /\
    readonly_c_steps (globalenv p) root proc w (print_done pre (prefix_cont caller ve te) m)
      (State fn (selected_suffix code) (Kseq after_suffix caller) ve regs m).
Proof.
  intros Link (Rec & Text & Parts) Range Bound Load.
  pose proof TraceRecordWrite.linked_layout as Layout. rewrite Link in Layout.
  set (n := vint (Zlength pre)). set (le := PTree.set _n n (PTree.set _t'1 n te)).
  assert (Reg : suffix_regs le b r text row parts n).
  { unfold suffix_regs,row_regs,le. rewrite PTree.gss. repeat rewrite PTree.gso by discriminate. auto. }
  set (k := Kseq after_suffix caller).
  assert (Start : readonly_c_steps (globalenv p) root proc w (print_done pre (prefix_cont caller ve te) m)
    (State fn (first_stmt after_prefix) k ve le m)).
  { fmt_control ltac:(apply ClightLocal.step_returnstate). fmt_skip.
    fmt_control ltac:(eapply ClightLocal.step_set with (v := n); apply eval_Etempvar,PTree.gss).
    fmt_skip. fmt_seq. apply Relation_Operators.rt1n_refl. Unshelve. all: reflexivity. }
  destruct (dispatch_test _ root proc w ve le m k b r text row parts n code _t'22 _t'23 _t'6 1 3
    (yes_stmt counts_branch) (no_stmt counts_branch) Layout Reg Range Bound Load
    ltac:(repeat split;discriminate) ltac:(repeat split;discriminate) ltac:(repeat split;discriminate) ltac:(lia) ltac:(lia))
    as (mid & Mid & Step). fold (counts_case code) in Step.
  unfold selected_suffix. destruct (counts_case code).
  - exists mid. split; [exact Mid|]. eapply readonly_then; [exact Start|exact Step].
  - destruct (dispatch_test _ root proc w ve mid m k b r text row parts n code _t'17 _t'18 _t'5 4 5
      (yes_stmt value_branch) (no_stmt value_branch) Layout Mid Range Bound Load
      ltac:(repeat split;discriminate) ltac:(repeat split;discriminate) ltac:(repeat split;discriminate) ltac:(lia) ltac:(lia))
      as (last & Last & Tail).
    exists last. split; [exact Last|]. eapply readonly_then; [exact Start|]. eapply readonly_then; [exact Step|exact Tail].
Qed.
