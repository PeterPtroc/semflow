From Coq Require Import Lia List ZArith Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainWait MainForkEntry MainAbortCall ProcessLinuxFile.
From SemFlow Require ClightLocal MainChildEntry MainReapSearch ProgramLink ScalarArray.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Definition scan_regs cfg children te := te ! _config = Some (ptr cfg) /\ te ! _children = Some (ptr children) /\
  te ! _all_reaped = Some (Vint Int.one).
Definition fresh_tmp id := _config <> id /\ _children <> id /\ _all_reaped <> id.
Lemma scan_set cfg children te id v : fresh_tmp id -> scan_regs cfg children te -> scan_regs cfg children (PTree.set id v te).
Proof. unfold scan_regs. intros (A & B & C) Regs. now rewrite !PTree.gso. Qed.
Definition scan_test idx lim := Ssequence (Sset lim MainForkEntry.actor_count_expr)
  (Sifthenelse (Ebinop Olt (Etempvar idx tulong) (Etempvar lim tulong) tint) Sskip Sbreak).
Definition scan_bump idx := Sset idx (Ebinop Oadd (Etempvar idx tulong) (Econst_int Int.one tint) tulong).
Definition scan_loop idx lim body := Sloop (Ssequence (scan_test idx lim) body) (scan_bump idx).
Definition scan_for idx lim body := Ssequence (Sset idx (Ecast (Econst_int Int.zero tint) tulong)) (scan_loop idx lim body).
Definition scan_cell idx := Ederef (Ebinop Oadd (Etempvar _children (tptr tint)) (Etempvar idx tulong) (tptr tint)) tint.
Definition scan_empty m children count := forall i, 0 <= i < count ->
  Mem.load Mint32 m children (4*i) = Some (Vint Int.zero).

Lemma empty_pid_reads jm children count R : count <= 32 ->
  (MainChildEntry.pid_table children MainChildEntry.empty_pids * R)%logic (m_phi jm) -> scan_empty (m_dry jm) children count.
Proof.
  intros Bound Frame i Range.
  eapply (ScalarArray.load_owned_array_cell jm tint Mint32 32 MainChildEntry.empty_pids children Ptrofs.zero i (Vint Int.zero) R);
    try reflexivity; try discriminate; try eassumption; try lia.
  - split; [reflexivity|exact I].
  - change (JMeq (Vint Int.zero) (Znth i MainChildEntry.empty_pids)). unfold MainChildEntry.empty_pids.
    unfold Znth. rewrite if_false by lia. rewrite (nth_indep _ _ (Vint Int.zero)) by (rewrite repeat_length; lia). rewrite nth_repeat. apply JMeq_refl.
Qed.

Lemma eval_scan_cell ge ve te m children idx i : 0 <= i < 32 -> te ! _children = Some (ptr children) ->
  te ! idx = Some (counter i) -> Mem.load Mint32 m children (4*i) = Some (Vint Int.zero) ->
  @Clight.eval_expr ge ve te m (scan_cell idx) (Vint Int.zero).
Proof.
  intros Range Base Index Load. eapply eval_Elvalue with (loc := children) (ofs := Ptrofs.repr (4*i)) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := ptr children) (v2 := counter i);
      [now apply eval_Etempvar|now apply eval_Etempvar|].
    change (Some (Vptr children (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 4)
      (Ptrofs.of_int64 (Int64.repr i))))) = Some (Vptr children (Ptrofs.repr (4 * i)))).
    unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity|].
    change (Mem.load Mint32 m children (Ptrofs.unsigned (Ptrofs.repr (4*i))) = Some (Vint Int.zero)).
    now rewrite Ptrofs.unsigned_repr by rep_lia.
Qed.

Definition empty_iteration ge idx body := forall k ve te m cfg children i,
  scan_regs cfg children te -> te ! idx = Some (counter i) -> 0 <= i < 32 ->
  Mem.load Mint32 m children (4*i) = Some (Vint Int.zero) ->
  exists regs, unchanged_c_steps ge (State abort_code body k ve te m) (State abort_code Sskip k ve regs m) /\
    scan_regs cfg children regs /\ regs ! idx = Some (counter i).

Theorem empty_scan program k ve te m cfg children count idx lim body :
  ProgramLink.linked = Some program -> fresh_tmp idx -> fresh_tmp lim -> idx <> lim ->
  0 <= count <= 32 -> count_loaded cfg count m -> scan_empty m children count -> scan_regs cfg children te ->
  empty_iteration (globalenv program) idx body ->
  exists regs, unchanged_c_steps (globalenv program) (State abort_code (scan_for idx lim body) k ve te m)
    (State abort_code Sskip k ve regs m) /\ scan_regs cfg children regs.
Proof.
  intros Link Idx Lim Ne Bound Load Empty Init Iterate.
  pose proof MainForkEntry.linked_actor_count_layout as Layout. rewrite Link in Layout.
  assert (Loop : forall fuel i regs, Z.of_nat fuel = count - i -> 0 <= i <= count ->
    scan_regs cfg children regs -> regs ! idx = Some (counter i) ->
    exists out, unchanged_c_steps (globalenv program) (State abort_code (scan_loop idx lim body) k ve regs m)
      (State abort_code Sskip k ve out m) /\ scan_regs cfg children out).
  { induction fuel as [|fuel IH]; intros i regs Fuel Range Regs Counter;
    set (next := PTree.set lim (counter count) regs);
    pose proof (scan_set _ _ _ _ (counter count) Lim Regs) as Next;
    assert (Index : next ! idx = Some (counter i)) by (unfold next; now rewrite PTree.gso).
    - assert (i = count) as -> by lia. exists next. split; [|exact Next].
      control ltac:(apply ClightLocal.step_loop). do 2 seq.
      control ltac:(eapply ClightLocal.step_set; exact (MainForkEntry.eval_actor_count _ ve regs m cfg count Layout (proj1 Regs) Load)). skip.
      control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
        [eapply eval_Ebinop with (v1 := counter count) (v2 := counter count);
          [apply eval_Etempvar; exact Index|apply eval_Etempvar,PTree.gss|]|reflexivity]).
      + change (Some (Val.of_bool (Int64.ltu (Int64.repr count) (Int64.repr count))) = Some Vfalse).
        unfold Int64.ltu. destruct (zlt _ _); [lia|reflexivity].
      + control ltac:(apply ClightLocal.step_break_seq). control ltac:(apply ClightLocal.step_break_loop1). apply rt1n_refl.
    - set (cont := Kloop1 (Ssequence (scan_test idx lim) body) (scan_bump idx) k).
      destruct (Iterate cont ve next m cfg children i Next Index ltac:(lia) (Empty i ltac:(lia))) as (mid & Body & Keep & Pos).
      destruct (IH (i+1) (PTree.set idx (counter (i+1)) mid) ltac:(lia) ltac:(lia)
        (scan_set _ _ _ _ _ Idx Keep) (PTree.gss _ _ _)) as (out & Rest & Final).
      exists out. split; [|exact Final]. control ltac:(apply ClightLocal.step_loop). do 2 seq.
      control ltac:(eapply ClightLocal.step_set; exact (MainForkEntry.eval_actor_count _ ve regs m cfg count Layout (proj1 Regs) Load)). skip.
      control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
        [eapply eval_Ebinop with (v1 := counter i) (v2 := counter count);
          [apply eval_Etempvar; exact Index|apply eval_Etempvar,PTree.gss|eapply MainReapSearch.index_lt; lia]|reflexivity]). skip.
      apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Body|].
      unfold cont. control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
      control ltac:(eapply ClightLocal.step_set with (v := counter (i+1));
        eapply eval_Ebinop with (v1 := counter i) (v2 := Vint Int.one); [now apply eval_Etempvar|constructor|]).
      + change (Some (Vlong (Int64.add (Int64.repr i) Int64.one)) = Some (counter (i + 1))).
        unfold counter, Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity.
      + control ltac:(apply ClightLocal.step_skip_loop2). exact Rest. }
  destruct (Loop (Z.to_nat count) 0 (PTree.set idx (counter 0) te) ltac:(lia) ltac:(lia)
    (scan_set _ _ _ _ _ Idx Init) (PTree.gss _ _ _)) as (regs & Path & Final).
  exists regs. split; [|exact Final]. seq. control ltac:(apply ClightLocal.step_set;
    apply eval_Ecast with (v1 := Vint Int.zero); [constructor|reflexivity]). skip. exact Path.
Qed.
