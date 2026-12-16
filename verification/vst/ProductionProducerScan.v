From Coq Require Import Lia List Relation_Operators Operators_Properties ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Globalenvs Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProductionReaderTaskControl ProductionReaderTaskSearch
  ProductionRoleEntry ProductionRoleHead ProductionTaskLoads ProductionWorkerDispatch ProductionWorkerSymbols WorkerClight.
From SemFlow Require ClightLocal ConfigOwned ProductionReaderTaskAppend ProgramLink.

Local Open Scope Z_scope.
Local Notation word := ConfigOwned.size_word.
Local Notation task := ConfigOwned.t_task.
Local Notation config := ConfigOwned.t_config.
Local Notation field := ProductionReaderTaskAppend.append_field.

Definition scan_guard := Ssequence (Sset _t'17 task_count_expr)
  (Sifthenelse (Ebinop Cop.Olt (Etempvar _i tulong) (Etempvar _t'17 tulong) tint) Sskip Sbreak).
Definition task_expr := Ebinop Cop.Oadd
  (Efield (Ederef (Etempvar _config (tptr config)) config) _tasks (tarray task 100))
  (Etempvar _i tulong) (tptr task).
Definition owner_guard := Ssequence (Sset _t'16 (field _producer tulong))
  (Sifthenelse (Ebinop Cop.One (Etempvar _t'16 tulong) (Etempvar _index tulong) tint) Scontinue Sskip).
Definition matched_body := match producer_loop with
  | Sloop (Ssequence _ (Ssequence _ (Ssequence _ tail))) _ => tail | _ => Sskip end.
Definition scan_body := Ssequence scan_guard (Ssequence (Sset _task task_expr) (Ssequence owner_guard matched_body)).
Definition scan_cont k := Kloop1 scan_body task_search_next (Kseq producer_return k).
Definition scan_at k te := State produce_code producer_loop (Kseq producer_return k) empty_env te.
Definition scan_match k te := State produce_code matched_body (scan_cont k) empty_env te.
Definition scan_done k te := State produce_code producer_return k empty_env te.
Definition scan_regs te rb cfg i pid j previous :=
  PTree.get _run te = Some (Vptr rb Ptrofs.zero) /\ PTree.get _config te = Some (Vptr cfg Ptrofs.zero) /\
  PTree.get _index te = Some (word i) /\ PTree.get _actor te = Some (actor_at cfg i) /\
  PTree.get _pid te = Some (pid_result pid) /\ PTree.get _i te = Some (word j) /\
  PTree.get _previous te = Some (Val.of_bool previous).

Lemma scan_initial_regs rb cfg i pid : scan_regs (scan_temps rb cfg i pid) rb cfg i pid 0 false.
Proof.
  unfold scan_regs, scan_temps, producer_temps. repeat split; repeat rewrite PTree.gso by discriminate; reflexivity.
Qed.

Local Lemma scan_generated : producer_loop = Sloop scan_body task_search_next.
Proof. reflexivity. Qed.

Local Lemma eval_task_address program te m cfg j :
  ProgramLink.linked = Some program -> 0 <= j < 100 ->
  PTree.get _config te = Some (Vptr cfg Ptrofs.zero) -> PTree.get _i te = Some (word j) ->
  eval_expr (globalenv program) empty_env te m task_expr (task_pointer cfg j).
Proof.
  intros Linked Bounds Config Index. set (ge := globalenv program) in *.
  pose proof linked_task_search_layout as Layout. rewrite Linked in Layout. fold ge in Layout.
  destruct Layout as (Tasks & _ & Size & _).
  destruct (PTree.get ConfigClight._Config (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  set (base := Ptrofs.add Ptrofs.zero (Ptrofs.repr 680)).
  unfold task_expr. eapply eval_Ebinop with (v1 := Vptr cfg base) (v2 := word j).
  - eapply eval_Elvalue with (loc := cfg) (ofs := base) (bf := Full).
    + eapply eval_Efield_struct with (ofs := Ptrofs.zero) (co := co) (delta := 680);
      [now apply ProductionReaderTaskControl.task_struct_eval | reflexivity | exact Composite | exact Tasks].
    + apply deref_loc_reference. reflexivity.
  - now apply eval_Etempvar.
  - change (Some (Vptr cfg (Ptrofs.add base (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof ge task))
      (Ptrofs.of_int64 (Int64.repr j))))) = Some (task_pointer cfg j)).
    rewrite Size. unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
    unfold task_pointer, task_search_offset, base. now rewrite ptrofs_mul_repr, Ptrofs.add_assoc, ptrofs_add_repr.
Qed.

Definition count_regs te n := PTree.set _t'17 (word n) te.
Definition owner_regs te cfg j owner := PTree.set _t'16 (word owner) (PTree.set _task (task_pointer cfg j) te).
Definition scan_check k te := State produce_code (Ssequence (Sset _task task_expr) (Ssequence owner_guard matched_body))
  (scan_cont k) empty_env te.

Local Lemma check_count program k te rb cfg i pid j prev owners :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j prev ->
  0 <= j <= Zlength owners -> Zlength owners <= 100 ->
  let out := count_regs te (Zlength owners) in
  guarded_path (globalenv program) (task_loads cfg owners) (scan_at k te)
    (if Z.ltb j (Zlength owners) then scan_check k out else scan_done k out).
Proof.
  intros Linked (_ & Cfg & _ & _ & _ & Index & _) Range Size out. set (n := Zlength owners) in *.
  unfold scan_at. rewrite scan_generated. next_guarded ltac:(apply ClightLocal.step_loop).
  unfold scan_body at 1. next_guarded ltac:(apply ClightLocal.step_seq).
  unfold scan_guard at 1. next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(apply ClightLocal.step_set with (v := word n); apply (task_eval_count _ _ _ _ _ _ _ Linked Cfg);
    match goal with H : task_loads _ _ _ |- _ => exact (proj1 H) end).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := Z.ltb j n) (v1 := Val.of_bool (Z.ltb j n));
    [|destruct (Z.ltb j n); reflexivity]).
  - eapply eval_Ebinop with (v1 := word j) (v2 := word n).
    + apply eval_Etempvar. now rewrite PTree.gso by discriminate.
    + apply eval_Etempvar, PTree.gss.
    + change (Some (Val.of_bool (Int64.ltu (Int64.repr j) (Int64.repr n))) = Some (Val.of_bool (Z.ltb j n))).
      unfold Int64.ltu. rewrite !Int64.unsigned_repr by rep_lia. destruct (zlt j n) as [Less|Ge].
      * apply Z.ltb_lt in Less. now rewrite Less.
      * assert (Test : Z.ltb j n = false) by (apply Z.ltb_ge; lia). now rewrite Test.
  - destruct (Z.ltb j n).
    + next_guarded ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
    + next_guarded ltac:(apply ClightLocal.step_break_seq). next_guarded ltac:(apply ClightLocal.step_break_loop1).
      next_guarded ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
Qed.

Definition advance_regs te j := PTree.set _i (word (j + 1)) te.
Local Lemma check_owner program k te rb cfg i pid j prev owners :
  ProgramLink.linked = Some program -> scan_regs te rb cfg i pid j prev ->
  0 <= j < Zlength owners -> Zlength owners <= 100 -> 0 <= i < 32 -> 0 <= Znth j owners < 16 ->
  let owner := Znth j owners in let out := owner_regs te cfg j owner in
  guarded_path (globalenv program) (task_loads cfg owners) (scan_check k te)
    (if Z.eqb owner i then scan_match k out else scan_at k (advance_regs out j)).
Proof.
  intros Linked (_ & Cfg & Id & _ & _ & Index & _) Range Size Actor Valid owner out.
  fold owner in Valid. unfold scan_check. next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(apply ClightLocal.step_set with (v := task_pointer cfg j);
    apply eval_task_address; [exact Linked|lia|exact Cfg|exact Index]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded ltac:(apply ClightLocal.step_seq).
  unfold owner_guard at 1. next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(apply ClightLocal.step_set with (v := word owner);
    eapply eval_Elvalue with (loc := cfg) (ofs := ProductionReaderTaskAppend.slot_attach 16 (task_search_offset Ptrofs.zero j)) (bf := Full);
    [apply ProductionReaderTaskAppend.eval_append_field; [exact Linked|apply PTree.gss|right; right; right; left; reflexivity]
    |eapply deref_loc_value with (chunk := Mint64); [reflexivity|match goal with H : task_loads _ _ _ |- _ => exact (proj2 H j Range) end]]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := negb (Z.eqb owner i)) (v1 := Val.of_bool (negb (Z.eqb owner i)));
    [|destruct (Z.eqb owner i); reflexivity]).
  - eapply eval_Ebinop with (v1 := word owner) (v2 := word i).
    + apply eval_Etempvar, PTree.gss.
    + apply eval_Etempvar. now rewrite !PTree.gso by discriminate.
    + change (Some (Val.of_bool (negb (Int64.eq (Int64.repr owner) (Int64.repr i)))) = Some (Val.of_bool (negb (Z.eqb owner i)))).
      unfold Int64.eq. rewrite !Int64.unsigned_repr by rep_lia. destruct (zeq owner i) as [Same|Diff].
      * now rewrite Same, Z.eqb_refl.
      * apply Z.eqb_neq in Diff. now rewrite Diff.
  - destruct (Z.eqb owner i).
    + next_guarded ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
    + next_guarded ltac:(apply ClightLocal.step_continue_seq).
      next_guarded ltac:(apply ClightLocal.step_skip_or_continue_loop1; right; reflexivity).
      next_guarded ltac:(apply ClightLocal.step_set with (v := word (j + 1))).
      * eapply eval_Ebinop with (v1 := word j) (v2 := Vint Int.one).
        -- apply eval_Etempvar. now rewrite !PTree.gso by discriminate.
        -- constructor.
        -- change (Some (Vlong (Int64.add (Int64.repr j) Int64.one)) = Some (word (j + 1))).
           unfold Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity.
      * next_guarded ltac:(apply ClightLocal.step_skip_loop2). apply rt1n_refl.
Qed.

Definition first_owned (owners : list Z) i start j := start <= j <= Zlength owners /\
  (forall z, start <= z < j -> Znth z owners <> i) /\ (j < Zlength owners -> Znth j owners = i).
Definition scan_result k owners j te := if Z.ltb j (Zlength (owners : list Z)) then scan_match k te else scan_done k te.

Local Ltac registers := unfold scan_regs, advance_regs, owner_regs, count_regs in *;
  repeat split; repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); tauto.

Theorem producer_scan_path program k rb cfg i pid prev owners start te :
  ProgramLink.linked = Some program -> Zlength owners <= 100 -> Forall (fun n => 0 <= n < 16) owners ->
  0 <= i < 32 -> 0 <= start <= Zlength owners -> scan_regs te rb cfg i pid start prev ->
  exists j out, first_owned owners i start j /\ scan_regs out rb cfg i pid j prev /\
    (j < Zlength owners -> PTree.get _task out = Some (task_pointer cfg j)) /\
    guarded_path (globalenv program) (task_loads cfg owners) (scan_at k te) (scan_result k owners j out).
Proof.
  intros Linked Size Valid Actor. remember (Z.to_nat (Zlength owners - start)) as fuel eqn:Fuel.
  revert start te Fuel. induction fuel using lt_wf_ind. rename H into IH. intros start te Fuel Range Regs.
  pose proof (check_count program k te rb cfg i pid start prev owners Linked Regs Range Size) as Count.
  set (checked := count_regs te (Zlength owners)) in *.
  assert (Preserved : scan_regs checked rb cfg i pid start prev) by (unfold checked; registers).
  destruct (Z.ltb start (Zlength owners)) eqn:Test.
  - apply Z.ltb_lt in Test. assert (Index : 0 <= start < Zlength owners) by lia.
    pose proof (check_owner program k checked rb cfg i pid start prev owners Linked Preserved Index Size Actor
      (proj1 (Forall_Znth _ _) Valid start Index)) as Check.
    cbn zeta in Check. set (out := owner_regs checked cfg start (Znth start owners)) in *.
    destruct (Z.eqb (Znth start owners) i) eqn:Same.
    + apply Z.eqb_eq in Same. exists start, out. split; [unfold first_owned; repeat split; intros; lia|].
      split; [unfold out; registers|]. split; [intro; unfold out, owner_regs; rewrite PTree.gso by discriminate; apply PTree.gss|].
      unfold scan_result. apply Z.ltb_lt in Test. rewrite Test.
      apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Count|exact Check].
    + apply Z.eqb_neq in Same.
      assert (Next : scan_regs (advance_regs out start) rb cfg i pid (start + 1) prev) by (unfold out; registers).
      destruct (IH (Z.to_nat (Zlength owners - (start + 1))) ltac:(lia) (start + 1) _ eq_refl ltac:(lia) Next)
        as (j & final & (Bounds & Skipped & Hit) & Last & Pointer & Tail).
      exists j, final. split.
      * unfold first_owned. split; [lia|]. split; [|exact Hit]. intros z Between.
        destruct (Z.eq_dec z start) as [->|Other]; [exact Same|apply Skipped; lia].
      * refine (conj Last (conj Pointer _)). apply clos_rt_rt1n.
        eapply rt_trans; [apply clos_rt1n_rt; exact Count|]. eapply rt_trans; apply clos_rt1n_rt; [exact Check|exact Tail].
  - exists start, checked. split.
    + apply Z.ltb_ge in Test. unfold first_owned. repeat split; intros; lia.
    + refine (conj Preserved (conj _ _)); [apply Z.ltb_ge in Test; lia|]. unfold scan_result. now rewrite Test.
Qed.
