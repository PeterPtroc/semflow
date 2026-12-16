From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSequential MainForkEntry ClightControl.
From SemFlow Require ClightLocal ClightPrivateArray MainChildEntry MainClose MainIpcReturn.
From SemFlow Require ProcessLinuxFile ProgramLink WorkerClight.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.
Local Definition code := MainIpcReturn.linked_run_children.

Local Definition failed_branch :=
  match spawn_tail with Ssequence (Sifthenelse _ fail _) _ => fail | _ => Sskip end.
Local Definition child_branch :=
  match spawn_tail with Ssequence _ (Ssequence (Sifthenelse _ child _) _) => child | _ => Sskip end.
Local Definition pid_is e := Ebinop Oeq (Etempvar _pid tint) e tint.
Local Definition minus_one := Eunop Oneg (Econst_int Int.one tint) tint.
Local Definition child_check := Sifthenelse (pid_is (Econst_int Int.zero tint)) child_branch Sskip.
Local Definition record_child := Sassign (ClightPrivateArray.indexed_element tint 32 _children (Etempvar _i tulong))
  (Etempvar _pid tint).
Local Definition after_failure_check := Ssequence child_check record_child.
Local Lemma spawn_tail_statement :
  spawn_tail = Ssequence (Sifthenelse (pid_is minus_one) failed_branch Sskip) after_failure_check.
Proof. reflexivity. Qed.

Definition fork_temps te result := PTree.set _pid (Vint result) (PTree.set _t'1 (Vint result) te).
Definition at_fork_failure k ve te m :=
  State code failed_branch (Kseq after_failure_check (spawn_iter_cont k)) ve (fork_temps te Int.mone) m.
Definition at_child_branch k ve te m :=
  State code child_branch (Kseq record_child (spawn_iter_cont k)) ve (fork_temps te Int.zero) m.
Definition at_record_child k ve te result m :=
  State code record_child (spawn_iter_cont k) ve (fork_temps te result) m.

Local Lemma fork_result_test ge k ve te result :
  control_path ge (Returnstate (Vint result) (fork_cont k ve te))
    (State code (if Int.eq result Int.mone then failed_branch else Sskip)
      (Kseq after_failure_check (spawn_iter_cont k)) ve (fork_temps te result)).
Proof.
  next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_set; apply eval_Etempvar, PTree.gss).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  rewrite spawn_tail_statement. next_control ltac:(apply ClightLocal.step_seq).
  unfold pid_is, minus_one.
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := Int.eq result Int.mone)
    (v1 := Val.of_bool (Int.eq result Int.mone));
    [eapply eval_Ebinop with (v1 := Vint result) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity]
    | destruct (Int.eq result Int.mone); reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Local Lemma fork_nonerror_test ge k ve te result :
  result <> Int.mone ->
  control_path ge (Returnstate (Vint result) (fork_cont k ve te))
    (State code (if Int.eq result Int.zero then child_branch else Sskip)
      (Kseq record_child (spawn_iter_cont k)) ve (fork_temps te result)).
Proof.
  intro Nonerror. pose proof (fork_result_test ge k ve te result) as First.
  rewrite (Int.eq_false result Int.mone Nonerror) in First.
  apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact First |].
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(apply ClightLocal.step_seq).
  unfold child_check, pid_is.
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := Int.eq result Int.zero)
    (v1 := Val.of_bool (Int.eq result Int.zero));
    [eapply eval_Ebinop with (v1 := Vint result) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss | constructor | reflexivity]
    | destruct (Int.eq result Int.zero); reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem run_children_takes_fork_failure_branch ge k ve te m :
  ProcessLinuxFile.unchanged_c_steps ge (Returnstate (Vint Int.mone) (fork_cont k ve te) m)
    (at_fork_failure k ve te m).
Proof.
  pose proof (fork_result_test ge k ve te Int.mone) as Path. rewrite Int.eq_true in Path.
  exact (control_path_at _ _ _ m Path).
Qed.

Local Lemma pid_word_distinct child : Z.pos child <= Int.max_signed ->
  Int.repr (Z.pos child) <> Int.mone /\ Int.repr (Z.pos child) <> Int.zero.
Proof.
  intro Fits. split; intro Eq; apply (f_equal Int.signed) in Eq;
    rewrite Int.signed_repr in Eq by rep_lia;
    change (Z.pos child = -1)%Z in Eq || change (Z.pos child = 0)%Z in Eq;
    lia.
Qed.

Lemma fork_parent_tests ge k ve te child :
  Z.pos child <= Int.max_signed ->
  control_path ge (Returnstate (pid_result child) (fork_cont k ve te))
    (at_record_child k ve te (Int.repr (Z.pos child))).
Proof.
  intros Fits. destruct (pid_word_distinct _ Fits) as [NotError NotChild].
  pose proof (fork_nonerror_test ge k ve te (Int.repr (Z.pos child)) NotError) as Test.
  rewrite (Int.eq_false _ _ NotChild) in Test.
  apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Test |].
  next_control ltac:(apply ClightLocal.step_skip_seq). apply Relation_Operators.rt1n_refl.
Qed.

Definition next_iteration te result i := PTree.set _i (counter (i + 1)) (fork_temps te result).
Lemma fork_parent_advances ge k ve te result i :
  0 <= i < 32 -> te ! _i = Some (counter i) ->
  control_path ge
    (State code Sskip (spawn_iter_cont k) ve (fork_temps te result))
    (State code spawn_loop k ve (next_iteration te result i)).
Proof.
  intros Range Index.
  assert (At : (fork_temps te result) ! _i = Some (counter i)) by
    (unfold fork_temps; now rewrite !PTree.gso by discriminate).
  next_control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
  next_control ltac:(unfold bump_index; eapply ClightLocal.step_set with (v := counter (i + 1));
    eapply eval_Ebinop with (v1 := counter i) (v2 := Vint Int.one);
      [now apply eval_Etempvar | constructor |]).
  - change (Some (Vlong (Int64.add (Int64.repr i) Int64.one)) = Some (counter (i + 1))).
    unfold counter, Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity.
  - next_control ltac:(apply ClightLocal.step_skip_loop2). apply Relation_Operators.rt1n_refl.
Qed.

Lemma fork_parent_store ge k ve te child jm view children i ids F :
  let result := Int.repr (Z.pos child) in
  0 <= i < 32 -> te ! _i = Some (counter i) ->
  ve ! _children = Some (children, MainChildEntry.children_type) -> children <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (MainChildEntry.pid_table children ids * F) (m_phi jm) ->
  exists after,
    ordinary_view_step ge (at_record_child k ve te result (m_dry jm), Some view) E0
      (State code Sskip (spawn_iter_cont k) ve (fork_temps te result) (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    app_pred (MainChildEntry.pid_table children (upd_Znth i ids (pid_result child)) * F) (m_phi after).
Proof.
  intros result Index At Binding Private Imported Owned.
  assert (AtStore : (fork_temps te result) ! _i = Some (counter i)) by
    (unfold fork_temps; now rewrite !PTree.gso by discriminate).
  assert (Value : ClightPrivateArray.assignment_value I32 Signed Mint32 ge ve (fork_temps te result)
    (Etempvar _pid tint) (Vint result)).
  { split; [exact I | split; [exact (decode_encode_val_general (Vint result) Mint32 Mint32) |]].
    intro m. exists (Vint result). split; [apply eval_Etempvar, PTree.gss | reflexivity]. }
  destruct (@ClightPrivateArray.private_store_indexed_long MainWait.CompSpecs I32 Signed 32 _children children view Mint32
    ge code ve (fork_temps te result) ltac:(vm_compute; congruence) Binding Private eq_refl
    i _i jm ids _ _ (spawn_iter_cont k) F Index AtStore Value Imported Owned) as (after & Store & Sync & _ & Current).
  exists after. exact (conj Store (conj Sync Current)).
Qed.

(* The PID stored by the parent is the actual successful reply. The C
   assignment and the next loop index preserve the caller's frame. *)
Theorem run_children_records_fork_pid ge k ve te child jm view children i ids F :
  Z.pos child <= Int.max_signed -> 0 <= i < 32 -> te ! _i = Some (counter i) ->
  ve ! _children = Some (children, MainChildEntry.children_type) -> children <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (MainChildEntry.pid_table children ids * F) (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step ge
      (Returnstate (pid_result child) (fork_cont k ve te) (m_dry jm), Some view) E0
      (State code spawn_loop k ve (next_iteration te (Int.repr (Z.pos child)) i) (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    app_pred (MainChildEntry.pid_table children (upd_Znth i ids (pid_result child)) * F) (m_phi after).
Proof.
  intros Fits Index At Binding Private Imported Owned.
  set (result := Int.repr (Z.pos child)) in *.
  destruct (fork_parent_store ge k ve te child jm view children i ids F Index At Binding Private Imported Owned)
    as (after & Store & Sync & Current).
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _
    (control_path_at _ _ _ (m_dry jm) (fork_parent_tests ge k ve te child Fits)) Imported) as Before.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _
    (control_path_at _ _ _ (m_dry after) (fork_parent_advances ge k ve te result i Index At)) Sync) as After.
  exists after. split; [|now split].
  eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Before | | reflexivity].
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [exact Store | exact After | reflexivity].
Qed.

Definition linked_worker_run := ProgramLink.rename_func
  (ProgramLink.renamed_global WorkerClight.prog (ProgramLink.ceiling ProgramLink.units) 6) WorkerClight.f_worker_run.
Local Definition worker_args := [tptr MainClose.t_run; tptr MainClose.t_config; tulong].
Local Definition worker_call := Scall (Some _t'2) (Evar _worker_run (Tfunction worker_args tint cc_default))
  [Etempvar _run (tptr MainClose.t_run); Etempvar _config (tptr MainClose.t_config); Etempvar _i tulong].
Local Definition worker_success_test :=
  match child_branch with Ssequence (Ssequence _ check) _ => check | _ => Sskip end.
Local Definition worker_error_tail :=
  match child_branch with Ssequence _ diagnose => diagnose | _ => Sskip end.
Local Lemma child_branch_statement :
  child_branch = Ssequence (Ssequence worker_call worker_success_test) worker_error_tail.
Proof. reflexivity. Qed.
Local Lemma linked_worker_symbol :
  match ProgramLink.linked with
  | Some program => exists fn, Genv.find_symbol (globalenv program) _worker_run = Some fn /\
      Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal linked_worker_run)
  | None => False
  end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Definition worker_cont k ve te := Kcall (Some _t'2) code ve (fork_temps te Int.zero)
  (Kseq worker_success_test (Kseq worker_error_tail (Kseq record_child (spawn_iter_cont k)))).
Definition at_worker_call k ve te run cfg i m :=
  Callstate (Ctypes.Internal linked_worker_run) [Vptr run Ptrofs.zero; Vptr cfg Ptrofs.zero; counter i]
    (worker_cont k ve te) m.

Theorem child_dispatch_control program k ve te run cfg i :
  ProgramLink.linked = Some program -> ve ! _worker_run = None ->
  te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _i = Some (counter i) ->
  control_path (globalenv program) (Returnstate (Vint Int.zero) (fork_cont k ve te))
    (at_worker_call k ve te run cfg i).
Proof.
  intros Linked NoShadow Run Config Index.
  pose proof linked_worker_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Position & Function).
  assert (NotError : Int.zero <> Int.mone) by discriminate.
  pose proof (fork_nonerror_test (globalenv program) k ve te Int.zero NotError) as Test.
  rewrite Int.eq_true in Test.
  apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Test |].
  rewrite child_branch_statement. do 2 (next_control ltac:(apply ClightLocal.step_seq)).
  unfold at_worker_call, worker_cont, worker_call.
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := worker_args) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference] | | exact Function | reflexivity]).
  - unfold worker_args. repeat (eapply eval_Econs; [apply eval_Etempvar; unfold fork_temps;
      rewrite !PTree.gso by discriminate; eassumption | reflexivity |]). constructor.
  - apply Relation_Operators.rt1n_refl.
Qed.

Theorem run_children_dispatches_child program k ve te run cfg i m :
  ProgramLink.linked = Some program -> ve ! _worker_run = None ->
  te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _i = Some (counter i) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (Returnstate (Vint Int.zero) (fork_cont k ve te) m)
    (at_worker_call k ve te run cfg i m).
Proof.
  intros Linked NoShadow Run Config Index.
  exact (control_path_at _ _ _ m (child_dispatch_control _ k _ _ _ _ _ Linked NoShadow Run Config Index)).
Qed.
