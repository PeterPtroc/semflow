From Coq Require Import Lia PArith.
From Coq Require Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainWait MainReapEntry MainChildLedger ProcessCore ProcessSequential ProcessSleep ProcessWritev WaitOracle WaitStatus.
From SemFlow Require ClightControl ClightLocal ConfigActors MainChildEntry MainForkEntry MainIpcReturn ProcessLinuxFile ProgramLink.

Local Open Scope logic.

Local Open Scope Z_scope.
Local Definition code := MainIpcReturn.linked_run_children.
Local Definition counter := MainForkEntry.counter.
Local Definition actor_count_expr := MainForkEntry.actor_count_expr.
Local Definition initialize_remaining := Sset _remaining actor_count_expr.
Local Definition collect_guard := Ebinop Cop.One (Etempvar _remaining tulong) (Econst_int Int.zero tint) tint.
Local Definition status_address := Eaddrof (Evar _status tint) (tptr tint).
Local Definition reap_types := [tint; tptr tint].
Local Definition reap_stmt := Scall (Some _t'5) (Evar reap_symbol (Tfunction reap_types tint cc_default))
  [Eunop Oneg (Econst_int Int.one tint) tint; status_address].
Local Definition save_pid := Sset _pid__1 (Etempvar _t'5 tint).
Local Definition handle_reply :=
  match MainForkEntry.reap_tail with Ssequence (Ssequence _ (Sloop (Ssequence _ (Ssequence _ handle)) _)) _ => handle
    | _ => Sskip end.
Local Definition collect_body := Ssequence (Sifthenelse collect_guard Sskip Sbreak)
  (Ssequence (Ssequence reap_stmt save_pid) handle_reply).
Local Definition collect_next :=
  match MainForkEntry.reap_tail with Ssequence (Ssequence _ (Sloop _ bump)) _ => bump | _ => Sskip end.
Local Definition collect_finish :=
  match MainForkEntry.reap_tail with Ssequence _ finish => finish | _ => Sskip end.
Local Definition collect_loop := Sloop collect_body collect_next.
Local Definition collect_temps te count := PTree.set _remaining (counter count) te.
Local Definition reap_caller_cont k ve te count := Kcall (Some _t'5) code ve (collect_temps te count)
  (Kseq save_pid (Kseq handle_reply (Kloop1 collect_body collect_next (Kseq collect_finish k)))).

Definition at_first_waitpid k ve te count status m :=
  at_waitpid (reap_caller_cont k ve te count) Int.mone (Vptr status Ptrofs.zero) m.

Local Lemma collect_code : MainForkEntry.reap_tail =
  Ssequence (Ssequence initialize_remaining collect_loop) collect_finish.
Proof. reflexivity. Qed.

Local Lemma linked_reap_symbol :
  match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) reap_symbol = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some (Internal linked_reap)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control step := ClightControl.next_guarded step.

(* The positive first iteration of the actual parent loop invokes the linked
   wrapper with -1 and the address of its own stack status cell. *)
Theorem first_waitpid_control program k ve te count status :
  ProgramLink.linked = Some program -> 0 < count <= 32 ->
  ve ! _status = Some (status, tint) -> ve ! reap_symbol = None ->
  ClightControl.guarded_path (globalenv program)
    (fun m => @Clight.eval_expr (globalenv program) ve te m actor_count_expr (counter count))
    (State code Sskip (Kseq MainForkEntry.reap_tail k) ve te)
    (at_first_waitpid k ve te count status).
Proof.
  intros Linked Count Status NoShadow.
  pose proof linked_reap_symbol as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Position & Function).
  rewrite collect_code.
  control ltac:(apply ClightLocal.step_skip_seq).
  do 2 (control ltac:(apply ClightLocal.step_seq)).
  control ltac:(unfold initialize_remaining; apply ClightLocal.step_set with (v := counter count); assumption).
  control ltac:(apply ClightLocal.step_skip_seq).
  unfold collect_loop. control ltac:(apply ClightLocal.step_loop).
  unfold collect_body at 1. control ltac:(apply ClightLocal.step_seq).
  assert (Nonzero : Int64.repr count <> Int64.zero).
  { intro Equal. apply (f_equal Int64.unsigned) in Equal.
    rewrite Int64.unsigned_repr, Int64.unsigned_zero in Equal by rep_lia. lia. }
  control ltac:(unfold collect_guard; eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := counter count) (v2 := Vint Int.zero);
     [apply eval_Etempvar, PTree.gss | apply eval_Econst_int |] | reflexivity]).
  - change (Some (Val.of_bool (negb (Int64.eq (Int64.repr count) Int64.zero))) = Some (Vint Int.one)).
    now rewrite Int64.eq_false.
  - control ltac:(apply ClightLocal.step_skip_seq).
    do 2 (control ltac:(apply ClightLocal.step_seq)).
    unfold reap_stmt. control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := reap_types) (tyres := tint) (cconv := cc_default);
      [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference] | | exact Function | reflexivity]).
    + unfold reap_types. eapply eval_Econs with (v1 := Vint Int.mone);
        [eapply eval_Eunop with (v1 := Vint Int.one); [apply eval_Econst_int | reflexivity] | reflexivity |].
      eapply eval_Econs with (v1 := Vptr status Ptrofs.zero); [unfold status_address; now apply eval_Eaddrof, eval_Evar_local | reflexivity | constructor].
    + apply ClightControl.control_path_guard, reap_control; [exact Linked | exact I].
Qed.

Theorem run_children_reaches_first_waitpid program k ve te count status m :
  ProgramLink.linked = Some program -> 0 < count <= 32 ->
  ve ! _status = Some (status, tint) -> ve ! reap_symbol = None ->
  @Clight.eval_expr (globalenv program) ve te m actor_count_expr (counter count) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (State code Sskip (Kseq MainForkEntry.reap_tail k) ve te m)
    (at_first_waitpid k ve te count status m).
Proof.
  intros Linked Count Status NoShadow Load. exact (ClightControl.guarded_path_at _ _ _ _ m
    (first_waitpid_control _ k _ te _ _ Linked Count Status NoShadow) Load).
Qed.

Theorem run_children_schedules_first_waitpid program w pid p k children producers status te cfg count jm now sleeps out F :
  let ve := MainChildEntry.child_env children producers status in
  let final := update_life w pid p (Running (at_first_waitpid k ve te count status (m_dry jm))) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (State code Sskip (Kseq MainForkEntry.reap_tail k) ve te (m_dry jm)) ->
  import_shared (mapping w) (m_dry jm) = Some (m_dry jm) ->
  0 < count <= 32 -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  app_pred (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host final now sleeps) out).
Proof.
  cbn zeta. intros Linked Idle Present Live Synced Count Config Owned.
  set (ve := MainChildEntry.child_env children producers status) in *.
  pose proof MainForkEntry.linked_actor_count_layout as Layout. rewrite Linked in Layout.
  pose proof (MainForkEntry.eval_actor_count _ ve te _ cfg count Layout Config
    (MainForkEntry.load_actor_count jm cfg count F Owned)) as Loaded.
  assert (Status : ve ! _status = Some (status, tint)) by apply PTree.gss.
  assert (Unshadowed : ve ! reap_symbol = None) by (unfold ve, MainChildEntry.child_env; vm_compute; reflexivity).
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping w)
    (run_children_reaches_first_waitpid program k ve te count status _ Linked Count Status Unshadowed Loaded) Synced) as Path.
  pose proof (ordinary_view_path_schedules _ pid _ _ Path w p Present Live eq_refl) as Scheduled.
  apply ProcessLinuxFile.ordinary_c_steps_schedule_with_file with (program := program); [exact Linked | exact Idle |].
  unfold install_view in Scheduled. destruct w. exact Scheduled.
Qed.

(* The PID selected by the real wait-any call belongs to the parent's
   outstanding children. An interrupt leaves that set and status intact. *)
Theorem first_waitpid_updates_child_ledger w pid p k ve te count status archived jm now sleeps out
    old err h (R : mpred) children event after :
  let dst := Vptr status Ptrofs.zero in
  let cont := wait_reply_cont (reap_caller_cont k ve te count) Int.mone dst in
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_first_waitpid k ve te count status archived) ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  normal_zombies w -> registered_children w pid children -> children <> [] ->
  Forall (fun child => Z.pos child <= Int.max_signed) children ->
  private_wait_cell (mapping w) dst -> private_wait_cell (mapping w) (errno_cell p) ->
  wait_oracle_at jm h -> app_pred (wait_resources dst old (errno_cell p) err h R) (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists reply e final,
    wait_reply Int.mone reply e /\
    ((event = WaitFailed 4 /\ reply = None /\ e = eintr) \/
     (exists child code, In child children /\ reply = Some (child, ExitedWith code) /\
        event = Reaped child (wait_word (ExitedWith code)))) /\
    PTree.get pid (processes (timed_process_host (file_timed_host after))) = Some
      (process (parent_pid p) (errno_cell p)
        (Running (Returnstate (Vint (pid_of reply)) cont (m_dry final)))) /\
    registered_children (timed_process_host (file_timed_host after)) pid
      (match reply with Some (child, _) => remove Pos.eq_dec child children | None => children end) /\
    wait_oracle_at final (wait_attempt Int.mone reply e :: h) /\
    app_pred (wait_resources dst (result_status reply old) (errno_cell p) e
      (wait_attempt Int.mone reply e :: h) R) (m_phi final).
Proof.
  cbn zeta. intros Present At Import Normal Registered Nonempty Fits StatusPrivate ErrnoPrivate History Owned Step.
  unfold at_first_waitpid, at_waitpid in At.
  destruct (linux_file_waitpid_realizes_contract w now sleeps out pid p archived jm Int.mone
    (Vptr status Ptrofs.zero) old err h R MainReapEntry.wait_sig MainReapEntry.wait_types tint cc_default
    (wait_reply_cont (reap_caller_cont k ve te count) Int.mone (Vptr status Ptrofs.zero)) event after
    Present At Import Normal (registered_children_fit _ _ _ Registered Fits) StatusPrivate ErrnoPrivate History Owned Step)
    as (reply & e & final & Outcome & Good & -> & _ & History' & Owned').
  exists reply, e, final. split; [exact Good |]. split.
  - eapply wait_any_uses_registered_child; eassumption.
  - cbn [timed_process_host file_timed_host]. split; [apply PTree.gss |]. split.
    + eapply wait_removes_registered_child; eassumption.
    + now split.
Qed.
