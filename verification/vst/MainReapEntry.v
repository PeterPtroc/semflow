From Coq Require Relation_Operators.
From VST.floyd Require Import proofauto.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSequential ProcessSleep ProcessWritev WaitOracle.
From SemFlow Require ClightControl ClightLocal MainMmap ProcessLinuxFile ProgramLink.

Local Open Scope logic.
Local Open Scope Z_scope.

Definition reap_symbol := MainMmap.main_rename _reap.
Definition linked_reap := ProgramLink.rename_func MainMmap.main_rename f_reap.
Local Definition wait_types := [tint; tptr tint; tint].
Local Definition wait_sig := mksignature [AST.Xint; AST.Xptr; AST.Xint] AST.Xint cc_default.
Local Definition wait_external : Clight.fundef := External (EF_external "waitpid" wait_sig) wait_types tint cc_default.
Local Definition wait_temps wanted dst :=
  PTree.set _status dst (PTree.set _expected (Vint wanted) (create_undef_temps (fn_temps linked_reap))).
Local Definition wait_arguments := [Etempvar _expected tint; Etempvar _status (tptr tint); Econst_int Int.zero tint].
Local Definition wait_loop_body :=
  match fn_body linked_reap with Ssequence (Sloop body _) _ => body | _ => Sskip end.
Local Definition wait_loop_test :=
  match fn_body linked_reap with Ssequence (Sloop _ test) _ => test | _ => Sskip end.
Local Definition reap_return :=
  match fn_body linked_reap with Ssequence _ ret => ret | _ => Sskip end.
Local Definition save_wait_pid := Sset _pid (Etempvar _t'3 tint).
Local Definition wait_call_stmt :=
  Scall (Some _t'3) (Evar _waitpid (Tfunction wait_types tint cc_default)) wait_arguments.
Local Definition wait_loop_cont k := Kloop1 wait_loop_body wait_loop_test (Kseq reap_return k).
Definition wait_dispatch_cont k te :=
  Kcall (Some _t'3) linked_reap empty_env te (Kseq save_wait_pid (wait_loop_cont k)).
Definition wait_reply_cont k wanted dst := wait_dispatch_cont k (wait_temps wanted dst).
Definition at_waitpid_with_temps k te wanted dst m :=
  wait_call wait_sig wait_types tint cc_default wanted dst (wait_dispatch_cont k te) m.
Definition at_waitpid k wanted dst m := at_waitpid_with_temps k (wait_temps wanted dst) wanted dst m.
Definition at_wait_loop k te m :=
  State linked_reap (Sloop wait_loop_body wait_loop_test) (Kseq reap_return k) empty_env te m.
Definition at_reap k wanted dst m := Callstate (Internal linked_reap) [Vint wanted; dst] k m.

Local Lemma linked_waitpid_symbol :
  match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) _waitpid = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some wait_external
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control step := ClightControl.next_control step.

(* The same loop entry is used for the initial attempt and an EINTR retry. *)
Theorem wait_loop_control program k te wanted dst :
  ProgramLink.linked = Some program -> isptr dst ->
  te ! _expected = Some (Vint wanted) -> te ! _status = Some dst ->
  ClightControl.control_path (globalenv program)
    (at_wait_loop k te) (at_waitpid_with_temps k te wanted dst).
Proof.
  intros Linked Pointer Target Status. pose proof linked_waitpid_symbol as Symbols.
  rewrite Linked in Symbols. destruct Symbols as (fn & Position & Function).
  unfold at_wait_loop. control ltac:(apply ClightLocal.step_loop).
  change wait_loop_body with (Ssequence wait_call_stmt save_wait_pid).
  control ltac:(apply ClightLocal.step_seq).
  unfold at_waitpid_with_temps, wait_call, syscall, wait_call_stmt, wait_dispatch_cont.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := wait_types) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference] | | exact Function | reflexivity]).
  - unfold wait_arguments, wait_types.
    eapply eval_Econs with (v1 := Vint wanted); [apply eval_Etempvar; exact Target | reflexivity |].
    eapply eval_Econs with (v1 := dst); [apply eval_Etempvar; exact Status | destruct dst; try contradiction; reflexivity |].
    eapply eval_Econs; [apply eval_Econst_int | reflexivity | constructor].
  - apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_wait_loop_requests_waitpid program k te wanted dst m :
  ProgramLink.linked = Some program -> isptr dst ->
  te ! _expected = Some (Vint wanted) -> te ! _status = Some dst ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (at_wait_loop k te m) (at_waitpid_with_temps k te wanted dst m).
Proof.
  intros Linked Pointer Target Status. exact (ClightControl.control_path_at _ _ _ m
    (wait_loop_control _ k _ _ _ Linked Pointer Target Status)).
Qed.

(* The wrapper has no stack locals. Its first call uses the original
   status pointer and waitpid options 0 in the linked translation unit. *)
Theorem reap_control program k wanted dst :
  ProgramLink.linked = Some program -> isptr dst ->
  ClightControl.control_path (globalenv program) (at_reap k wanted dst) (at_waitpid k wanted dst).
Proof.
  intros Linked Pointer. unfold at_reap.
  control ltac:(match goal with m : mem |- _ => apply ClightLocal.step_internal_function with
    (le := wait_temps wanted dst) (e := empty_env) (m1 := m) end;
    apply function_entry2_intro;
    [apply list_norepet_nil
    | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil
    | unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
    | apply alloc_variables_nil
    | reflexivity]).
  change (fn_body linked_reap) with (Ssequence (Sloop wait_loop_body wait_loop_test) reap_return).
  control ltac:(apply ClightLocal.step_seq).
  apply wait_loop_control; try assumption; unfold wait_temps;
    [rewrite PTree.gso by discriminate |]; apply PTree.gss.
Qed.

Theorem linked_reap_requests_waitpid program k wanted dst m :
  ProgramLink.linked = Some program -> isptr dst ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (at_reap k wanted dst m) (at_waitpid k wanted dst m).
Proof.
  intros Linked Pointer. exact (ClightControl.control_path_at _ _ _ m (reap_control _ k wanted _ Linked Pointer)).
Qed.

(* Schedule the entire read-only prefix using the shared-view transport
   already used for linked calls, preserving the caller's memory image. *)
Theorem linked_reap_reaches_waitpid program w pid p k wanted dst m now sleeps out :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p -> life p = Running (at_reap k wanted dst m) ->
  import_shared (mapping w) m = Some m -> isptr dst ->
  ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life w pid p (Running (at_waitpid k wanted dst m))) now sleeps) out).
Proof.
  intros Linked Idle Present Live Synced Pointer.
  apply ProcessLinuxFile.ordinary_c_steps_schedule_with_file with (program := program); [exact Linked | exact Idle |].
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ (mapping w)
    (linked_reap_requests_waitpid program k wanted dst m Linked Pointer) Synced) as Path.
  pose proof (ordinary_view_path_schedules _ pid _ _ Path w p Present Live eq_refl) as Scheduled.
  unfold install_view in Scheduled. destruct w. exact Scheduled.
Qed.
