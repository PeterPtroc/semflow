From Coq Require Import Operators_Properties.
From Coq Require Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainWait MainReapEntry ProcessCore ProcessReadOnly ProcessSequential ProcessSleep ProcessWritev WaitOracle WaitStatus.
From SemFlow Require ClightControl ClightLocal ConfigNumberEntry ProcessLinuxFile ProgramLink ScalarStore WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Definition code := linked_reap.
Local Definition errno_expr := Ederef (Etempvar _t'2 (tptr tint)) tint.
Local Definition read_errno := Sset _t'4 errno_expr.
Local Definition compare_errno := Sset _t'1 (Ecast (Ebinop Cop.Oeq (Etempvar _t'4 tint)
  (Econst_int eintr tint) tint) tbool).
Local Definition errno_test := Ssequence (ConfigNumberEntry.number_errno_stmt _t'2)
  (Ssequence read_errno compare_errno).
Local Definition skip_errno := Sset _t'1 (Econst_int Int.zero tint).
Local Definition failed_wait_test := Ebinop Cop.Oeq (Etempvar _pid tint)
  (Eunop Oneg (Econst_int Int.one tint) tint) tint.
Local Definition retry_test := Sifthenelse (Etempvar _t'1 tint) Sskip Sbreak.
Local Definition test_cont k := Kloop2 MainReapEntry.wait_loop_body MainReapEntry.wait_loop_test
  (Kseq MainReapEntry.reap_return k).
Local Definition wait_values te reply := PTree.set _pid (Vint (pid_of reply)) (PTree.set _t'3 (Vint (pid_of reply)) te).
Definition after_wait_reply k te reply m := Returnstate (Vint (pid_of reply)) (wait_dispatch_cont k te) m.
Definition reap_retry (reply : WaitResult) err := match reply with Some _ => false | None => Int.eq err eintr end.
Definition after_reap_route k wanted dst m reply err s :=
  if reap_retry reply err then exists te,
    te ! _expected = Some (Vint wanted) /\ te ! _status = Some dst /\
    s = at_waitpid_with_temps k te wanted dst m
  else s = Returnstate (Vint (pid_of reply)) k m.

Local Lemma retry_test_code : MainReapEntry.wait_loop_test =
  Ssequence (Sifthenelse failed_wait_test errno_test skip_errno) retry_test.
Proof. reflexivity. Qed.

Local Lemma linked_errno_symbol :
  match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) ___errno_location = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some ConfigNumberEntry.number_errno_external
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Inductive errno_control_step ge ep P : ClightControl.control -> ClightControl.control -> Prop :=
| ReplyLocal s t : ClightControl.guarded_step ge P s t -> errno_control_step ge ep P s t
| ReplyErrno k : errno_control_step ge ep P (Callstate ConfigNumberEntry.number_errno_external [] k) (Returnstate ep k).

Definition errno_control_path ge ep P := Relation_Operators.clos_refl_trans_1n _ (errno_control_step ge ep P).

Local Ltac control rule :=
  eapply Relation_Operators.rt1n_trans;
    [apply ReplyLocal; split; [let m := fresh "memory" in let h := fresh "guard" in intros m h; rule
     | split; intro; split; reflexivity] |].

Local Lemma pure_errno_path ge ep P s t : ClightControl.control_path ge s t -> errno_control_path ge ep P s t.
Proof.
  intro Path. apply (ClightControl.control_path_guard _ P) in Path.
  induction Path as [s|s mid t Step Tail IH]; [constructor|].
  eapply Relation_Operators.rt1n_trans; [apply ReplyLocal; exact Step|exact IH].
Qed.

Lemma errno_control_path_at ge pid p w P s t m :
  errno_control_path ge (errno_cell p) P s t -> P m -> readonly_c_steps ge pid p w (s m) (t m).
Proof.
  intros Path Holds. induction Path as [s|s mid t Step Tail IH]; [constructor|].
  eapply Relation_Operators.rt1n_trans; [|exact IH]. destruct Step as [s mid (Move & Source & Target)|k].
  - split; [now rewrite (proj1 (Source m)), (proj1 (Target m))|].
    apply ReduceC; [eapply ClightLocal.ordinary_step_has_local_source|]; exact (Move m Holds).
  - split; [reflexivity|apply ReduceErrno].
Qed.

Local Lemma control_steps_are_readonly ge w pid p before after :
  ProcessLinuxFile.unchanged_c_steps ge before after -> readonly_c_steps ge pid p w before after.
Proof.
  induction 1 as [s | s mid t (Step & Same) Tail IH]; [apply Relation_Operators.rt1n_refl |].
  eapply Relation_Operators.rt1n_trans; [|exact IH]. split; [exact Same |].
  apply ReduceC; [eapply ClightLocal.ordinary_step_has_local_source; exact Step | exact Step].
Qed.

Local Lemma evaluate_wait_result_test ge te m r :
  @Clight.eval_expr ge empty_env (wait_values te r) m failed_wait_test (Val.of_bool (Int.eq (pid_of r) Int.mone)).
Proof.
  unfold failed_wait_test. eapply eval_Ebinop with (v1 := Vint (pid_of r)) (v2 := Vint Int.mone).
  - apply eval_Etempvar, PTree.gss.
  - eapply eval_Eunop with (v1 := Vint Int.one); [apply eval_Econst_int | reflexivity].
  - reflexivity.
Qed.

Local Lemma evaluate_wait_errno ge te m ep err :
  te ! _t'2 = Some ep -> Mem.loadv Mint32 m ep = Some (Vint err) ->
  @Clight.eval_expr ge empty_env te m errno_expr (Vint err).
Proof.
  intros Cell Load. unfold errno_expr.
  destruct ep as [| | | | |b pos]; try discriminate.
  eapply eval_Elvalue with (loc := b) (ofs := pos) (bf := Full).
  - apply eval_Ederef, eval_Etempvar. exact Cell.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load].
Qed.

Definition reply_guard ep (reply : WaitResult) err (m : mem) := reply = None ->
  Mem.loadv Mint32 m ep = Some (Vint err).

Definition reply_route k wanted dst reply err (s : ClightControl.control) :=
  if reap_retry reply err then exists te,
    te ! _expected = Some (Vint wanted) /\ te ! _status = Some dst /\ s = at_waitpid_with_temps k te wanted dst
  else s = Returnstate (Vint (pid_of reply)) k.

Theorem route_reap_control program ep k te wanted dst reply err :
  ProgramLink.linked = Some program -> is_call_cont k -> isptr dst ->
  te ! _expected = Some (Vint wanted) -> te ! _status = Some dst ->
  wait_reply wanted reply err ->
  exists s, errno_control_path (globalenv program) ep (reply_guard ep reply err) (after_wait_reply k te reply) s /\
    reply_route k wanted dst reply err s.
Proof.
  intros Linked Caller Pointer Wanted Status Good.
  set (ge := globalenv program) in *.
  pose proof (fun m => evaluate_wait_result_test ge te m reply) as Test.
  assert (CallCont : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  assert (forall m bit, Cop.bool_val (Val.of_bool bit) tint m = Some bit) as Truth by (intros m []; reflexivity).
  set (le := wait_values te reply) in Test.
  assert (BeforeFinish : forall (current : temp_env) (again : bool),
    reap_retry reply err = again ->
    current ! _expected = Some (Vint wanted) -> current ! _status = Some dst ->
    current ! _pid = Some (Vint (pid_of reply)) -> current ! _t'1 = Some (Val.of_bool again) ->
    exists next,
      errno_control_path ge ep (reply_guard ep reply err) (State code retry_test (test_cont k) empty_env current) next /\
      reply_route k wanted dst reply err next).
  { intros current again Branch Target Array Ret Retry.
    unfold reply_route. rewrite Branch. destruct again.
    - exists (at_waitpid_with_temps k current wanted dst). split; [|eauto].
      unfold retry_test. control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Val.of_bool true);
        [apply eval_Etempvar; exact Retry | apply Truth]).
      control ltac:(apply ClightLocal.step_skip_loop2).
      apply pure_errno_path. apply wait_loop_control; assumption.
    - exists (Returnstate (Vint (pid_of reply)) k). split; [|reflexivity].
      unfold retry_test. control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Val.of_bool false);
        [apply eval_Etempvar; exact Retry | apply Truth]).
      control ltac:(apply ClightLocal.step_break_loop2).
      control ltac:(apply ClightLocal.step_skip_seq).
      change MainReapEntry.reap_return with (Sreturn (Some (Etempvar _pid tint))).
      control ltac:(match goal with m : mem |- _ => eapply ClightLocal.step_return_1 with
        (v := Vint (pid_of reply)) (v' := Vint (pid_of reply)) (m' := m) end;
        [apply eval_Etempvar; exact Ret | reflexivity | reflexivity]).
      rewrite CallCont. apply Relation_Operators.rt1n_refl. }
  assert (Prefix : errno_control_path ge ep (reply_guard ep reply err) (after_wait_reply k te reply)
    (State code (Sifthenelse failed_wait_test errno_test skip_errno) (Kseq retry_test (test_cont k)) empty_env le)).
  { unfold after_wait_reply, wait_dispatch_cont, le, wait_values.
    control ltac:(apply ClightLocal.step_returnstate). control ltac:(apply ClightLocal.step_skip_seq).
    control ltac:(unfold MainReapEntry.save_wait_pid; apply ClightLocal.step_set with (v := Vint (pid_of reply));
      apply eval_Etempvar, PTree.gss).
    control ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
    rewrite retry_test_code. control ltac:(apply ClightLocal.step_seq). apply Relation_Operators.rt1n_refl. }
  assert (Target : le ! _expected = Some (Vint wanted)) by (unfold le, wait_values; now rewrite !PTree.gso by discriminate).
  assert (Array : le ! _status = Some dst) by (unfold le, wait_values; now rewrite !PTree.gso by discriminate).
  assert (Ret : le ! _pid = Some (Vint (pid_of reply))) by (unfold le, wait_values; apply PTree.gss).
  pose proof (pids_distinguish_error wanted reply err Good) as Failed.
  destruct reply as [[child why]|].
  - set (current := PTree.set _t'1 (Vint Int.zero) le).
    assert (NoError : Int.eq (pid_of (Some (child, why))) Int.mone = false).
    { apply Int.eq_false. intro Equal. apply Failed in Equal. discriminate. }
    rewrite NoError in Test.
    destruct (BeforeFinish current false eq_refl
      ltac:(unfold current; now rewrite PTree.gso by discriminate)
      ltac:(unfold current; now rewrite PTree.gso by discriminate)
      ltac:(unfold current; now rewrite PTree.gso by discriminate) (PTree.gss _ _ _)) as (next & Path & Route).
    exists next. split; [|exact Route].
    apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Prefix |].
    control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero); [apply Test | reflexivity]).
    control ltac:(unfold skip_errno; apply ClightLocal.step_set with (v := Vint Int.zero); apply eval_Econst_int).
    control ltac:(apply ClightLocal.step_skip_seq). exact Path.
  - pose proof linked_errno_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Position & Function).
    change (forall m, @Clight.eval_expr ge empty_env le m failed_wait_test (Vint Int.one)) in Test.
    set (read := PTree.set _t'4 (Vint err) (PTree.set _t'2 ep le)).
    set (again := Int.eq err eintr).
    set (current := PTree.set _t'1 (Val.of_bool again) read).
    destruct (BeforeFinish current again eq_refl
      ltac:(unfold current, read; now rewrite !PTree.gso by discriminate)
      ltac:(unfold current, read; now rewrite !PTree.gso by discriminate)
      ltac:(unfold current, read; now rewrite !PTree.gso by discriminate) (PTree.gss _ _ _)) as (next & Path & Route).
    exists next. split; [|exact Route].
    apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Prefix |].
    control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one); [apply Test | reflexivity]).
    unfold errno_test. control ltac:(apply ClightLocal.step_seq).
    unfold ConfigNumberEntry.number_errno_stmt. control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := []) (tyres := tptr tint) (cconv := cc_default) (vargs := []);
      [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference] | apply eval_Enil | exact Function | reflexivity]).
    eapply Relation_Operators.rt1n_trans; [apply ReplyErrno|].
    control ltac:(apply ClightLocal.step_returnstate). control ltac:(apply ClightLocal.step_skip_seq).
    control ltac:(apply ClightLocal.step_seq).
    control ltac:(unfold read_errno; apply ClightLocal.step_set with (v := Vint err);
      eapply evaluate_wait_errno with (ep := ep); [apply PTree.gss|match goal with H : reply_guard _ _ _ _ |- _ => exact (H eq_refl) end]).
    control ltac:(apply ClightLocal.step_skip_seq).
    control ltac:(unfold compare_errno; apply ClightLocal.step_set with (v := Val.of_bool again);
      eapply eval_Ecast with (v1 := Val.of_bool again);
      [eapply eval_Ebinop with (v1 := Vint err) (v2 := Vint eintr);
        [apply eval_Etempvar, PTree.gss | apply eval_Econst_int | reflexivity]
      | unfold again; destruct (Int.eq err eintr); reflexivity]).
    control ltac:(apply ClightLocal.step_skip_seq). exact Path.
Qed.

Local Lemma route_reap_test program w pid p k te wanted dst m reply err :
  ProgramLink.linked = Some program -> is_call_cont k -> isptr dst ->
  te ! _expected = Some (Vint wanted) -> te ! _status = Some dst ->
  wait_reply wanted reply err ->
  (reply = None -> Mem.loadv Mint32 m (errno_cell p) = Some (Vint err)) ->
  exists s, readonly_c_steps (globalenv program) pid p w (after_wait_reply k te reply m) s /\
    after_reap_route k wanted dst m reply err s.
Proof.
  intros Linked Caller Pointer Wanted Status Good Errno.
  destruct (route_reap_control _ (errno_cell p) _ _ _ _ _ _ Linked Caller Pointer Wanted Status Good) as (s & Path & Route).
  exists (s m). split; [exact (errno_control_path_at _ _ _ _ _ _ _ _ Path Errno)|].
  unfold reply_route in Route. unfold after_reap_route. destruct (reap_retry reply err).
  - destruct Route as (next & Target & Cell & Eq). exists next.
    exact (conj Target (conj Cell (f_equal (fun c : ClightControl.control => c m) Eq))).
  - exact (f_equal (fun c : ClightControl.control => c m) Route).
Qed.

Local Lemma wait_resources_load_errno jm dst old ep err hist R :
  app_pred (wait_resources dst old ep err hist R) (m_phi jm) ->
  Mem.loadv Mint32 (m_dry jm) ep = Some (Vint err).
Proof.
  intro Owned.
  set (Keep := (data_at Tsh tint old dst * (wait_history hist * R))%logic).
  assert (Frame : app_pred (data_at Tsh tint (Vint err) ep * Keep) (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold Keep, wait_resources, wait_cells, errno_at. cancel. }
  exact (ScalarStore.load_owned_scalar jm tint Mint32 ep (Vint err) Keep (Vint err)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Frame).
Qed.

(* Resume the linked wrapper from the post-call resources. The route
   preserves the same memory, file contents, and pending sleep queue. *)
Theorem linked_wait_reply_resumes program w pid p k te wanted dst jm reply err old hist R now sleeps out :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p -> life p = Running (after_wait_reply k te reply (m_dry jm)) ->
  import_shared (mapping w) (m_dry jm) = Some (m_dry jm) ->
  te ! _expected = Some (Vint wanted) -> te ! _status = Some dst ->
  wait_reply wanted reply err -> app_pred (wait_resources dst old (errno_cell p) err hist R) (m_phi jm) ->
  exists next,
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w pid p (Running next)) now sleeps) out) /\
    after_reap_route k wanted dst (m_dry jm) reply err next.
Proof.
  intros Linked Idle Call Present At Import Target Status Good Own.
  assert (Ptr : isptr dst).
  { unfold wait_resources, wait_cells in Own. exact (proj1 (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own)). }
  destruct (route_reap_test program w pid p k te wanted dst (m_dry jm) reply err
    Linked Call Ptr Target Status Good (fun _ => wait_resources_load_errno jm dst old (errno_cell p) err hist R Own))
    as (next & Path & Route).
  exists next. split; [|exact Route].
  apply ProcessLinuxFile.ordinary_c_steps_schedule_with_file with (program := program); [exact Linked | exact Idle |].
  pose proof (readonly_c_path_schedules _ _ _ _ _ _ Path w p (mapping w) eq_refl Present At eq_refl Import) as Scheduled.
  unfold install_view in Scheduled. destruct w. exact Scheduled.
Qed.

Theorem reap_reply_retries_only_eintr wanted reply err :
  wait_reply wanted reply err ->
  (reap_retry reply err = true <-> reply = None /\ err = eintr) /\
  (reap_retry reply err = false -> reply = None -> err = Int.repr 10).
Proof.
  destruct reply as [[child why]|]; cbn [reap_retry wait_reply eintr].
  - intros _. split; [split; [discriminate | intros [E _]; discriminate] | intros _; discriminate].
  - intros [-> | ->]; split; vm_compute; intuition congruence.
Qed.

(* Compose one actual waitpid event with the linked wrapper's continuation.
   The same theorem can be used after each finite EINTR retry. *)
Theorem linked_reap_attempt program w now sleeps out pid p k te wanted dst archived jm old err h R event after :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p -> life p = Running (at_waitpid_with_temps k te wanted dst archived) ->
  te ! _expected = Some (Vint wanted) -> te ! _status = Some dst ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  normal_zombies w -> wait_pids_fit w pid ->
  private_wait_cell (mapping w) dst -> private_wait_cell (mapping w) (errno_cell p) ->
  wait_oracle_at jm h -> app_pred (wait_resources dst old (errno_cell p) err h R) (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists reply e final next,
    wait_outcome w pid wanted err event reply e /\ wait_reply wanted reply e /\
    ProcessLinuxFile.linux_file_c_steps pid after
      (file_host (timed_host (update_life (wait_host_after w reply) pid p (Running next)) now sleeps) out) /\
    after_reap_route k wanted dst (m_dry final) reply e next /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\
    wait_oracle_at final (wait_attempt wanted reply e :: h) /\
    app_pred (wait_resources dst (result_status reply old) (errno_cell p) e
      (wait_attempt wanted reply e :: h) R) (m_phi final).
Proof.
  intros Linked Idle Caller Present At Target Status Import Normal Fit StatusPrivate ErrnoPrivate Oracle Own Step.
  destruct (linux_file_waitpid_realizes_contract w now sleeps out pid p archived jm wanted dst old err h R
    MainReapEntry.wait_sig MainReapEntry.wait_types tint cc_default (wait_dispatch_cont k te) event after
    Present At Import Normal Fit StatusPrivate ErrnoPrivate Oracle Own Step)
    as (reply & e & final & Observed & Good & -> & Current & History & Resources).
  set (base := wait_host_after w reply).
  set (returned := after_wait_reply k te reply (m_dry final)).
  set (updated := update_life base pid p (Running returned)).
  set (caller := process (parent_pid p) (errno_cell p) (Running returned)).
  assert (Map : mapping updated = mapping w) by (destruct reply as [[? ?]|]; reflexivity).
  destruct (linked_wait_reply_resumes program updated pid caller k te wanted dst final reply e
    (result_status reply old) (wait_attempt wanted reply e :: h) R now sleeps out
    Linked Idle Caller (PTree.gss _ _ _) eq_refl ltac:(now rewrite Map) Target Status Good Resources)
    as (next & Path & Route).
  assert (Final : update_life updated pid caller (Running next) = update_life base pid p (Running next)).
  { unfold updated, caller, update_life, replace_processes. cbn. now rewrite PTree.set2. }
  rewrite Final in Path. exists reply, e, final, next.
  exact (conj Observed (conj Good (conj Path (conj Route (conj Current (conj History Resources)))))).
Qed.
