From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import ClightControl Ipc IpcClight ProcessCore ProcessReadOnly ProcessSleep ProcessWritev
  SemopMemory SemopOracle SysV.
From SemFlow Require ClightLocal ConfigNumberEntry IpcCreateInit MainReapReturn ProcessLinuxFile ProcessSequential ProgramLink ScalarStore WaitOracle WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.

Definition linked_apply := ProgramLink.rename_func IpcCreateInit.ipc_global f_apply.

Theorem linked_apply_symbol :
  match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) (IpcCreateInit.ipc_global _apply) = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some (Internal linked_apply)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Definition apply_types := [tint; tptr t_sembuf; tulong].
Local Definition apply_signature := mksignature [AST.Xint; AST.Xptr; AST.Xlong] AST.Xint cc_default.
Local Definition semop_external : Clight.fundef := External (EF_external "semop"%string apply_signature) apply_types tint cc_default.
Local Definition apply_body := match fn_body linked_apply with Ssequence (Sloop body _) _ => body | _ => Sskip end.
Local Definition apply_test := match fn_body linked_apply with Ssequence (Sloop _ test) _ => test | _ => Sskip end.
Local Definition apply_return := Sreturn (Some (Etempvar _result tint)).
Local Definition save_result := Sset _result (Etempvar _t'3 tint).
Local Definition call_semop := Scall (Some _t'3) (Evar _semop (Tfunction apply_types tint cc_default))
  [Etempvar _semid tint; Etempvar _changes (tptr t_sembuf); Etempvar _count tulong].
Local Definition loop_cont k := Kloop1 apply_body apply_test (Kseq apply_return k).
Definition apply_dispatch_cont k te := Kcall (Some _t'3) linked_apply empty_env te (Kseq save_result (loop_cont k)).
Definition at_apply_semop k te sid changes count m :=
  semop_call apply_signature apply_types tint cc_default sid changes count (apply_dispatch_cont k te) m.
Local Definition at_apply_loop k te m :=
  State linked_apply (Sloop apply_body apply_test) (Kseq apply_return k) empty_env te m.
Local Definition apply_temps sid changes count := PTree.set _count (Vlong (Int64.repr count))
  (PTree.set _changes changes (PTree.set _semid (Vint sid) (create_undef_temps (fn_temps linked_apply)))).
Definition at_ipc_apply k sid changes count m :=
  Callstate (Internal linked_apply) [Vint sid; changes; Vlong (Int64.repr count)] k m.
Definition apply_operands te sid changes count :=
  te ! _semid = Some (Vint sid) /\ te ! _changes = Some changes /\ te ! _count = Some (Vlong (Int64.repr count)).

Local Lemma linked_semop_symbol :
  match ProgramLink.linked with Some program => exists fn,
    Genv.find_symbol (globalenv program) _semop = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some semop_external
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control next := eapply Relation_Operators.rt1n_trans; [split; [next | reflexivity] |].
Local Ltac temp_lookup := apply eval_Etempvar; cbn [set_opttemp];
  repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); try assumption; try reflexivity.

Lemma apply_loop_path program k te sid changes count :
  ProgramLink.linked = Some program -> isptr changes -> apply_operands te sid changes count ->
  control_path (globalenv program) (at_apply_loop k te) (at_apply_semop k te sid changes count).
Proof.
  intros Linked Pointer (Sid & Changes & Count).
  pose proof linked_semop_symbol as Symbols. rewrite Linked in Symbols. destruct Symbols as (fn & Position & Function).
  unfold at_apply_loop. next_control ltac:(apply ClightLocal.step_loop).
  change apply_body with (Ssequence call_semop save_result). next_control ltac:(apply ClightLocal.step_seq).
  unfold call_semop.
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := apply_types) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference] | | exact Function | reflexivity]).
  - eapply eval_Econs with (v1 := Vint sid); [temp_lookup | reflexivity |].
    eapply eval_Econs with (v1 := changes); [temp_lookup | destruct changes; try contradiction; reflexivity |].
    eapply eval_Econs with (v1 := Vlong (Int64.repr count)); [temp_lookup | reflexivity | constructor].
  - apply Relation_Operators.rt1n_refl.
Qed.

Local Lemma linked_apply_loop_requests_semop program k te sid changes count m :
  ProgramLink.linked = Some program -> isptr changes -> apply_operands te sid changes count ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (at_apply_loop k te m)
    (at_apply_semop k te sid changes count m).
Proof. intros. apply control_path_at. now apply apply_loop_path. Qed.

Theorem apply_request_path program k sid changes count :
  ProgramLink.linked = Some program -> isptr changes ->
  control_path (globalenv program) (at_ipc_apply k sid changes count)
    (at_apply_semop k (apply_temps sid changes count) sid changes count).
Proof.
  intros Linked Pointer. unfold at_ipc_apply.
  next_control ltac:(eapply ClightLocal.step_internal_function with
    (le := apply_temps sid changes count) (e := empty_env);
    apply function_entry2_intro; [apply list_norepet_nil
    | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil
    | unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
    | apply alloc_variables_nil | reflexivity]).
  change (fn_body linked_apply) with (Ssequence (Sloop apply_body apply_test) apply_return).
  next_control ltac:(apply ClightLocal.step_seq).
  apply apply_loop_path; try assumption.
  unfold apply_operands, apply_temps. repeat split;
    repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity.
Qed.

Theorem linked_apply_requests_semop program k sid changes count m :
  ProgramLink.linked = Some program -> isptr changes ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (at_ipc_apply k sid changes count m)
    (at_apply_semop k (apply_temps sid changes count) sid changes count m).
Proof. intros. apply control_path_at. now apply apply_request_path. Qed.

Local Definition fail_test := Ebinop Cop.Oeq (Etempvar _result tint)
  (Eunop Oneg (Econst_int Int.one tint) tint) tint.
Local Definition read_errno := Sset _t'4 (Ederef (Etempvar _t'2 (tptr tint)) tint).
Local Definition compare_errno := Sset _t'1 (Ecast (Ebinop Cop.Oeq (Etempvar _t'4 tint)
  (Econst_int (Int.repr 4) tint) tint) tbool).
Local Definition set_retry := Ssequence (ConfigNumberEntry.number_errno_stmt _t'2)
  (Ssequence read_errno compare_errno).
Local Definition clear_retry := Sset _t'1 (Econst_int Int.zero tint).
Local Definition retry_branch := Sifthenelse (Etempvar _t'1 tint) Sskip Sbreak.
Local Definition test_cont k := Kloop2 apply_body apply_test (Kseq apply_return k).
Definition after_apply_reply k te r m := Returnstate (Vint r) (apply_dispatch_cont k te) m.
Definition apply_retry r err := andb (Int.eq r Int.mone) (Int.eq err (Int.repr 4)).
Definition after_apply_route k sid changes count m r err s :=
  if apply_retry r err then exists te,
    apply_operands te sid changes count /\ s = at_apply_semop k te sid changes count m
  else s = Returnstate (Vint r) k m.

Local Lemma apply_test_code : apply_test = Ssequence (Sifthenelse fail_test set_retry clear_retry) retry_branch.
Proof. reflexivity. Qed.

Local Ltac ordinary next := eapply Relation_Operators.rt1n_trans;
  [apply MainReapReturn.ReplyLocal; split;
    [let m := fresh "memory" in let h := fresh "guard" in intros m h; next | split; intro; split; reflexivity] |].
Local Ltac preserve_operands Params :=
  unfold apply_operands; repeat split; repeat (rewrite PTree.gso by discriminate);
  first [exact (proj1 Params) | exact (proj1 (proj2 Params)) | exact (proj2 (proj2 Params))].

Definition apply_guard ep r err m := Int.eq r Int.mone = true -> Mem.loadv Mint32 m ep = Some (Vint err).
Definition apply_route k sid changes count r err (s : ClightControl.control) :=
  if apply_retry r err then exists te,
    apply_operands te sid changes count /\ s = at_apply_semop k te sid changes count
  else s = Returnstate (Vint r) k.

Theorem apply_reply_path program ep k te sid changes count r err :
  ProgramLink.linked = Some program -> is_call_cont k -> isptr changes -> apply_operands te sid changes count ->
  exists next, MainReapReturn.errno_control_path (globalenv program) ep (apply_guard ep r err)
    (after_apply_reply k te r) next /\ apply_route k sid changes count r err next.
Proof.
  intros Linked Caller Ptr Operands.
  set (ge := globalenv program) in *.
  set (saved := PTree.set _result (Vint r) (PTree.set _t'3 (Vint r) te)).
  assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  assert (Test : forall m, @Clight.eval_expr ge empty_env saved m fail_test (Val.of_bool (Int.eq r Int.mone))).
  { intro m. unfold fail_test, saved. eapply eval_Ebinop with (v1 := Vint r) (v2 := Vint Int.mone).
    - temp_lookup.
    - eapply eval_Eunop with (v1 := Vint Int.one); [constructor | reflexivity].
    - reflexivity. }
  assert (Route : forall te' again,
    apply_operands te' sid changes count -> te' ! _result = Some (Vint r) -> te' ! _t'1 = Some (Val.of_bool again) ->
    apply_retry r err = again -> exists next,
      MainReapReturn.errno_control_path ge ep (apply_guard ep r err)
        (State linked_apply retry_branch (test_cont k) empty_env te') next /\
      apply_route k sid changes count r err next).
  { intros te' again Params Result Retry Agree. unfold apply_route. rewrite Agree. destruct again.
    - exists (at_apply_semop k te' sid changes count). split; [|eauto].
      unfold retry_branch. ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
        [temp_lookup | reflexivity]).
      ordinary ltac:(apply ClightLocal.step_skip_loop2).
      apply MainReapReturn.pure_errno_path. now apply apply_loop_path.
    - exists (Returnstate (Vint r) k). split; [|reflexivity].
      unfold retry_branch. ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
        [temp_lookup | reflexivity]).
      ordinary ltac:(apply ClightLocal.step_break_loop2). ordinary ltac:(apply ClightLocal.step_skip_seq).
      unfold apply_return. ordinary ltac:(eapply ClightLocal.step_return_1 with (v := Vint r) (v' := Vint r) (m' := memory);
        [temp_lookup | reflexivity | reflexivity]).
      rewrite Call. apply Relation_Operators.rt1n_refl. }
  assert (Prefix : MainReapReturn.errno_control_path ge ep (apply_guard ep r err) (after_apply_reply k te r)
    (State linked_apply (Sifthenelse fail_test set_retry clear_retry) (Kseq retry_branch (test_cont k)) empty_env saved)).
  { unfold after_apply_reply, apply_dispatch_cont, saved.
    ordinary ltac:(apply ClightLocal.step_returnstate). ordinary ltac:(apply ClightLocal.step_skip_seq).
    unfold save_result. ordinary ltac:(apply ClightLocal.step_set with (v := Vint r); temp_lookup).
    ordinary ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
    rewrite apply_test_code. ordinary ltac:(apply ClightLocal.step_seq). apply Relation_Operators.rt1n_refl. }
  destruct (Int.eq r Int.mone) eqn:Failed.
  - set (read := PTree.set _t'4 (Vint err) (PTree.set _t'2 ep saved)).
    set (again := Int.eq err (Int.repr 4)).
    set (final := PTree.set _t'1 (Val.of_bool again) read).
    assert (Params' : apply_operands final sid changes count).
    { unfold final, read, saved. preserve_operands Operands. }
    assert (Result' : final ! _result = Some (Vint r)).
    { unfold final, read, saved.
      rewrite (@PTree.gso val _result _t'1), (@PTree.gso val _result _t'4), (@PTree.gso val _result _t'2) by discriminate.
      apply PTree.gss. }
    assert (Retry' : final ! _t'1 = Some (Val.of_bool again)) by apply PTree.gss.
    assert (Agree' : apply_retry r err = again) by (unfold apply_retry; now rewrite Failed).
    destruct (Route final again Params' Result' Retry' Agree') as (next & Path & Routed).
    pose proof MainReapReturn.linked_errno_symbol as Symbol. rewrite Linked in Symbol.
    destruct Symbol as (fn & Position & Function).
    exists next. split; [|exact Routed].
    apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Prefix |].
    ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one); [apply Test | reflexivity]).
    unfold set_retry. ordinary ltac:(apply ClightLocal.step_seq).
    unfold ConfigNumberEntry.number_errno_stmt. ordinary ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := []) (tyres := tptr tint) (cconv := cc_default) (vargs := []);
      [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference] | apply eval_Enil | exact Function | reflexivity]).
    eapply Relation_Operators.rt1n_trans; [apply MainReapReturn.ReplyErrno|].
    ordinary ltac:(apply ClightLocal.step_returnstate). ordinary ltac:(apply ClightLocal.step_skip_seq).
    ordinary ltac:(apply ClightLocal.step_seq).
    unfold read_errno. ordinary ltac:(eapply ClightLocal.step_set with (v := Vint err);
      eapply MainReapReturn.evaluate_wait_errno with (ep := ep); [apply PTree.gss | apply guard; exact Failed]).
    ordinary ltac:(apply ClightLocal.step_skip_seq).
    unfold compare_errno. ordinary ltac:(apply ClightLocal.step_set with (v := Val.of_bool again);
      eapply eval_Ecast with (v1 := Val.of_bool again);
      [eapply eval_Ebinop with (v1 := Vint err) (v2 := Vint (Int.repr 4)); [temp_lookup | constructor | reflexivity]
      | unfold again; destruct (Int.eq err (Int.repr 4)); reflexivity]).
    ordinary ltac:(apply ClightLocal.step_skip_seq). exact Path.
  - set (final := PTree.set _t'1 (Vint Int.zero) saved).
    assert (Params' : apply_operands final sid changes count).
    { unfold final, saved. preserve_operands Operands. }
    assert (Result' : final ! _result = Some (Vint r)).
    { unfold final, saved. rewrite (@PTree.gso val _result _t'1) by discriminate. apply PTree.gss. }
    assert (Retry' : final ! _t'1 = Some (Val.of_bool false)) by apply PTree.gss.
    assert (Agree' : apply_retry r err = false) by (unfold apply_retry; now rewrite Failed).
    destruct (Route final false Params' Result' Retry' Agree') as (next & Path & Routed).
    exists next. split; [|exact Routed].
    apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Prefix |].
    ordinary ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero); [apply Test | reflexivity]).
    unfold clear_retry. ordinary ltac:(apply ClightLocal.step_set with (v := Vint Int.zero); constructor).
    ordinary ltac:(apply ClightLocal.step_skip_seq). exact Path.
Qed.

Local Lemma apply_test_routes program w pid p k te sid changes count m r err :
  ProgramLink.linked = Some program -> is_call_cont k -> isptr changes -> apply_operands te sid changes count ->
  (Int.eq r Int.mone = true -> Mem.loadv Mint32 m (errno_cell p) = Some (Vint err)) ->
  exists next, readonly_c_steps (globalenv program) pid p w (after_apply_reply k te r m) next /\
    after_apply_route k sid changes count m r err next.
Proof.
  intros Linked Caller Ptr Operands Load.
  destruct (apply_reply_path program (errno_cell p) k te sid changes count r err Linked Caller Ptr Operands)
    as (s & Path & Route).
  exists (s m). split; [exact (MainReapReturn.errno_control_path_at _ _ _ _ _ _ _ _ Path Load)|].
  unfold apply_route in Route. unfold after_apply_route. destruct (apply_retry r err).
  - destruct Route as (te' & Params & Eq). exists te'. split; [exact Params|exact (f_equal (fun c : ClightControl.control => c m) Eq)].
  - exact (f_equal (fun c : ClightControl.control => c m) Route).
Qed.

Local Lemma apply_retry_result p before result raw after e :
  errno_after_semop p before result raw after ->
  apply_retry (Int.repr (semop_code result)) (semop_error result e raw) =
  match result with Interrupted => true | _ => false end.
Proof.
  intro Effect. destruct result.
  - reflexivity.
  - destruct Effect as [-> _]. reflexivity.
  - cbn [apply_retry semop_code semop_error].
    change (Int.eq (Int.repr raw) (Int.repr 4) = false).
    apply Int.eq_false. intro Equal.
    pose proof (semop_failure_errno_matches_interruption p before Rejected raw after Effect ltac:(discriminate)) as Retry.
    specialize (proj1 Retry Equal) as Impossible. discriminate.
Qed.

Definition apply_outcome k sid ptr count m result error next :=
  match result with
  | Interrupted => exists te, apply_operands te sid ptr count /\
      next = at_apply_semop k te sid ptr count m /\ error = Int.repr 4
  | _ => let r := semop_code result in
    next = Returnstate (Vint (Int.repr r)) k m /\ Ipc.final_result r error
  end.

(* Consume one scheduled reply. Only an interruption goes back to semop,
   with the same id, address and length. Every other reply returns to k. *)
Theorem linked_apply_attempt program w now sleeps out pid p k te archived jm sh sid b ofs batch e h F event after :
  let ptr := Vptr b ofs in let count := Zlength batch in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_apply_semop k te sid ptr count archived) ->
  apply_operands te sid ptr count ->
  import_shared (mapping w) archived = Some (m_dry jm) ->
  readable_share sh -> Ipc.request_good batch -> Forall delta_fits batch ->
  WaitOracle.private_wait_cell (mapping w) (errno_cell p) ->
  semop_oracle_at jm h -> app_pred (semop_resources sh batch ptr (errno_cell p) e h F) (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists result before values adj raw final next,
    let r := semop_code result in let e' := semop_error result e raw in
    let history' := Ipc.attempt sid batch r e' :: h in
    event = SemopEnded batch result /\
    semaphore_set w = Some (sid, before) /\ semop_finish batch before (adjustment w pid) result values adj /\
    ProcessLinuxFile.linux_file_c_steps pid after
      (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p (Running next)) now sleeps) out) /\
    apply_outcome k sid ptr count (m_dry final) result e' next /\
    import_shared (mapping w) (m_dry final) = Some (m_dry final) /\
    semop_oracle_at final history' /\ app_pred (semop_resources sh batch ptr (errno_cell p) e' history' F) (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Caller Found RunningAt Operands Import Read Range Valid Private Oracle Resources Step.
  destruct (linux_file_semop_realizes_contract w now sleeps out pid p archived jm sh sid b ofs batch e h F
    apply_signature apply_types tint cc_default (apply_dispatch_cont k te) event after
    Found RunningAt Import Read Range Valid Private Oracle Resources Step)
    as (result & before & values & adj & raw & final & -> & Good & Sid & Finish & Effect & -> & Synced & History & Own).
  set (base := after_semop w pid sid values adj).
  set (r := Int.repr (semop_code result)).
  set (error := semop_error result e raw) in *.
  set (reply := after_apply_reply k te r (m_dry final)).
  set (resumed := update_life base pid p (Running reply)).
  set (proc := process (parent_pid p) (errno_cell p) (Running reply)).
  assert (Load : Mem.loadv Mint32 (m_dry final) (errno_cell p) = Some (Vint error)).
  { assert (Cell : app_pred (Ipc.errno_at (errno_cell p) error * VST.msl.seplog.TT) (m_phi final)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold semop_resources. cancel. }
    exact (ScalarStore.load_owned_scalar final tint Mint32 (errno_cell p) (Vint error) _ (Vint error)
      eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Cell). }
  destruct (apply_test_routes program resumed pid proc k te sid (Vptr b ofs) (Zlength batch) (m_dry final) r error
    Linked Caller I Operands (fun _ => Load)) as (next & Path & Route).
  pose proof (readonly_c_path_schedules _ _ _ _ _ _ Path resumed proc (mapping w)
    eq_refl (PTree.gss _ _ _) eq_refl eq_refl Synced) as Scheduled.
  unfold ProcessSequential.install_view, resumed, proc, update_life, base, replace_processes in Scheduled.
  cbn in Scheduled. rewrite PTree.set2 in Scheduled.
  exists result, before, values, adj, raw, final, next.
  cbn zeta. split; [reflexivity |]. split; [exact Sid |]. split; [exact Finish |]. split.
  - eapply ProcessLinuxFile.ordinary_c_steps_schedule_with_file; [exact Linked | exact Idle | exact Scheduled].
  - split; [|exact (conj Synced (conj History Own))].
    unfold after_apply_route in Route.
    pose proof (apply_retry_result p (m_dry jm) result raw (m_dry final) e Effect) as Retry.
    fold r error in Retry. rewrite Retry in Route.
    destruct result; cbn [apply_outcome].
    + split; [exact Route |]. split; [exact Good | discriminate].
    + destruct Route as (te' & Params & ->). exists te'.
      split; [exact Params |]. split; [reflexivity |]. destruct Effect as [-> _]. reflexivity.
    + split; [exact Route |]. split; [exact Good | intros _ Equal].
      change (Int.repr raw = Int.repr 4) in Equal.
      pose proof (semop_failure_errno_matches_interruption p (m_dry jm) Rejected raw (m_dry final)
        Effect ltac:(discriminate)) as RejectedCode.
      specialize (proj1 RejectedCode Equal) as Impossible. discriminate.
Qed.

(* Regression: a model rejection must not become EINTR after int conversion. *)
Example wrapped_eintr_cannot_be_a_rejection p m m' :
  ~ errno_after_semop p m Rejected (4 + Int.modulus) m'.
Proof.
  intros (Range & _ & _). change (0 < 4294967300 <= 2147483647) in Range. lia.
Qed.
