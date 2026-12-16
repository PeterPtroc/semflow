From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainIpcReturn ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require ClightLocal IpcClight IpcCreateInit IpcMutexComposition MainMmap MainReapProducer ProcessLinuxFile ProgramLink
  TraceCall TraceEvent.

Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Local Definition main_code := MainMmap.linked_main.
Local Definition remove_symbol := MainMmap.main_rename _ipc_remove.
Definition ipc_remove_func := ProgramLink.rename_func IpcCreateInit.ipc_global IpcClight.f_ipc_remove.
Local Definition remove_types := [tint].
Local Definition set_remove_error :=
  match MainIpcReturn.after_children with
  | Ssequence (Slabel _ (Ssequence
      (Ssequence _ (Sifthenelse _ (Ssequence _ check) _)) _)) _ => check
  | _ => Sskip end.
Local Definition check_remove_error :=
  match MainIpcReturn.after_children with
  | Ssequence (Slabel _ (Ssequence _ check)) _ => check
  | _ => Sskip end.
Definition after_remove_cleanup :=
  match MainIpcReturn.after_children with Ssequence _ tail => tail | _ => Sskip end.

Local Definition main_cleanup_temps k le te b cap sid :=
  PTree.set _result (Vint Int.zero) (PTree.set _t'8 (Vint Int.zero)
    (PTree.set _t'23 (Vint sid) (MainIpcReturn.returned_temps k le te b cap sid))).
Definition main_remove_cont k le te b cap sid :=
  Kcall (Some _t'10) main_code le
    (PTree.set _t'22 (Vint sid) (PTree.set _t'21 (Vint sid) (main_cleanup_temps k le te b cap sid)))
    (Kseq set_remove_error (Kseq check_remove_error (Kseq after_remove_cleanup k))).
Definition at_main_ipc_remove k le te b cap sid m :=
  Callstate (Ctypes.Internal ipc_remove_func) [Vint sid] (main_remove_cont k le te b cap sid) m.

Local Lemma linked_remove_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) remove_symbol = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some (Ctypes.Internal ipc_remove_func)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control finish := eapply Relation_Operators.rt1n_trans; [split; [finish | reflexivity] |].
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac skip := control ltac:(apply ClightLocal.step_skip_seq).

Definition failure_temps k le te b cap sid := PTree.set _t'8 (Vint Int.mone)
  (PTree.set _t'23 (Vint sid) (MainIpcReturn.returned_temps k le te b cap sid)).
Definition cleanup_remove_cont k le regs sid :=
  Kcall (Some _t'10) main_code le (PTree.set _t'22 (Vint sid) (PTree.set _t'21 (Vint sid) regs))
    (Kseq set_remove_error (Kseq check_remove_error (Kseq after_remove_cleanup k))).

Theorem enter_live_cleanup program k le regs run sid jm F :
  ProgramLink.linked = Some program -> le ! _run = Some (run, MainIpcReturn.run_type) -> le ! remove_symbol = None ->
  sid <> Int.mone -> app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (State main_code MainIpcReturn.after_children k le regs (m_dry jm))
    (Callstate (Ctypes.Internal ipc_remove_func) [Vint sid] (cleanup_remove_cont k le regs sid) (m_dry jm)).
Proof.
  intros Linked Run Unshadowed Valid Owned.
  pose proof linked_remove_symbol as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Position & Function).
  pose proof (TraceCall.load_owned_trace_semid jm run sid F Owned) as Load.
  assert (Read : forall ts, @Clight.eval_expr (globalenv program) le ts (m_dry jm)
    MainIpcReturn.semid_expr (Vint sid)).
  { intro ts. eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.repr 8) (bf := Full).
    - apply MainIpcReturn.eval_semid_lhs; assumption.
    - apply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load]. }
  assert (Diff : Int.eq sid Int.mone = false) by now apply Int.eq_false.
  do 1 seq. control ltac:(apply ClightLocal.step_label). do 2 seq.
  control ltac:(eapply ClightLocal.step_set with (v := Vint sid); apply Read). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint sid) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity]
       | change (Some (Val.of_bool (negb (Int.eq sid Int.mone))) = Some (Vint Int.one)); now rewrite Diff]
    | reflexivity]).
  do 2 seq. control ltac:(eapply ClightLocal.step_set with (v := Vint sid); apply Read). skip.
  unfold cleanup_remove_cont.
  eapply Relation_Operators.rt1n_trans; [split |].
  - eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := remove_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; assumption | apply deref_loc_reference; reflexivity].
    + eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss | reflexivity | constructor].
    + exact Function.
    + reflexivity.
  - reflexivity.
  - apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_main_enters_ipc_remove_after_success program k le te run b cap sid jm F :
  ProgramLink.linked = Some program -> le ! _run = Some (run, MainIpcReturn.run_type) -> le ! remove_symbol = None ->
  sid <> Int.mone -> app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate (Vint Int.zero) (children_cont k le te b cap sid) (m_dry jm))
    (at_main_ipc_remove k le te b cap sid (m_dry jm)).
Proof.
  intros Linked Run Unshadowed Valid Owned.
  unfold children_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.zero);
     [apply eval_Etempvar, PTree.gss | constructor | reflexivity] | reflexivity]).
  control ltac:(eapply ClightLocal.step_set; constructor). skip.
  exact (enter_live_cleanup program k le (main_cleanup_temps k le te b cap sid) run sid jm F Linked Run Unshadowed Valid Owned).
Qed.

Theorem linked_main_enters_ipc_remove_after_failure program k le te run b cap sid jm F :
  ProgramLink.linked = Some program -> le ! _run = Some (run, MainIpcReturn.run_type) -> le ! remove_symbol = None ->
  sid <> Int.mone -> app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate (Vint Int.mone) (children_cont k le te b cap sid) (m_dry jm))
    (Callstate (Ctypes.Internal ipc_remove_func) [Vint sid]
      (cleanup_remove_cont k le (failure_temps k le te b cap sid) sid) (m_dry jm)).
Proof.
  intros Linked Run Unshadowed Valid Owned.
  unfold children_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.zero);
     [apply eval_Etempvar, PTree.gss | constructor | reflexivity] | reflexivity]).
  skip.
  exact (enter_live_cleanup program k le (failure_temps k le te b cap sid) run sid jm F Linked Run Unshadowed Valid Owned).
Qed.

Local Definition remove_regs sid := PTree.set IpcClight._semid (Vint sid)
  (create_undef_temps (fn_temps ipc_remove_func)).
Local Definition remove_return := Sreturn (Some (Etempvar IpcClight._t'1 tint)).
Definition remove_kernel_cont caller sid :=
  Kcall (Some IpcClight._t'1) ipc_remove_func empty_env (remove_regs sid) (Kseq remove_return caller).
Definition at_remove_request caller sid m := Callstate IpcCreateInit.semctl_external
  [Vint sid; Vint Int.zero; Vint Int.zero] (remove_kernel_cont caller sid) m.

Local Lemma linked_remove_semctl :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) IpcClight._semctl = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some IpcCreateInit.semctl_external
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Theorem linked_ipc_remove_requests_semctl program caller sid m :
  ProgramLink.linked = Some program ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Callstate (Ctypes.Internal ipc_remove_func) [Vint sid] caller m) (at_remove_request caller sid m).
Proof.
  intro Linked.
  pose proof linked_remove_semctl as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Position & Function).
  control ltac:(apply ClightLocal.step_internal_function with (le := remove_regs sid) (e := empty_env) (m1 := m);
    apply function_entry2_intro; [constructor
    | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil
    | unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
    | apply alloc_variables_nil | reflexivity]).
  seq. unfold at_remove_request, remove_kernel_cont.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := IpcCreateInit.setall_fixed) (tyres := tint) (cconv := IpcCreateInit.setall_cc);
    [reflexivity
    | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity | exact Position] | apply deref_loc_reference; reflexivity]
    | unfold IpcCreateInit.setall_fixed;
      eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss | reflexivity |];
      do 2 (eapply eval_Econs with (v1 := Vint Int.zero); [constructor | reflexivity |]); constructor
    | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Definition main_after_remove k le te b cap sid m := State main_code after_remove_cleanup k le
  (PTree.set _t'9 (Vint Int.zero) (PTree.set _t'10 (Vint Int.zero)
    (PTree.set _t'22 (Vint sid) (PTree.set _t'21 (Vint sid) (main_cleanup_temps k le te b cap sid))))) m.

Theorem linked_main_continues_after_semctl_removal ge k le te b cap sid m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint Int.zero) (remove_kernel_cont (main_remove_cont k le te b cap sid) sid) m)
    (main_after_remove k le te b cap sid m).
Proof.
  unfold remove_kernel_cont, remove_return.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity | reflexivity]).
  unfold main_remove_cont.
  control ltac:(apply ClightLocal.step_returnstate). skip.
  control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    eapply eval_Ecast with (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity]
    | reflexivity]). skip.
  control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [apply eval_Etempvar, PTree.gss | reflexivity]). skip.
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem scheduled_main_removes_semaphores_after_children program w now sleeps out pid p k le te run b cap sid jm view F values :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  le ! _run = Some (run, MainIpcReturn.run_type) -> le ! remove_symbol = None -> sid <> Int.mone ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (Returnstate (Vint Int.zero) (children_cont k le te b cap sid) (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F)%logic (m_phi jm) ->
  semaphore_set w = Some (sid, values) ->
  exists request reply,
    let next := main_after_remove k le te b cap sid (m_dry jm) in
    let endpoint := update_life (replace_set w None) pid p (Running next) in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out) request /\
    ProcessLinuxFile.linux_file_step request (FileTimedEvent (ProcessAction pid SemaphoreRemoved)) reply /\
    ProcessLinuxFile.linux_file_c_steps pid reply (file_host (timed_host endpoint now sleeps) out) /\
    semaphore_set endpoint = None /\ adjustments endpoint = PTree.empty Protocol.Semaphores.
Proof.
  intros Linked Idle Run Unshadowed Valid Found Live Map Current Owned SetAt.
  pose proof (linked_main_enters_ipc_remove_after_success program k le te run b cap sid jm F
    Linked Run Unshadowed Valid Owned) as MainPath.
  pose proof (linked_ipc_remove_requests_semctl program (main_remove_cont k le te b cap sid) sid (m_dry jm)
    Linked) as RemovePath.
  pose proof (MainReapProducer.unchanged_trans _ _ _ _ MainPath RemovePath) as Path.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Path Current) as ViewPath.
  set (caller := main_remove_cont k le te b cap sid).
  set (request := at_remove_request caller sid (m_dry jm)).
  set (req_host := update_life w pid p (Running request)).
  set (requester := process (parent_pid p) (errno_cell p) (Running request)).
  pose proof (IpcMutexComposition.schedule_in_view program pid w p _ request view now sleeps out
    Linked Idle Found Live Map ViewPath) as Prepare.
  set (base := replace_set w None).
  set (returned := Returnstate (Vint Int.zero) (remove_kernel_cont caller sid) (m_dry jm)).
  set (responded := update_life base pid p (Running returned)).
  set (next := main_after_remove k le te b cap sid (m_dry jm)).
  assert (Remove : ProcessLinuxFile.linux_file_step (file_host (timed_host req_host now sleeps) out)
    (FileTimedEvent (ProcessAction pid SemaphoreRemoved)) (file_host (timed_host responded now sleeps) out)).
  { apply ScheduledTimed. apply ScheduleOrdinary; [exact Idle |].
    apply ProcessLinuxFile.stock_fragment_is_linux_fragment. exists program. split; [exact Linked |].
    assert (Same : responded = update_life (replace_set req_host None) pid requester (Running returned)).
    { unfold responded, base, req_host, requester, update_life, replace_processes, replace_set. cbn. now rewrite PTree.set2. }
    rewrite Same.
    eapply Scheduled with (p := requester) (original := request) (synchronized := m_dry jm)
      (w' := replace_set req_host None) (region := mapping w).
    - apply PTree.gss.
    - reflexivity.
    - change (import_shared (mapping w) (m_dry jm) = Some (m_dry jm)). now rewrite Map.
    - cbn [request at_remove_request with_mem IpcCreateInit.semctl_external].
      apply ReduceRemoveSet with (values := values). exact SetAt.
    - change (export_shared (mapping w) (m_dry jm) = Some (mapping w)).
      rewrite Map. exact (shared_snapshot_round_trip _ _ _ Current). }
  pose proof (linked_main_continues_after_semctl_removal (globalenv program) k le te b cap sid (m_dry jm)) as Continue.
  fold caller returned next in Continue.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Continue Current) as ContinueView.
  set (responder := process (parent_pid p) (errno_cell p) (Running returned)).
  pose proof (IpcMutexComposition.schedule_in_view program pid responded responder returned next view now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl Map ContinueView) as Tail.
  unfold responder, responded, update_life, replace_processes in Tail. cbn in Tail. rewrite PTree.set2 in Tail.
  exists (file_host (timed_host req_host now sleeps) out), (file_host (timed_host responded now sleeps) out).
  exact (conj Prepare (conj Remove (conj Tail (conj eq_refl eq_refl)))).
Qed.
