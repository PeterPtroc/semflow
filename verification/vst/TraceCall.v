From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Errors Events Maps.
From SemFlow Require Import ClightControl ProcessCore ProcessSequential ProcessSleep ProcessWritev TraceClight TraceRecordProof.
From SemFlow Require ClightLocal IpcClight IpcCreateInit MainReapReport ProcessLinuxFile ProgramLink ScalarStore TraceEvent WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.
Local Definition trace_fn := MainReapReport.log_fn.
Definition ipc_lock_fn := ProgramLink.rename_func IpcCreateInit.ipc_global IpcClight.f_ipc_lock.
Local Definition trace_temps run ev actor pid task code :=
  PTree.set _value code (PTree.set _task task (PTree.set _pid pid (PTree.set _actor actor
    (PTree.set _event ev (PTree.set _run run (create_undef_temps (fn_temps trace_fn))))))).
Definition trace_rename := ProgramLink.renamed_global TraceClight.prog
  (ProgramLink.ceiling ProgramLink.units) 5.
Local Definition semid_expr := Efield (Ederef (Etempvar _run (tptr t_run)) t_run) _semid tint.
Local Definition trace_cont k := match fn_body trace_fn with
  | Ssequence (Ssequence _ check) tail => Kseq check (Kseq tail k) | _ => k end.
Definition trace_lock_temps run ev actor pid task code sid :=
  PTree.set _t'9 (Vint sid) (trace_temps run ev actor pid task code).
Definition trace_lock_cont k run ev actor pid task code sid :=
  Kcall (Some _t'1) trace_fn empty_env (trace_lock_temps run ev actor pid task code sid) (trace_cont k).
Definition at_trace_lock k run ev actor pid task code sid m :=
  Callstate (Internal ipc_lock_fn) [Vint sid] (trace_lock_cont k run ev actor pid task code sid) m.

Local Definition semid_path := [StructField _semid].

Local Lemma load_owned_trace_semid jm run sid F :
  app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F) (m_phi jm) ->
  Mem.load Mint32 (m_dry jm) run 8 = Some (Vint sid).
Proof.
  intro Owned. set (ptr := Vptr run Ptrofs.zero) in *.
  unfold TraceEvent.semid_cell in Owned. fold semid_path in Owned.
  assert (Field : field_compatible t_run semid_path ptr).
  { pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_run semid_path (Vint sid) ptr) Owned) as Facts.
    destruct Facts as (part & rest & _ & [Compatible _] & _). exact Compatible. }
  rewrite field_at_data_at, field_compatible_field_address in Owned by exact Field.
  exact (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr run (Ptrofs.repr 8)) (Vint sid) _ (Vint sid)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned).
Qed.

Local Definition semid_layout ge :=
  match PTree.get _Run (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge _semid (co_members co) = OK (8, Full)
  | None => False
  end.

Local Lemma trace_linked_layout :
  match ProgramLink.linked with Some program => semid_layout (globalenv program) | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma linked_lock_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) _ipc_lock = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some (Internal ipc_lock_fn)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Lemma eval_trace_semid_dry ge te m run sid :
  semid_layout ge -> te ! _run = Some (Vptr run Ptrofs.zero) ->
  Mem.load Mint32 m run 8 = Some (Vint sid) ->
  @Clight.eval_expr ge empty_env te m semid_expr (Vint sid).
Proof.
  intros Layout Run Load. unfold semid_layout in Layout.
  destruct (PTree.get _Run (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  unfold semid_expr. eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.repr 8) (bf := Full).
  - change (Ptrofs.repr 8) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8)).
    eapply eval_Efield_struct with (ofs := Ptrofs.zero) (id := _Run) (co := co) (delta := 8).
    + eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Ederef, eval_Etempvar. exact Run.
      * apply deref_loc_copy. reflexivity.
    + reflexivity.
    + exact Composite.
    + exact Layout.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load].
Qed.

Local Definition eval_trace_semid ge te jm := eval_trace_semid_dry ge te (m_dry jm).

Local Ltac control next := next_control next.
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).
Local Ltac temp_lookup := apply eval_Etempvar;
  repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity.

(* This prefix reads the Run's semaphore id and stops at the actual
   cross-unit call. Acquisition and ownership transfer follow at semop. *)
Definition semid_load run sid m := Mem.load Mint32 m run 8 = Some (Vint sid).

Theorem trace_event_lock_path program k run ev actor pid task code sid :
  ProgramLink.linked = Some program ->
  guarded_path (globalenv program) (semid_load run sid)
    (Callstate (Internal trace_fn) [Vptr run Ptrofs.zero; ev; actor; pid; task; code] k)
    (at_trace_lock k (Vptr run Ptrofs.zero) ev actor pid task code sid).
Proof.
  intro Linked.
  pose proof trace_linked_layout as Layout. rewrite Linked in Layout.
  pose proof linked_lock_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Position & Function).
  set (te := trace_temps (Vptr run Ptrofs.zero) ev actor pid task code).
  next_guarded ltac:(eapply ClightLocal.step_internal_function with (le := te) (e := empty_env);
    apply function_entry2_intro; [constructor
    | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil
    | unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
    | apply alloc_variables_nil | reflexivity]).
  do 3 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply eval_trace_semid_dry with (run := run); [exact Layout
    | unfold te, trace_temps; repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity
    | match goal with H : semid_load _ _ _ |- _ => exact H end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  unfold at_trace_lock, trace_lock_cont, trace_lock_temps. fold te.
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | eapply eval_Econs with (v1 := Vint sid); [temp_lookup | reflexivity | constructor]
    | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_trace_event_calls_ipc_lock program k jm run ev actor pid task code sid F :
  ProgramLink.linked = Some program ->
  app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F) (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Callstate (Internal trace_fn) [Vptr run Ptrofs.zero; ev; actor; pid; task; code] k (m_dry jm))
    (at_trace_lock k (Vptr run Ptrofs.zero) ev actor pid task code sid (m_dry jm)).
Proof.
  intros Linked Owned. exact (guarded_path_at _ _ _ _ _
    (trace_event_lock_path program k run ev actor pid task code sid Linked) (load_owned_trace_semid jm run sid F Owned)).
Qed.

Theorem scheduled_trace_event_calls_ipc_lock program w self p k jm run ev actor pid task code sid F now sleeps out :
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (Callstate (Internal trace_fn) [Vptr run Ptrofs.zero; ev; actor; pid; task; code] k (m_dry jm)) ->
  import_shared (mapping w) (m_dry jm) = Some (m_dry jm) ->
  app_pred (TraceEvent.semid_cell sid (Vptr run Ptrofs.zero) * F) (m_phi jm) ->
  ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life w self p
      (Running (at_trace_lock k (Vptr run Ptrofs.zero) ev actor pid task code sid (m_dry jm)))) now sleeps) out).
Proof.
  intros Linked Idle Present At Synced Owned.
  pose proof (linked_trace_event_calls_ipc_lock program k jm run ev actor pid task code sid F Linked Owned) as Control.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Control Synced) as ViewPath.
  pose proof (ordinary_view_path_schedules _ self _ _ ViewPath w p Present At eq_refl) as Scheduled.
  apply ProcessLinuxFile.ordinary_c_steps_schedule_with_file with (program := program); [exact Linked | exact Idle |].
  destruct w. exact Scheduled.
Qed.

Definition trace_locked_fn := ProgramLink.rename_func trace_rename f_trace_locked.
Local Definition trace_locked_types := [tptr t_run; tint; tptr t_actor; tint; tptr t_task; tint].
Local Definition trace_tail := match fn_body trace_fn with Ssequence _ tail => tail | _ => Sskip end.
Local Definition trace_locked_cont k te := match trace_tail with
  | Ssequence (Ssequence _ save) tail => Kcall (Some _t'2) trace_fn empty_env te (Kseq save (Kseq tail k))
  | _ => k end.
Definition lock_code (committed : bool) := if committed then Int.zero else Int.mone.
Definition after_trace_lock k run ev actor pid task code sid (committed : bool) m :=
  if committed then
    Callstate (Internal trace_locked_fn) [run; ev; actor; pid; task; code]
      (trace_locked_cont k (PTree.set _t'1 (Vint Int.zero) (trace_lock_temps run ev actor pid task code sid))) m
  else Returnstate (Vint Int.mone) (call_cont k) m.

Local Lemma linked_trace_locked_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) _trace_locked = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some (Internal trace_locked_fn)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

(* The wrapper tests the actual ipc_lock return value. A rejected lock
   returns immediately, before the call that can write a log record. *)
Theorem trace_lock_route_path program k run ev actor pid task code sid committed :
  ProgramLink.linked = Some program ->
  (committed = true -> isptr run /\ isptr actor /\ is_pointer_or_null task) ->
  control_path (globalenv program)
    (Returnstate (Vint (lock_code committed)) (trace_lock_cont k run (Vint ev) actor (Vint pid) task (Vint code) sid))
    (after_trace_lock k run (Vint ev) actor (Vint pid) task (Vint code) sid committed).
Proof.
  intros Linked Pointers.
  set (regs := trace_lock_temps run (Vint ev) actor (Vint pid) task (Vint code) sid).
  unfold trace_lock_cont. fold regs.
  control ltac:(apply ClightLocal.step_returnstate).
  control ltac:(apply ClightLocal.step_skip_seq).
  control ltac:(eapply ClightLocal.step_ifthenelse with
      (v1 := Vint (if committed then Int.zero else Int.one)) (b := negb committed);
    [eapply eval_Ebinop with (v1 := Vint (lock_code committed)) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop with (v1 := Vint Int.one); constructor | now destruct committed]
    | now destruct committed]).
  destruct committed.
  - destruct (Pointers eq_refl) as (Run & Actor & Task).
    cbn [negb]. control ltac:(apply ClightLocal.step_skip_seq). do 2 seq.
    pose proof linked_trace_locked_symbol as Symbol. rewrite Linked in Symbol.
    destruct Symbol as (fn & Position & Function).
    unfold after_trace_lock, trace_locked_cont. fold regs.
    control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := trace_locked_types) (tyres := tint) (cconv := cc_default);
      [reflexivity
      | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
          [now apply eval_Evar_global | now apply deref_loc_reference]
      | unfold regs, trace_lock_temps, trace_temps;
        eapply eval_Econs with (v1 := run); [temp_lookup | destruct run; solve [contradiction | reflexivity] |];
        eapply eval_Econs with (v1 := Vint ev); [temp_lookup | reflexivity |];
        eapply eval_Econs with (v1 := actor); [temp_lookup | destruct actor; solve [contradiction | reflexivity] |];
        eapply eval_Econs with (v1 := Vint pid); [temp_lookup | reflexivity |];
        eapply eval_Econs with (v1 := task); [temp_lookup | destruct task; solve [contradiction | reflexivity] |];
        eapply eval_Econs with (v1 := Vint code); [temp_lookup | reflexivity | constructor]
      | exact Function | reflexivity]).
    apply Relation_Operators.rt1n_refl.
  - cbn [negb]. unfold after_trace_lock.
    control ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.mone);
      [eapply eval_Eunop with (v1 := Vint Int.one); constructor | reflexivity | reflexivity]).
    apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_trace_lock_routes program k run ev actor pid task code sid committed m :
  ProgramLink.linked = Some program ->
  (committed = true -> isptr run /\ isptr actor /\ is_pointer_or_null task) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate (Vint (lock_code committed)) (trace_lock_cont k run (Vint ev) actor (Vint pid) task (Vint code) sid) m)
    (after_trace_lock k run (Vint ev) actor (Vint pid) task (Vint code) sid committed m).
Proof. intros. apply control_path_at. now apply trace_lock_route_path. Qed.
