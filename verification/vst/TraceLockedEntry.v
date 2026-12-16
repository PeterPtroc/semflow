From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProcessWritev TraceClight TraceRecordProof.
From SemFlow Require ClightLocal IpcMutexComposition MainBufferEntry MainMmap MainTraceInit
  ProcessLinuxFile ProcessProjectionLifecycle ProgramLink ScalarStore TraceAtomic TraceCall WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.

Local Definition run_shared_path := [StructField _shared].
Definition trace_shared_cell run b := field_at Tsh t_run run_shared_path (Vptr b Ptrofs.zero) run.
Local Definition run_shared_expr :=
  Efield (Ederef (Etempvar _run (tptr t_run)) t_run) _shared (tptr t_shared).
Local Definition count_lhs := Efield (Ederef (Etempvar _shared (tptr t_shared)) t_shared) _trace_count tuint.
Local Definition acquire_types := [tptr tvoid; tint].
Local Definition acquire_sig := mksignature [AST.Xptr; AST.Xint] AST.Xint cc_default.
Local Definition acquire_external : Clight.fundef := External (EF_external "__atomic_load_4"%string acquire_sig) acquire_types tuint cc_default.

Local Definition locked_temps run ev actor pid task code :=
  PTree.set _value code (PTree.set _task task (PTree.set _pid pid (PTree.set _actor actor
    (PTree.set _event ev (PTree.set _run run (create_undef_temps (fn_temps TraceCall.trace_locked_fn))))))).
Local Definition captured_shared run ev actor pid task code b :=
  PTree.set _shared (Vptr b Ptrofs.zero) (locked_temps run ev actor pid task code).
Local Definition guard_and_tail := match fn_body TraceCall.trace_locked_fn with
  | Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Local Definition save_index := Sset _index (Etempvar _t'1 tuint).
Definition load_index_cont k run ev actor pid task code b :=
  Kcall (Some _t'1) TraceCall.trace_locked_fn empty_env (captured_shared run ev actor pid task code b)
    (Kseq save_index (Kseq guard_and_tail k)).
Definition at_trace_count_acquire k run ev actor pid task code b m :=
  TraceAtomic.trace_acquire_call acquire_sig acquire_types tuint cc_default b
    (load_index_cont k run ev actor pid task code b) m.
Definition at_trace_count_guard k run ev actor pid task code b i m :=
  match guard_and_tail with
  | Ssequence guard tail => State TraceCall.trace_locked_fn guard (Kseq tail k) empty_env
      (PTree.set _index (vint i) (PTree.set _t'1 (vint i) (captured_shared run ev actor pid task code b))) m
  | _ => State TraceCall.trace_locked_fn guard_and_tail k empty_env (captured_shared run ev actor pid task code b) m
  end.

Local Lemma linked_load_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) ___atomic_load_4 = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some acquire_external
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Lemma read_shared_cell jm run b F :
  app_pred (trace_shared_cell (Vptr run Ptrofs.zero) b * F)%logic (m_phi jm) ->
  Mem.load Mptr (m_dry jm) run 0 = Some (Vptr b Ptrofs.zero).
Proof.
  intro Owned. unfold trace_shared_cell in Owned.
  pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts Tsh t_run run_shared_path
    (Vptr b Ptrofs.zero) (Vptr run Ptrofs.zero)) Owned) as Facts.
  destruct Facts as (part & rest & _ & [Compatible _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Owned by exact Compatible.
  exact (ScalarStore.load_owned_scalar jm (tptr t_shared) Mptr (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) F
    (Vptr b Ptrofs.zero) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned).
Qed.

Local Lemma eval_run_shared program te m run b :
  ProgramLink.linked = Some program -> te ! _run = Some (Vptr run Ptrofs.zero) ->
  Mem.load Mptr m run 0 = Some (Vptr b Ptrofs.zero) ->
  @Clight.eval_expr (globalenv program) empty_env te m run_shared_expr (Vptr b Ptrofs.zero).
Proof.
  intros Linked Run Read. pose proof MainMmap.linked_shared_offset as Layout. rewrite Linked in Layout.
  unfold run_shared_expr. eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full).
  - eapply MainBufferEntry.eval_at_zero with (tag := _Run) (attr := noattr); [reflexivity | exact Layout |].
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Ederef, eval_Etempvar. exact Run.
    + apply deref_loc_copy. reflexivity.
  - eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact Read].
Qed.

Local Lemma eval_count_ptr program te m b :
  ProgramLink.linked = Some program -> te ! _shared = Some (Vptr b Ptrofs.zero) ->
  @Clight.eval_expr (globalenv program) empty_env te m (Eaddrof count_lhs (tptr tuint))
    (Vptr b TraceAtomic.trace_count_offset).
Proof.
  intros Linked Shared. pose proof MainTraceInit.linked_trace_count_offset as Layout.
  rewrite Linked in Layout.
  change (match PTree.get _Shared (prog_comp_env program) with
    | Some co => Ctypes.field_offset (prog_comp_env program) _trace_count (co_members co) = Errors.OK (788, Full)
    | None => False end) in Layout.
  destruct (PTree.get _Shared (prog_comp_env program)) as [co |] eqn:Composite; [|contradiction].
  apply eval_Eaddrof. unfold count_lhs.
  change TraceAtomic.trace_count_offset with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 788)).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 788) (co := co);
    [|reflexivity | exact Composite | exact Layout].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Ederef, eval_Etempvar. exact Shared.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Ltac control next := next_guarded next.
Local Ltac seq := control ltac:(apply ClightLocal.step_seq).

Definition shared_load run b m := Mem.load Mptr m run 0 = Some (Vptr b Ptrofs.zero).

Theorem trace_locked_acquire_path program k run ev actor pid task code b :
  ProgramLink.linked = Some program ->
  guarded_path (globalenv program) (shared_load run b)
    (Callstate (Internal TraceCall.trace_locked_fn) [Vptr run Ptrofs.zero; ev; actor; pid; task; code] k)
    (at_trace_count_acquire k (Vptr run Ptrofs.zero) ev actor pid task code b).
Proof.
  intros Linked. pose proof linked_load_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Position & Function).
  set (regs := locked_temps (Vptr run Ptrofs.zero) ev actor pid task code).
  control ltac:(apply ClightLocal.step_internal_function with (le := regs) (e := empty_env) (m1 := memory);
    apply function_entry2_intro; [constructor
    | vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil
    | unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
    | apply alloc_variables_nil | reflexivity]).
  seq.
  control ltac:(eapply ClightLocal.step_set with (v := Vptr b Ptrofs.zero);
    eapply eval_run_shared with (run := run); [exact Linked
    | unfold regs, locked_temps; repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity
    | exact guard]).
  control ltac:(apply ClightLocal.step_skip_seq). do 2 seq.
  unfold at_trace_count_acquire, load_index_cont, TraceAtomic.trace_acquire_call, syscall, captured_shared. fold regs.
  control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := acquire_types) (tyres := tuint) (cconv := cc_default);
    [reflexivity
    | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | eapply eval_Econs with (v1 := Vptr b TraceAtomic.trace_count_offset);
      [apply eval_count_ptr; [exact Linked | apply PTree.gss] | reflexivity
      | eapply eval_Econs with (v1 := int_arg 2); [constructor | reflexivity | constructor]]
    | exact Function | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_trace_locked_reaches_count_acquire program k jm run ev actor pid task code b F :
  ProgramLink.linked = Some program ->
  app_pred (trace_shared_cell (Vptr run Ptrofs.zero) b * F)%logic (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Callstate (Internal TraceCall.trace_locked_fn) [Vptr run Ptrofs.zero; ev; actor; pid; task; code] k (m_dry jm))
    (at_trace_count_acquire k (Vptr run Ptrofs.zero) ev actor pid task code b (m_dry jm)).
Proof.
  intros Linked Own. exact (guarded_path_at _ _ _ _ _ (trace_locked_acquire_path _ k run ev actor pid task code b Linked)
    (read_shared_cell jm run b F Own)).
Qed.

Lemma trace_count_guard_path ge k run ev actor pid task code b i :
  control_path ge
    (Returnstate (vint i) (load_index_cont k run ev actor pid task code b))
    (at_trace_count_guard k run ev actor pid task code b i).
Proof.
  unfold load_index_cont, at_trace_count_guard.
  next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(apply ClightLocal.step_set with (v := vint i); apply eval_Etempvar, PTree.gss).
  next_control ltac:(apply ClightLocal.step_skip_seq). next_control ltac:(apply ClightLocal.step_seq).
  apply Relation_Operators.rt1n_refl.
Qed.

Local Lemma trace_count_reply_reaches_guard ge k run ev actor pid task code b i m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (vint i) (load_index_cont k run ev actor pid task code b) m)
    (at_trace_count_guard k run ev actor pid task code b i m).
Proof. apply control_path_at, trace_count_guard_path. Qed.

(* The index used by the production capacity guard is the count returned
   by the very same scheduled acquire operation on the shared field. *)
Theorem scheduled_trace_locked_count_reaches_guard program w now sleeps out self p k run ev actor pid task code b
    archived jm view i F after :
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (at_trace_count_acquire k run ev actor pid task code b archived) ->
  mapping w = Some view -> import_shared (Some view) archived = Some (m_dry jm) ->
  app_pred (trace_count (Vptr b Ptrofs.zero) i * F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self CStep)) after ->
  ProcessLinuxFile.linux_file_c_steps self after
    (file_host (timed_host (update_life w self p
      (Running (at_trace_count_guard k run ev actor pid task code b i (m_dry jm)))) now sleeps) out).
Proof.
  intros Linked Idle Found At Map Imported Own Step.
  set (from := Returnstate (vint i) (load_index_cont k run ev actor pid task code b) (m_dry jm)).
  set (proc := process (parent_pid p) (errno_cell p) (Running from)).
  pose proof (TraceAtomic.scheduled_trace_count_acquire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Found At Map Imported Own Step) as Reply. rewrite Reply. fold from.
  pose proof (trace_count_reply_reaches_guard (globalenv program) k run ev actor pid task code b i (m_dry jm)) as Path.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Path (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Imported)) as Viewed.
  pose proof (IpcMutexComposition.schedule_in_view program self (update_life w self p (Running from)) proc _ _ view now sleeps out
    Linked Idle (PTree.gss _ _ _) eq_refl Map Viewed) as Scheduled.
  unfold proc, update_life, replace_processes in Scheduled. cbn in Scheduled. now rewrite PTree.set2 in Scheduled.
Qed.
