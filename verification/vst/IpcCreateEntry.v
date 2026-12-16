From SemFlow Require Import StartupWrites.
From Coq Require Import Lia Relation_Operators Operators_Properties Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import IpcClight ProgramLink.
From SemFlow Require ClightLocal Ipc IpcCreateInit ProcessCore ProcessLinuxFile ProcessSequential ProcessStackView.
From SemFlow Require SysV.
Import JuicyMemOps.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.

Local Definition semget_types := [tint; tint; tint].
Local Definition semget_decl := Tfunction semget_types tint cc_default.
Local Definition semget_signature := AST.mksignature [AST.Xint; AST.Xint; AST.Xint] AST.Xint cc_default.
Definition semget_external : Clight.fundef :=
  Ctypes.External (AST.EF_external "semget" semget_signature) semget_types tint cc_default.
Local Definition semget_call :=
  Scall (Some _t'1) (Evar _semget semget_decl)
    [Ecast (Econst_int (Int.repr 0) tint) tint; Econst_int (Int.repr 6) tint;
     Ebinop Oor (Econst_int (Int.repr 512) tint) (Econst_int (Int.repr 384) tint) tint].
Local Definition semget_save := Sset _semid (Etempvar _t'1 tint).
Local Definition minus_one := Eunop Oneg (Econst_int (Int.repr 1) tint) tint.
Local Definition semget_check := Ebinop Oeq (Etempvar _semid tint) minus_one tint.
Local Definition semget_guard := Sifthenelse semget_check (Sreturn (Some minus_one)) Sskip.
Definition setup_after_semget :=
  match fn_body IpcCreateInit.linked_create with Ssequence _ (Ssequence _ setup) => setup | _ => Sskip end.
Local Definition semget_tail := Ssequence semget_guard setup_after_semget.

Definition values_type := IpcCreateInit.setall_values_type.
Definition arg_type := IpcCreateInit.setall_arg_type.
Definition stack_bindings values arg :=
  PTree.set _arg (arg, arg_type) (PTree.set _values (values, values_type) Clight.empty_env).
Definition create_temps cap := PTree.set _capacity (Vint (Int.repr cap))
  (Clight.create_undef_temps (fn_temps IpcCreateInit.linked_create)).
Definition stack_cells values arg :=
  (data_at_ Tsh values_type (Vptr values Ptrofs.zero) *
   data_at_ Tsh arg_type (Vptr arg Ptrofs.zero))%logic.

Definition semget_cont k e te := Kcall (Some _t'1) IpcCreateInit.linked_create e te
  (Kseq semget_save (Kseq semget_tail k)).
Definition waiting_for_semget k values arg cap m :=
  Callstate semget_external [ProcessCore.int_arg 0; ProcessCore.int_arg 6; ProcessCore.int_arg 896]
    (semget_cont k (stack_bindings values arg) (create_temps cap)) m.

Theorem ipc_create_semget_body :
  fn_body IpcCreateInit.linked_create = Ssequence (Ssequence semget_call semget_save) semget_tail.
Proof. reflexivity. Qed.

Theorem linked_create_semget_sites :
  match ProgramLink.linked with
  | Some program =>
      (exists fn, Genv.find_symbol (globalenv program) _semget = Some fn /\
         Genv.find_funct_ptr (globalenv program) fn = Some semget_external) /\
      @Ctypes.sizeof (globalenv program) values_type = 12 /\ @Ctypes.sizeof (globalenv program) arg_type = 8
  | None => False
  end.
Proof. vm_compute. split; [eexists; split; reflexivity | now split]. Qed.

Local Ltac stack_compatible :=
  unfold field_compatible, size_compatible, align_compatible;
  repeat split; try reflexivity; try exact I;
  try (apply la_env_cs_sound; reflexivity);
  vm_compute; congruence.

(* Floyd's stack allocation lemma transfers both full shares while
   preserving the initialized pool and any other caller resources in F. *)
Theorem ipc_create_stack_enters program jm cap (F : mpred) :
  ProgramLink.linked = Some program -> app_pred F (m_phi jm) ->
  exists values arg after,
    function_entry2 (globalenv program) IpcCreateInit.linked_create [Vint (Int.repr cap)] (m_dry jm)
      (stack_bindings values arg) (create_temps cap) (m_dry after) /\
    app_pred (F * stack_cells values arg) (m_phi after) /\
    ~ Mem.valid_block (m_dry jm) values /\ ~ Mem.valid_block (m_dry jm) arg.
Proof.
  intros Linked Frame. pose proof linked_create_semget_sites as Sites. rewrite Linked in Sites.
  destruct Sites as (_ & ValuesSize & ArgSize).
  destruct (juicy_mem_alloc jm 0 12) as (middle & values) eqn:Values.
  destruct (juicy_mem_alloc middle 0 8) as (after & arg) eqn:Arg.
  assert (Juicy : alloc_juicy_variables (globalenv program) Clight.empty_env jm (fn_vars IpcCreateInit.linked_create) =
    (stack_bindings values arg, after)).
  { change (alloc_juicy_variables (globalenv program) Clight.empty_env jm
      [(_values, values_type); (_arg, arg_type)] = (stack_bindings values arg, after)).
    cbn [alloc_juicy_variables]. now rewrite ValuesSize, ArgSize, Values, Arg. }
  exists values, arg, after. split.
  - constructor.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. intros x y [<- | []] Member Eq; subst y.
      repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
    + apply (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)).
    + reflexivity.
  - split.
    + assert (OwnValues : app_pred (F * data_at_ Tsh values_type (Vptr values Ptrofs.zero)) (m_phi middle)).
      { rewrite <- memory_block_data_at_ by stack_compatible.
        exact (juicy_mem_alloc_block jm 12 middle values F Values Frame ltac:(vm_compute; split; congruence)). }
      unfold stack_cells. rewrite <- sepcon_assoc, <- (memory_block_data_at_ Tsh arg_type) by stack_compatible.
      eapply juicy_mem_alloc_block; [exact Arg | exact OwnValues | vm_compute; split; congruence].
    + pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Values)) as AllocValues.
      pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Arg)) as AllocArg.
      split; [eapply Mem.fresh_block_alloc; exact AllocValues |].
      intro Valid. eapply (Mem.fresh_block_alloc _ _ _ _ _ AllocArg).
      eapply Mem.valid_block_alloc; eassumption.
Qed.

Local Lemma create_enters_semget program k values arg cap m :
  ProgramLink.linked = Some program ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (State IpcCreateInit.linked_create (fn_body IpcCreateInit.linked_create) k
      (stack_bindings values arg) (create_temps cap) m)
    (waiting_for_semget k values arg cap m).
Proof.
  intro Linked. pose proof linked_create_semget_sites as Sites. rewrite Linked in Sites.
  destruct Sites as ((fn & Sym & Fun) & _). rewrite ipc_create_semget_body.
  unfold ProcessLinuxFile.unchanged_c_steps.
  do 2 (eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_seq | reflexivity] |]).
  eapply Relation_Operators.rt1n_trans; [split | apply Relation_Operators.rt1n_refl].
  - unfold semget_call, waiting_for_semget, semget_cont.
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Evar_global; [reflexivity | exact Sym].
      * apply deref_loc_reference. reflexivity.
    + eapply eval_Econs with (v1 := ProcessCore.int_arg 0).
      * econstructor; [constructor | reflexivity].
      * reflexivity.
      * eapply eval_Econs with (v1 := ProcessCore.int_arg 6); [constructor | reflexivity |].
        eapply eval_Econs with (v1 := ProcessCore.int_arg 896); [econstructor; [constructor | constructor | reflexivity] |
          reflexivity | constructor].
    + exact Fun.
  - reflexivity.
Qed.

From SemFlow Require Import ScalarImage ProductionConfigImage.

Theorem scheduled_ipc_create_reaches_semget program w pid p k jm cap view (F : mpred) :
  ProgramLink.linked = Some program -> PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (Callstate (Ctypes.Internal IpcCreateInit.linked_create)
    [Vint (Int.repr cap)] k (m_dry jm)) ->
  ProcessCore.mapping w = Some view -> Mem.valid_block (m_dry jm) (ProcessCore.shared_block view) ->
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists after at_call values arg,
    ProcessSequential.scheduled_c_steps (globalenv program) pid w after /\
    PTree.get pid (ProcessCore.processes after) = Some (ProcessCore.process (ProcessCore.parent_pid p)
      (ProcessCore.errno_cell p) (ProcessCore.Running (waiting_for_semget k values arg cap (m_dry at_call)))) /\
    ProcessCore.mapping after = Some view /\ ProcessCore.semaphore_set after = ProcessCore.semaphore_set w /\
    ProcessCore.import_shared (Some view) (m_dry at_call) = Some (m_dry at_call) /\
    app_pred (F * stack_cells values arg) (m_phi at_call) /\
    scalar_frame (m_dry jm) (m_dry at_call) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry at_call) /\
    writes_only [] (m_dry jm) (m_dry at_call) /\ ~ Mem.valid_block (m_dry jm) values /\ ~ Mem.valid_block (m_dry jm) arg /\
    values <> ProcessCore.shared_block view /\ arg <> ProcessCore.shared_block view.
Proof.
  intros Linked Present Live Map Valid Import Own.
  destruct (ipc_create_stack_enters program jm cap F Linked Own) as (values & arg & at_call & Entry & Frame & FreshValues & FreshArg).
  assert (Still : ProcessCore.import_shared (Some view) (m_dry at_call) = Some (m_dry at_call)).
  { inversion Entry; subst; eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _
    (create_enters_semget program k values arg cap (m_dry at_call) Linked) Still) as LinkCall.
  assert (Prefix : Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
    (Callstate (Ctypes.Internal IpcCreateInit.linked_create) [Vint (Int.repr cap)] k (m_dry jm), Some view) E0
    (waiting_for_semget k values arg cap (m_dry at_call), Some view)).
  { eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [|exact LinkCall | reflexivity].
    eapply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm).
    - exact Import.
    - now apply ClightLocal.step_internal_function.
    - exact (ProcessCore.shared_snapshot_round_trip _ _ _ Still). }
  eexists _, at_call, values, arg.
  split; [exact (ProcessSequential.ordinary_view_path_schedules _ pid _ _ Prefix w p Present Live Map) |].
  split; [apply PTree.gss |]. split; [reflexivity |]. split; [reflexivity |].
  split; [exact Still |]. split; [exact Frame |]. split.
  - inversion Entry; subst; eapply stack_scalar_frame; eassumption.
  - split; [inversion Entry; subst; eapply image_stack; eassumption|].
    split; [inversion Entry;subst;eapply writes_stack; eassumption|].
    split; [exact FreshValues|]. split; [exact FreshArg|split; congruence].
Qed.

Definition semget_temps cap sid :=
  PTree.set _semid (Vint sid) (PTree.set _t'1 (Vint sid) (create_temps cap)).
Definition at_setall_setup k values arg cap sid m :=
  State IpcCreateInit.linked_create setup_after_semget k (stack_bindings values arg) (semget_temps cap sid) m.

Local Ltac next_control solve_step :=
  eapply Relation_Operators.rt1n_trans; [split; [solve_step | reflexivity] |].

Local Lemma successful_semget_skips_guard ge k values arg cap sid m :
  0 <= Int.signed sid ->
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint sid) (semget_cont k (stack_bindings values arg) (create_temps cap)) m)
    (at_setall_setup k values arg cap sid m).
Proof.
  intro Nonnegative. unfold semget_cont, semget_tail, at_setall_setup, semget_guard.
  next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(unfold semget_save; eapply ClightLocal.step_set with (v := Vint sid);
    apply eval_Etempvar, PTree.gss).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(apply ClightLocal.step_seq).
  assert (Int.eq sid Int.mone = false) as Diff.
  { apply Int.eq_false. intro Equal. subst sid. vm_compute in Nonnegative. congruence. }
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [unfold semget_check; eapply eval_Ebinop with (v1 := Vint sid) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | cbn [minus_one]; eapply eval_Eunop; [constructor | reflexivity]
       | change (Some (Val.of_bool (Int.eq sid Int.mone)) = Some (Vint Int.zero)); now rewrite Diff]
    | reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq). apply Relation_Operators.rt1n_refl.
Qed.

(* The actual semget event preserves the shared mapping and the stack
   permission. Continuing in ipc_create reaches the generated SETALL setup. *)
Theorem semget_success_reaches_setup program w replied pid p k values arg cap sid m view :
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid (ProcessCore.SemaphoreCreated sid) replied ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (waiting_for_semget k values arg cap m) ->
  ProcessCore.mapping w = Some view -> ProcessCore.import_shared (Some view) m = Some m ->
  exists after,
    ProcessSequential.scheduled_c_steps (globalenv program) pid replied after /\
    PTree.get pid (ProcessCore.processes after) = Some (ProcessCore.process (ProcessCore.parent_pid p)
      (ProcessCore.errno_cell p) (ProcessCore.Running (at_setall_setup k values arg cap sid m))) /\
    ProcessCore.mapping after = Some view /\ ProcessCore.semaphore_set after = Some (sid, ProcessCore.zero_adj) /\
    0 <= Int.signed sid.
Proof.
  intros Linked (prog & Actual & Step) Present Live Map Import.
  assert (prog = program) as -> by congruence.
  inversion Step as [w0 reduced self proc original synchronized event next region Found Active Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  assert (original = waiting_for_semget k values arg cap m) as -> by congruence.
  rewrite Map in Imported. cbn [waiting_for_semget ProcessCore.state_mem] in Imported.
  rewrite Import in Imported. injection Imported as <-.
  cbn [waiting_for_semget ProcessCore.with_mem] in Reduce.
  inversion Reduce; subst.
  cbn [ProcessCore.reconcile ProcessCore.state_mem ProcessCore.replace_set ProcessCore.mapping] in Export.
  assert (region = Some view) as -> by
    (rewrite Map, (ProcessCore.shared_snapshot_round_trip _ _ _ Import) in Export; congruence).
  match goal with Nonnegative : 0 <= Int.signed sid |- _ =>
    pose proof (successful_semget_skips_guard (globalenv program) k values arg cap sid m Nonnegative) as Control
  end.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Control Import) as Segment.
  eexists _. split.
  - eapply ProcessSequential.ordinary_view_path_schedules; [exact Segment | apply PTree.gss | reflexivity | reflexivity].
  - split; [apply PTree.gss |]. split; [reflexivity |]. split; [reflexivity | assumption].
Qed.
