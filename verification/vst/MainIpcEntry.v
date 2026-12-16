From SemFlow Require Import StartupWrites.
From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import MainClight MainWait.
From SemFlow Require ClightLocal IpcCreateEntry IpcCreateInit MainBufferEntry MainClose MainMmap MainSharedInit MainTraceInit.
From SemFlow Require ProcessCore ProcessLinuxFile ProcessSequential ProgramLink.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Local Definition create_type := Tfunction [tuint] tint cc_default.
Local Definition create_call := Scall (Some _t'7) (Evar _ipc_create create_type) [Etempvar _t'24 tuint].
Local Definition load_capacity := Sset _t'24 MainBufferEntry.cap_expr.
Definition store_semid := Sassign (Efield (Evar _run MainClose.t_run) _semid tint) (Etempvar _t'7 tint).
Local Definition after_create :=
  match MainMmap.after_check with
  | Ssequence _ (Ssequence _ (Ssequence _ rest)) => rest
  | _ => Sskip
  end.
Definition main_ipc_tail := Ssequence (Ssequence (Ssequence load_capacity create_call) store_semid) after_create.

Theorem main_after_trace_generated :
  MainMmap.after_check = Ssequence MainSharedInit.init_buffer (Ssequence MainSharedInit.init_trace_count main_ipc_tail).
Proof. reflexivity. Qed.

Local Lemma linked_create_symbol :
  match ProgramLink.linked with
  | Some program => exists fn, Genv.find_symbol (globalenv program) _ipc_create = Some fn /\
      Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal IpcCreateInit.linked_create)
  | None => False
  end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Definition create_cont k le te b cap := Kcall (Some _t'7) MainMmap.linked_main le
  (PTree.set _t'24 (Vint (Int.repr cap)) (MainTraceInit.trace_init_temps te b cap))
  (Kseq store_semid (Kseq after_create k)).
Definition main_waits_for_ipc_create k le te b cap m :=
  Callstate (Ctypes.Internal IpcCreateInit.linked_create) [Vint (Int.repr cap)] (create_cont k le te b cap) m.

Local Ltac next_control solve_step :=
  eapply Relation_Operators.rt1n_trans; [split; [solve_step | reflexivity] |].

Local Lemma main_trace_init_enters_create program k le te b cfg cap jm F :
  ProgramLink.linked = Some program -> le ! _config = Some (cfg, MainClose.t_config) -> le ! _ipc_create = None ->
  app_pred (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * F) (m_phi jm) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (MainTraceInit.after_trace_init k le te b cap main_ipc_tail (m_dry jm))
    (main_waits_for_ipc_create k le te b cap (m_dry jm)).
Proof.
  intros Linked Config Unshadowed Own.
  pose proof linked_create_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Sym & Fun).
  pose proof MainBufferEntry.linked_layouts as Layout. rewrite Linked in Layout. destruct Layout as (Capacity & _).
  pose proof (MainBufferEntry.load_capacity jm cap cfg F Own) as Load.
  unfold MainTraceInit.after_trace_init, main_ipc_tail.
  do 3 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(unfold load_capacity; eapply ClightLocal.step_set with (v := Vint (Int.repr cap));
    eapply MainBufferEntry.eval_capacity; eassumption).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  eapply Relation_Operators.rt1n_trans with (y := main_waits_for_ipc_create k le te b cap (m_dry jm));
    [split | apply Relation_Operators.rt1n_refl].
  - unfold create_call, main_waits_for_ipc_create, create_cont.
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := [tuint]) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
      * now apply eval_Evar_global.
      * apply deref_loc_reference. reflexivity.
    + eapply eval_Econs with (v1 := Vint (Int.repr cap)); [apply eval_Etempvar, PTree.gss | reflexivity | constructor].
    + exact Fun.
    + reflexivity.
  - reflexivity.
Qed.

(* The capacity used by semget's caller comes from the same Config field
   that was used for buffer_init. Its share and the whole caller frame
   survive until ipc_create issues its first system call. *)
Theorem main_after_trace_reaches_semget program w pid p k le te b cfg cap tail jm view F :
  ProgramLink.linked = Some program -> le ! _config = Some (cfg, MainClose.t_config) -> le ! _ipc_create = None ->
  MainMmap.after_check = Ssequence MainSharedInit.init_buffer (Ssequence MainSharedInit.init_trace_count tail) ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainTraceInit.after_trace_init k le te b cap tail (m_dry jm)) ->
  ProcessCore.mapping w = Some view -> Mem.valid_block (m_dry jm) (ProcessCore.shared_block view) ->
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) * F) (m_phi jm) ->
  exists after at_call values arg,
    ProcessSequential.scheduled_c_steps (globalenv program) pid w after /\
    PTree.get pid (ProcessCore.processes after) = Some (ProcessCore.process (ProcessCore.parent_pid p)
       (ProcessCore.errno_cell p) (ProcessCore.Running
         (IpcCreateEntry.waiting_for_semget (create_cont k le te b cap) values arg cap (m_dry at_call)))) /\
    ProcessCore.mapping after = Some view /\ ProcessCore.semaphore_set after = ProcessCore.semaphore_set w /\
    ProcessCore.import_shared (Some view) (m_dry at_call) = Some (m_dry at_call) /\
    app_pred (MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) *
      (F * IpcCreateEntry.stack_cells values arg)) (m_phi at_call) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry at_call) /\
    ProductionConfigImage.image_frame (m_dry jm) (m_dry at_call) /\
    writes_only [] (m_dry jm) (m_dry at_call) /\ ~ Mem.valid_block (m_dry jm) values /\ ~ Mem.valid_block (m_dry jm) arg /\
    values <> ProcessCore.shared_block view /\ arg <> ProcessCore.shared_block view.
Proof.
  intros Linked Config Scope Tail Present Live Map Valid Import Own.
  rewrite main_after_trace_generated in Tail. injection Tail as <-.
  pose proof (main_trace_init_enters_create program k le te b cfg cap jm F Linked Config Scope Own) as Call.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Call Import) as Segment.
  pose proof (ProcessSequential.ordinary_view_path_schedules _ pid _ _ Segment w p Present Live Map) as Before.
  set (s := main_waits_for_ipc_create _ _ _ _ _ _) in *.
  set (at_create := ProcessSequential.install_view w pid p (s, Some view)) in Before.
  destruct (IpcCreateEntry.scheduled_ipc_create_reaches_semget program at_create pid
    (ProcessCore.process (ProcessCore.parent_pid p) (ProcessCore.errno_cell p) (ProcessCore.Running s))
    (create_cont k le te b cap) jm cap view _ Linked (PTree.gss _ _ _) eq_refl eq_refl Valid Import Own)
    as (after & at_call & values & arg & Steps & Found & Current & Sem & Sync & Frame & Private).
  exists after, at_call, values, arg. split.
  - apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; eassumption.
  - split; [exact Found |]. split; [exact Current |]. split; [exact Sem |]. split; [exact Sync |].
    split; [now rewrite <- sepcon_assoc | exact Private].
Qed.
