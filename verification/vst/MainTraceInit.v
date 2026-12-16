From SemFlow Require Import StartupWrites.
From Coq Require Import Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From VST.veric Require compcert_rmaps.
From compcert Require Import Errors Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait.
From SemFlow Require ClightLocal MainBufferEntry MainBufferResources MainBufferReturn.
From SemFlow Require MainClose MainMapOwnership MainMapRequest MainMmap MainSharedInit SharedInit.
From SemFlow Require ProcessCore ProcessLinuxFile ProcessSequential ProcessSleep ProcessWritev ProgramLink SharedStoreView.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Local Definition trace_count_lhs :=
  Efield (Ederef (Etempvar _t'25 (tptr MainClose.t_shared)) MainClose.t_shared) _trace_count tuint.
Local Definition trace_count_set := Sassign trace_count_lhs (Econst_int (Int.repr 0) tint).
Local Definition trace_init_temps te b cap :=
  PTree.set _t'25 (Vptr b Ptrofs.zero) (MainBufferEntry.captured_init_temps te b cap).
Local Definition at_trace_store k le te b cap tail m :=
  State MainMmap.linked_main trace_count_set (Kseq tail k) le (trace_init_temps te b cap) m.
Definition after_trace_init k le te b cap tail m :=
  State MainMmap.linked_main tail k le (trace_init_temps te b cap) m.

Local Definition trace_count_offset (program : Clight.program) :=
  match PTree.get _Shared (prog_comp_env program) with
  | Some co => Ctypes.field_offset (prog_comp_env program) _trace_count (co_members co) = OK (788, Full)
  | None => False
  end.

Local Lemma linked_trace_count_offset :
  match ProgramLink.linked with Some program => trace_count_offset program | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma eval_trace_count_lvalue program le te m b cap :
  ProgramLink.linked = Some program ->
  @Clight.eval_lvalue (globalenv program) le (trace_init_temps te b cap) m trace_count_lhs b (Ptrofs.repr 788) Full.
Proof.
  intro Linked. pose proof linked_trace_count_offset as Layout. rewrite Linked in Layout.
  unfold trace_count_offset in Layout.
  destruct (PTree.get _Shared (prog_comp_env program)) as [co|] eqn:Found; [|contradiction].
  unfold trace_count_lhs.
  change (Ptrofs.repr 788) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 788)).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 788) (co := co);
    [|reflexivity | exact Found | exact Layout].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Ederef. constructor. apply PTree.gss.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Ltac next_control solve_step :=
  eapply Relation_Operators.rt1n_trans; [split; [solve_step | reflexivity] |].

Local Lemma buffer_return_reaches_trace_store program k le te run b cap tail m :
  ProgramLink.linked = Some program -> le ! _run = Some (run, MainClose.t_run) ->
  Mem.load Mptr m run 0 = Some (Vptr b Ptrofs.zero) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate Vundef (MainBufferEntry.buffer_continuation k le te b cap tail) m)
    (at_trace_store k le te b cap tail m).
Proof.
  intros Linked Run Load. unfold MainBufferEntry.buffer_continuation, MainSharedInit.init_trace_count.
  next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_set with (v := Vptr b Ptrofs.zero);
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full);
    [eapply MainMmap.eval_run_shared; eassumption | eapply deref_loc_value with (chunk := Mptr); [reflexivity | exact Load]]).
  next_control ltac:(apply ClightLocal.step_skip_seq). apply Relation_Operators.rt1n_refl.
Qed.

(* The VST store and the actual assignment use the same dry memory.
   This is the non-atomic pre-fork initialization in main.c. *)
From SemFlow Require Import ScalarImage ProductionConfigImage.

Theorem main_buffer_return_initializes_trace program w pid p k le te run b cap tail sid jm R view now sleeps out :
  let addr := Vptr b Ptrofs.zero in
  let run_args := MainClose.run_args Tsh (Vptr run Ptrofs.zero) addr sid in
  let pool := MainSharedInit.initialized_shared cap addr in
  ProgramLink.linked = Some program -> PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (Returnstate Vundef (MainBufferEntry.buffer_continuation k le te b cap tail) (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> PTree.get pid sleeps = None ->
  ProcessCore.mapping w = Some view -> ProcessCore.shared_block view = b ->
  ProcessCore.import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (run_args * (pool * R)) (m_phi jm) ->
  exists after returned next,
    ProcessLinuxFile.linux_file_c_steps pid
      (ProcessWritev.file_host (ProcessSleep.timed_host w now sleeps) out)
      (ProcessWritev.file_host (ProcessSleep.timed_host after now sleeps) out) /\
    PTree.get pid (ProcessCore.processes after) = Some (ProcessCore.process
      (ProcessCore.parent_pid p) (ProcessCore.errno_cell p)
      (ProcessCore.Running (after_trace_init k le te b cap tail (m_dry returned)))) /\
    ProcessCore.mapping after = Some next /\ ProcessCore.shared_block next = b /\
    length (ProcessCore.shared_bytes next) = length (ProcessCore.shared_bytes view) /\
    ProcessCore.import_shared (Some next) (m_dry returned) = Some (m_dry returned) /\
    Mem.load Mint32 (m_dry returned) b 788 = Some (Vint Int.zero) /\
    compcert_rmaps.RML.R.ghost_of (m_phi returned) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    scalar_frame (m_dry jm) (m_dry returned) /\ image_frame (m_dry jm) (m_dry returned) /\
    writes_only [b] (m_dry jm) (m_dry returned) /\
    app_pred (run_args * (pool * R)) (m_phi returned).
Proof.
  cbn zeta. intros Linked Present Live Run Awake Map Block Sync Own.
  pose proof (MainMapOwnership.load_mapped_reply _ _ _ _ _ Own) as Load.
  set (run_args := MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) sid) in *.
  set (pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero)) in *.
  rewrite <- sepcon_assoc, (sepcon_comm run_args pool), sepcon_assoc in Own.
  destruct (MainBufferResources.trace_count_store_preserves_pool jm b cap (run_args * R) Own)
    as (returned & Store & Ghost & OwnAfter).
  rewrite <- sepcon_assoc, (sepcon_comm pool run_args), sepcon_assoc in OwnAfter.
  destruct (SharedStoreView.scalar_store_synchronizes_view _ _ _ _ _ _ _ _ Sync Store)
    as (next & Export & Reimport & SameBlock & Len).
  set (Continuation := MainBufferEntry.buffer_continuation k le te b cap tail) in *.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _
    (buffer_return_reaches_trace_store program k le te run b cap tail (m_dry jm) Linked Run Load) Sync) as Prefix.
  assert (Smallstep.star ProcessSequential.ordinary_view_step (globalenv program)
    (Returnstate Vundef Continuation (m_dry jm), Some view) E0
    (after_trace_init k le te b cap tail (m_dry returned), Some next)) as Path.
  { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Prefix | | reflexivity].
    eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
      (s2 := (State MainMmap.linked_main Sskip (Kseq tail k) le (trace_init_temps te b cap) (m_dry returned), Some next)).
    - apply ProcessSequential.OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync | | exact Export].
      cbn [ProcessCore.with_mem]. unfold at_trace_store, trace_count_set.
      eapply ClightLocal.step_assign with (loc := b) (ofs := Ptrofs.repr 788) (bf := Full)
        (v2 := Vint Int.zero) (v := Vint Int.zero).
      + exact (eval_trace_count_lvalue _ _ _ _ _ _ Linked).
      + constructor.
      + reflexivity.
      + eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact Store].
    - apply ProcessLinuxFile.unchanged_c_steps_view; [|exact Reimport].
      next_control ltac:(apply ClightLocal.step_skip_seq). apply Relation_Operators.rt1n_refl.
    - reflexivity. }
  pose proof (ProcessSequential.ordinary_view_path_schedules _ pid _ _ Path w p Present Live Map) as Segment.
  pose proof (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid _ _ now sleeps out Linked Awake Segment)
    as Scheduled.
  eexists _, returned, next. split; [exact Scheduled |]. split; [apply PTree.gss |]. split; [reflexivity |].
  split; [congruence |]. split; [exact Len |]. split; [exact Reimport |].
  split; [rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity |].
  split; [exact Ghost|]. split; [eapply store_scalar_frame; [exact Store|constructor]|].
  split; [eapply image_scalar_store; [exact Store|constructor]|]. split; [eapply writes_store; [exact Store|now left]|exact OwnAfter].
Qed.

Theorem main_mmap_event_initializes_trace program w replied pid p k le te run cfg b cap sid jm R now sleeps out :
  let addr := Vptr b Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid (ProcessCore.Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _buffer_init = None -> PTree.get pid sleeps = None -> 2 <= cap <= 32 ->
  app_pred (MainClose.run_args Tsh run_addr Vundef sid * (capacity * R)) (m_phi jm) ->
  exists after returned view tail,
    ProcessLinuxFile.linux_file_c_steps pid
      (ProcessWritev.file_host (ProcessSleep.timed_host replied now sleeps) out)
      (ProcessWritev.file_host (ProcessSleep.timed_host after now sleeps) out) /\
    PTree.get pid (ProcessCore.processes after) = Some (ProcessCore.process
      (ProcessCore.parent_pid p) (ProcessCore.errno_cell p)
      (ProcessCore.Running (after_trace_init k le te b cap tail (m_dry returned)))) /\
    ProcessCore.mapping after = Some view /\ ProcessCore.shared_block view = b /\
    length (ProcessCore.shared_bytes view) = length (SharedInit.zero_bytes SharedInit.shared_size) /\
    ProcessCore.import_shared (Some view) (m_dry returned) = Some (m_dry returned) /\
    scalar_image (m_dry returned) b /\ MainMapOwnership.mapped_frame b (m_dry jm) (m_dry returned) /\
    writes_only [run;b] (m_dry jm) (m_dry returned) /\
    Mem.load Mint32 (m_dry returned) b 788 = Some (Vint Int.zero) /\
    app_pred (MainClose.run_args Tsh run_addr addr sid *
      (capacity * (MainSharedInit.initialized_shared cap addr * R))) (m_phi returned) /\
    MainMmap.after_check = Ssequence MainSharedInit.init_buffer (Ssequence MainSharedInit.init_trace_count tail).
Proof.
  cbn zeta. intros Linked Mapped Present Live Run Config Global Awake Bounds Own.
  destruct (MainBufferReturn.main_mmap_event_returns_initialized_pool program w replied pid p k le te run cfg b cap sid jm R
    now sleeps out Linked Mapped Present Live Run Config Global Awake Bounds Own)
    as (middle & jm1 & initial_view & tail & BufferPath & Current & Map & Block & Length & _ & Import & Image & Publish & Writes & Pool & Tail).
  set (capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero)) in *.
  set (shared := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero)) in *.
  rewrite <- (sepcon_assoc capacity shared), (sepcon_comm capacity shared), (sepcon_assoc shared) in Pool.
  destruct (main_buffer_return_initializes_trace program middle pid _ k le te run b cap tail sid jm1
    (capacity * R) initial_view now sleeps out Linked Current eq_refl Run Awake Map Block Import Pool)
    as (after & returned & view & TracePath & Found & NewMap & NewBlock & NewLength & Sync & Cleared & _ & Keep & TraceImage & TraceWrites & Final).
  exists after, returned, view, tail. split.
  - apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; eassumption.
  - split; [exact Found |]. split; [exact NewMap |]. split; [exact NewBlock |].
    split; [congruence |]. split; [exact Sync |]. split; [exact (Keep _ Image)|].
    split; [intros d Selected a Before; now apply TraceImage, Publish|].
    split; [eapply writes_join; [exact Writes|eapply writes_one; [exact TraceWrites|now right;left]]|]. split; [exact Cleared |].
    split; [|exact Tail].
    rewrite <- (sepcon_assoc shared capacity), (sepcon_comm shared capacity), (sepcon_assoc capacity) in Final.
    exact Final.
Qed.
