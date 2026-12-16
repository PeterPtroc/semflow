From SemFlow Require Import StartupWrites.
From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Errors Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSequential.
From SemFlow Require ClightLocal MainClose MainIpcEntry MainMmap ProcessLinuxFile ProcessPrivateStore ProgramLink.
From SemFlow Require ScalarFieldStore WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Definition linked_run_children := ProgramLink.rename_func MainMmap.main_rename f_run_children.
Local Definition children_sym := MainMmap.main_rename _run_children.
Local Definition run_type := MainClose.t_run.
Local Definition cfg_type := MainClose.t_config.
Local Definition children_types := [tptr run_type; tptr cfg_type; tptr tbool].
Local Definition children_decl := Tfunction children_types tint cc_default.
Local Definition semid_field := [StructField _semid].
Local Definition semid_expr := Efield (Evar _run run_type) _semid tint.
Local Definition after_guard :=
  match MainIpcEntry.after_create with Ssequence _ tail => tail | _ => Sskip end.
Local Definition semid_failure :=
  match MainIpcEntry.after_create with
  | Ssequence (Ssequence _ (Sifthenelse _ failed _)) _ => failed
  | _ => Sskip
  end.
Local Definition save_semid := Sset _t'23 semid_expr.
Local Definition semid_guard := Sifthenelse
  (Ebinop Oeq (Etempvar _t'23 tint) (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) tint)
  semid_failure Sskip.
Local Definition children_call := Scall (Some _t'8) (Evar children_sym children_decl)
  [Eaddrof (Evar _run run_type) (tptr run_type); Eaddrof (Evar _config cfg_type) (tptr cfg_type);
   Eaddrof (Evar _all_reaped tbool) (tptr tbool)].
Local Definition children_result :=
  match after_guard with Ssequence (Ssequence _ on_reply) _ => on_reply | _ => Sskip end.
Local Definition after_children :=
  match after_guard with Ssequence _ tail => tail | _ => Sskip end.
Local Definition returned_temps k le te b cap sid :=
  match MainIpcEntry.create_cont k le te b cap with Kcall _ _ _ old _ => PTree.set _t'7 (Vint sid) old
  | _ => te end.
Definition children_cont k le te b cap sid := Kcall (Some _t'8) MainMmap.linked_main le
  (PTree.set _t'23 (Vint sid) (returned_temps k le te b cap sid)) (Kseq children_result (Kseq after_children k)).
Definition main_waits_for_children k le te run cfg reaped b cap sid m :=
  Callstate (Ctypes.Internal linked_run_children) [Vptr run Ptrofs.zero; Vptr cfg Ptrofs.zero; Vptr reaped Ptrofs.zero]
    (children_cont k le te b cap sid) m.

Local Definition resolved_children (program : Clight.program) :=
  match Genv.find_symbol (globalenv program) children_sym with
  | Some fn => Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal linked_run_children)
  | None => False
  end.
Local Definition semid_offset (program : Clight.program) :=
  match PTree.get _Run (prog_comp_env program) with
  | Some co => Ctypes.field_offset (prog_comp_env program) _semid (co_members co) = OK (8, Full)
  | None => False
  end.
Local Lemma linked_runtime_sites :
  match ProgramLink.linked with
  | Some program => resolved_children program /\ semid_offset program
  | None => False
  end.
Proof. vm_compute. now split. Qed.

Local Lemma store_run_semid jm run shared old sid F :
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) shared old * F) (m_phi jm) ->
  exists after,
    Mem.store Mint32 (m_dry jm) run 8 (Vint sid) = Some (m_dry after) /\
    app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) shared sid * F) (m_phi after).
Proof.
  intro Own. set (ptr := Vptr run Ptrofs.zero) in *.
  assert (Field : field_compatible run_type semid_field ptr).
  { unfold semid_field. rewrite field_compatible_cons. split; [vm_compute; auto |].
    exact (WritevMemory.data_at_facts_in_frame jm Tsh run_type (shared, Vint old) ptr F Own). }
  destruct (@ScalarFieldStore.store_owned_scalar_field MainWait.CompSpecs jm run_type semid_field Mint32
    (shared, Vint old) (Vint sid) (Vint sid) ptr F Field eq_refl eq_refl
    (JMeq_refl _) I (decode_encode_val_general (Vint sid) Mint32 Mint32) Own) as (after & Store & _ & Frame).
  rewrite field_compatible_field_address in Store by exact Field.
  exists after. split; [exact Store | exact Frame].
Qed.

Local Lemma eval_semid_lhs program le te m run :
  ProgramLink.linked = Some program -> le ! _run = Some (run, run_type) ->
  @Clight.eval_lvalue (globalenv program) le te m semid_expr run (Ptrofs.repr 8) Full.
Proof.
  intros Linked Run. pose proof linked_runtime_sites as Sites. rewrite Linked in Sites.
  destruct Sites as (_ & Offset). unfold semid_offset in Offset.
  destruct (PTree.get _Run (prog_comp_env program)) as [co|] eqn:Find; [|contradiction].
  unfold semid_expr. change (Ptrofs.repr 8) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 8)).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 8) (co := co);
    [|reflexivity | exact Find | exact Offset].
  eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Evar_local.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Ltac next_control solve_step :=
  eapply Relation_Operators.rt1n_trans; [split; [solve_step | reflexivity] |].

Local Lemma main_semid_guard_enters_children program k le te run cfg reaped b cap sid m :
  ProgramLink.linked = Some program -> le ! _run = Some (run, run_type) ->
  le ! _config = Some (cfg, cfg_type) -> le ! _all_reaped = Some (reaped, tbool) -> le ! children_sym = None ->
  0 <= Int.signed sid -> Mem.load Mint32 m run 8 = Some (Vint sid) ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (State MainMmap.linked_main MainIpcEntry.after_create k le (returned_temps k le te b cap sid) m)
    (main_waits_for_children k le te run cfg reaped b cap sid m).
Proof.
  intros Linked Run Config Reaped Unshadowed Nonnegative Load.
  pose proof linked_runtime_sites as Sites. rewrite Linked in Sites. destruct Sites as (Fun & _).
  unfold resolved_children in Fun.
  destruct (Genv.find_symbol (globalenv program) children_sym) as [fn|] eqn:Sym; [|contradiction].
  change MainIpcEntry.after_create with (Ssequence (Ssequence save_semid semid_guard) after_guard).
  do 2 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(unfold save_semid; eapply ClightLocal.step_set with (v := Vint sid);
    eapply eval_Elvalue with (loc := run) (ofs := Ptrofs.repr 8) (bf := Full);
    [eapply eval_semid_lhs; eassumption | eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load]]).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  assert (Int.eq sid Int.mone = false) as Diff.
  { apply Int.eq_false. intro Equal. subst sid. vm_compute in Nonnegative. congruence. }
  next_control ltac:(unfold semid_guard; eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint sid) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity]
       | change (Some (Val.of_bool (Int.eq sid Int.mone)) = Some (Vint Int.zero)); now rewrite Diff]
    | reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  change after_guard with (Ssequence (Ssequence children_call children_result) after_children).
  do 2 (next_control ltac:(apply ClightLocal.step_seq)).
  eapply Relation_Operators.rt1n_trans with (y := main_waits_for_children k le te run cfg reaped b cap sid m);
    [split | apply Relation_Operators.rt1n_refl].
  - unfold children_call, main_waits_for_children, children_cont.
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := children_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
      * now apply eval_Evar_global.
      * apply deref_loc_reference. reflexivity.
    + do 3 (eapply eval_Econs; [apply eval_Eaddrof, eval_Evar_local; eassumption | reflexivity |]); constructor.
    + exact Fun.
    + reflexivity.
  - reflexivity.
Qed.

Theorem main_stores_semid_and_calls_children program w pid p k le te run cfg reaped b cap sid old jm view F :
  ProgramLink.linked = Some program -> le ! _run = Some (run, run_type) ->
  le ! _config = Some (cfg, cfg_type) -> le ! _all_reaped = Some (reaped, tbool) -> le ! children_sym = None ->
  0 <= Int.signed sid -> run <> shared_block view ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (Returnstate (Vint sid) (MainIpcEntry.create_cont k le te b cap) (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) old * F) (m_phi jm) ->
  exists after ready,
    scheduled_c_steps (globalenv program) pid w after /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (main_waits_for_children k le te run cfg reaped b cap sid (m_dry ready)))) /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry ready) /\ ProductionConfigImage.image_frame (m_dry jm) (m_dry ready) /\
    writes_only [run] (m_dry jm) (m_dry ready) /\
    app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) sid * F) (m_phi ready).
Proof.
  intros Linked Run Config Reaped Unshadowed Sid Private Found Live Map Imported Owned.
  destruct (store_run_semid jm run _ old sid F Owned) as (ready & Store & Frame).
  pose proof (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Imported Private Store) as Sync.
  pose proof (shared_snapshot_round_trip _ _ _ Imported) as Export.
  pose proof (shared_snapshot_round_trip _ _ _ Sync) as ExportReady.
  assert (Load : Mem.load Mint32 (m_dry ready) run 8 = Some (Vint sid)) by
    (rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity).
  pose proof (main_semid_guard_enters_children program k le te run cfg reaped b cap sid (m_dry ready)
    Linked Run Config Reaped Unshadowed Sid Load) as Guard.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Guard Sync) as Tail.
  assert (Prefix : Smallstep.star ordinary_view_step (globalenv program)
    (Returnstate (Vint sid) (MainIpcEntry.create_cont k le te b cap) (m_dry jm), Some view) E0
    (main_waits_for_children k le te run cfg reaped b cap sid (m_dry ready), Some view)).
  { do 2 (eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity];
      [eapply OrdinaryViewStep with (synchronized := m_dry jm);
        [exact Imported | first [apply ClightLocal.step_returnstate | apply ClightLocal.step_skip_seq] | exact Export] |]).
    eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity].
    - eapply OrdinaryViewStep with (synchronized := m_dry jm).
      + exact Imported.
      + unfold MainIpcEntry.store_semid. eapply ClightLocal.step_assign with (loc := run) (ofs := Ptrofs.repr 8)
          (bf := Full) (v2 := Vint sid) (v := Vint sid).
        * eapply eval_semid_lhs; eassumption.
        * apply eval_Etempvar, PTree.gss.
        * reflexivity.
        * eapply assign_loc_value with (chunk := Mint32); [reflexivity | exact Store].
      + exact ExportReady.
    - eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [|exact Tail | reflexivity].
      apply OrdinaryViewStep with (synchronized := m_dry ready); [exact Sync | apply ClightLocal.step_skip_seq | exact ExportReady]. }
  eexists _, ready. split.
  - exact (ordinary_view_path_schedules _ pid _ _ Prefix w p Found Live Map).
  - split; [apply PTree.gss |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [exact Sync |]. split; [eapply ScalarImage.store_scalar_frame; [exact Store|constructor]|].
    split; [eapply ProductionConfigImage.image_scalar_store; [exact Store|constructor]|].
    split; [eapply writes_store; [exact Store|now left]|exact Frame].
Qed.
