From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_ops compcert_rmaps semax_call.
From compcert Require Import Errors Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ClightControl Ipc IpcClight ProcessCore ProcessSequential SysV.
From SemFlow Require ClightLocal ClightPrivateField IpcApply IpcCreateInit ProcessLinuxFile ProcessStackView ProgramLink SemopMemory WritevMemory.
Import JuicyMemOps.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.

Definition mutex_function (unlock : bool) := ProgramLink.rename_func IpcCreateInit.ipc_global
  (if unlock then f_ipc_unlock else f_ipc_lock).
Definition mutex_batch (unlock : bool) := if unlock then unlock_batch else lock_batch.
Definition mutex_env b := PTree.set _change (b, t_sembuf) empty_env.
Definition mutex_temps unlock sid := PTree.set _semid (Vint sid) (create_undef_temps (fn_temps (mutex_function unlock))).
Definition mutex_return := Sreturn (Some (Etempvar _t'1 tint)).
Definition mutex_cont k unlock sid b := Kcall (Some _t'1) (mutex_function unlock) (mutex_env b)
  (mutex_temps unlock sid) (Kseq mutex_return k).
Definition at_mutex k unlock sid m := Callstate (Internal (mutex_function unlock)) [Vint sid] k m.

Local Definition at_mutex_body k unlock sid b stmt m :=
  State (mutex_function unlock) stmt k (mutex_env b) (mutex_temps unlock sid) m.

Local Definition mutex_stack_layout ge := @Ctypes.sizeof ge t_sembuf = 6.
Local Lemma linked_mutex_stack_layout :
  match ProgramLink.linked with Some program => mutex_stack_layout (globalenv program) | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma allocate_mutex_frame program unlock sid jm (F : mpred) :
  ProgramLink.linked = Some program -> app_pred F (m_phi jm) ->
  exists after b,
    function_entry2 (globalenv program) (mutex_function unlock) [Vint sid] (m_dry jm)
      (mutex_env b) (mutex_temps unlock sid) (m_dry after) /\
    ~ Mem.valid_block (m_dry jm) b /\ ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at_ Tsh t_sembuf (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Linked Frame.
  pose proof linked_mutex_stack_layout as Layout. rewrite Linked in Layout. unfold mutex_stack_layout in Layout.
  destruct (juicy_mem_alloc jm 0 6) as (after & b) eqn:Alloc.
  assert (Juicy : alloc_juicy_variables (globalenv program) empty_env jm (fn_vars (mutex_function unlock)) = (mutex_env b, after)).
  { assert (Vars : fn_vars (mutex_function unlock) = [(_change, t_sembuf)]) by now destruct unlock.
    rewrite Vars. cbn [alloc_juicy_variables]. now rewrite Layout, Alloc. }
  exists after, b. split.
  - apply function_entry2_intro.
    + destruct unlock; vm_compute; repeat constructor; cbn; intuition discriminate.
    + destruct unlock; vm_compute; repeat constructor; cbn; intuition discriminate.
    + destruct unlock; unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence.
    + exact (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)).
    + now destruct unlock.
  - split.
    + eapply Mem.fresh_block_alloc. symmetry. eapply juicy_mem_alloc_succeeds. exact Alloc.
    + split.
      * pose proof (alloc_juicy_variables_ghost (fn_vars (mutex_function unlock)) (globalenv program) empty_env jm) as Ghost. rewrite Juicy in Ghost. exact Ghost.
      * assert (Owned : app_pred (F * data_at_ Tsh t_sembuf (Vptr b Ptrofs.zero))%logic (m_phi after)).
        { rewrite <- memory_block_data_at_.
          - eapply juicy_mem_alloc_block; [exact Alloc | exact Frame | vm_compute; split; congruence].
          - unfold field_compatible, size_compatible, align_compatible;
              repeat split; try reflexivity; try exact I;
              try (apply la_env_cs_sound; reflexivity); vm_compute; congruence. }
        eapply WritevMemory.use_derives; [|exact Owned]. cancel.
Qed.

Inductive ChangeField := Number | Delta | Flags.
Local Definition member fld := match fld with Number => _sem_num | Delta => _sem_op | Flags => _sem_flg end.
Local Definition member_type fld := match fld with Number => tushort | _ => tshort end.
Local Definition member_offset fld : Z := match fld with Number => 0 | Delta => 2 | Flags => 4 end.
Local Definition member_chunk fld := match fld with Number => Mint16unsigned | _ => Mint16signed end.
Local Definition member_path fld := [StructField (member fld)].
Local Definition member_lhs fld := Efield (Evar _change t_sembuf) (member fld) (member_type fld).
Local Definition delta_expr (unlock : bool) := if unlock then Econst_int Int.one tint else Eunop Oneg (Econst_int Int.one tint) tint.
Local Definition member_rhs unlock fld := match fld with
  | Number => Econst_int Int.zero tint | Delta => delta_expr unlock | Flags => Econst_int (Int.repr 4096) tint end.
Local Definition member_word (unlock : bool) fld := match fld with
  | Number => Int.zero | Delta => if unlock then Int.one else Int.mone | Flags => Int.repr 4096 end.
Local Definition member_value (unlock : bool) fld : reptype (nested_field_type t_sembuf (member_path fld)).
Proof. destruct fld; [exact (Vint (member_word unlock Number))
  | exact (Vint (member_word unlock Delta)) | exact (Vint (member_word unlock Flags))]. Defined.
Local Definition write_change unlock fld := Sassign (member_lhs fld) (member_rhs unlock fld).
Local Definition apply_types := [tint; tptr t_sembuf; tulong].
Local Definition invoke_apply := Scall (Some _t'1)
  (Evar (IpcCreateInit.ipc_global _apply) (Tfunction apply_types tint cc_default))
  [Etempvar _semid tint; Eaddrof (Evar _change t_sembuf) (tptr t_sembuf); Econst_int Int.one tint].
Local Definition after_fields := Ssequence invoke_apply mutex_return.
Local Definition field_initializers unlock := Ssequence (write_change unlock Number)
  (Ssequence (write_change unlock Delta) (Ssequence (write_change unlock Flags) after_fields)).
Local Lemma mutex_body_code unlock : fn_body (mutex_function unlock) = field_initializers unlock.
Proof. now destruct unlock. Qed.

Local Definition member_layout ge fld := match PTree.get _sembuf (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge (member fld) (co_members co) = OK (member_offset fld, Full)
  | None => False end.
Local Lemma linked_member_layout fld : match ProgramLink.linked with
  | Some program => member_layout (globalenv program) fld | None => False end.
Proof. destruct fld; vm_compute; reflexivity. Qed.

Local Lemma evaluate_member ge b te m fld :
  member_layout ge fld ->
  @Clight.eval_lvalue ge (mutex_env b) te m (member_lhs fld) b (Ptrofs.repr (member_offset fld)) Full.
Proof.
  unfold member_layout. destruct (PTree.get _sembuf (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  intro Layout. unfold member_lhs.
  rewrite <- Ptrofs.add_zero_l with (x := Ptrofs.repr (member_offset fld)).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (id := _sembuf) (co := co) (delta := member_offset fld).
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_local, PTree.gss.
    + apply deref_loc_copy. reflexivity.
  - reflexivity.
  - exact Composite.
  - exact Layout.
Qed.

Local Lemma evaluate_member_rhs ge b te m unlock fld :
  @Clight.eval_expr ge (mutex_env b) te m (member_rhs unlock fld) (Vint (member_word unlock fld)).
Proof.
  destruct fld, unlock; try constructor.
  eapply eval_Eunop with (v1 := Vint Int.one); constructor.
Qed.

Lemma mutex_field_store program k unlock sid b jm view fld contents tail F :
  ProgramLink.linked = Some program -> b <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh t_sembuf contents (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step (globalenv program)
      (at_mutex_body (Kseq tail k) unlock sid b (write_change unlock fld) (m_dry jm), Some view) E0
      (at_mutex_body (Kseq tail k) unlock sid b Sskip (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t_sembuf (upd_reptype t_sembuf (member_path fld) contents (member_value unlock fld))
      (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Linked Private Current Owned.
  pose proof (linked_member_layout fld) as Layout. rewrite Linked in Layout.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Valid.
  assert (Compatible : field_compatible t_sembuf (member_path fld) (Vptr b Ptrofs.zero)).
  { unfold member_path. rewrite field_compatible_cons.
    change (in_members (member fld) (co_members (get_co _sembuf)) /\ field_compatible t_sembuf [] (Vptr b Ptrofs.zero)).
    split; [apply compute_in_members_true_iff; destruct fld; vm_compute; reflexivity | exact Valid]. }
  assert (Address : field_address t_sembuf (member_path fld) (Vptr b Ptrofs.zero) = Vptr b (Ptrofs.repr (member_offset fld))).
  { rewrite field_compatible_field_address by exact Compatible. now destruct fld. }
  destruct (ClightPrivateField.private_field_assignment (globalenv program) (mutex_function unlock) (Kseq tail k)
    (mutex_env b) (mutex_temps unlock sid) jm view b Ptrofs.zero (Ptrofs.repr (member_offset fld)) t_sembuf
    (member_path fld) (member_chunk fld) contents (member_value unlock fld) (member_lhs fld) (member_rhs unlock fld)
    (Vint (member_word unlock fld)) (Vint (member_word unlock fld)) F Private Current Compatible Address
    ltac:(now destruct fld) ltac:(now destruct fld) ltac:(now destruct fld) (evaluate_member _ _ _ _ _ Layout)
    (evaluate_member_rhs _ _ _ _ _ _) ltac:(now destruct fld, unlock)
    ltac:(destruct fld; exact (JMeq_refl _))
    ltac:(destruct fld, unlock; vm_compute; intuition discriminate)
    ltac:(destruct fld, unlock; vm_compute; reflexivity) Owned)
    as (after & Store & Synced & Ghost & Updated).
  exists after. exact (conj Store (conj Synced (conj Ghost Updated))).
Qed.

Local Lemma field_update program k unlock sid b jm view fld contents tail F :
  ProgramLink.linked = Some program -> b <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh t_sembuf contents (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (at_mutex_body k unlock sid b (Ssequence (write_change unlock fld) tail) (m_dry jm), Some view) E0
      (at_mutex_body k unlock sid b tail (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t_sembuf (upd_reptype t_sembuf (member_path fld) contents (member_value unlock fld))
      (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Linked Private Current Owned.
  destruct (mutex_field_store program k unlock sid b jm view fld contents tail F Linked Private Current Owned)
    as (after & Store & Synced & Ghost & Updated).
  exists after. split; [|exact (conj Synced (conj Ghost Updated))].
  unfold at_mutex_body. eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity].
  - apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | apply ClightLocal.step_seq |].
    exact (shared_snapshot_round_trip _ _ _ Current).
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [exact Store | | reflexivity].
    eapply Smallstep.star_one. apply OrdinaryViewStep with (synchronized := m_dry after);
      [exact Synced | apply ClightLocal.step_skip_seq | exact (shared_snapshot_round_trip _ _ _ Synced)].
Qed.

Lemma mutex_apply_path program k unlock sid b :
  ProgramLink.linked = Some program ->
  control_path (globalenv program) (at_mutex_body k unlock sid b after_fields)
    (IpcApply.at_ipc_apply (mutex_cont k unlock sid b) sid (Vptr b Ptrofs.zero) 1).
Proof.
  intro Linked.
  pose proof IpcApply.linked_apply_symbol as Symbol. rewrite Linked in Symbol. destruct Symbol as (fn & Position & Function).
  unfold at_mutex_body, after_fields, invoke_apply, IpcApply.at_ipc_apply, mutex_cont.
  next_control ltac:(apply ClightLocal.step_seq).
  match goal with |- Relation_Operators.clos_refl_trans_1n _ _ _ ?target =>
    eapply Relation_Operators.rt1n_trans with (y := target)
  end; [split; [intro m|split; intro; split; reflexivity] | apply Relation_Operators.rt1n_refl].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := apply_types) (tyres := tint) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_global; [unfold mutex_env; rewrite PTree.gso by (vm_compute; congruence); reflexivity | exact Position].
    + apply deref_loc_reference. reflexivity.
  - eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss | reflexivity |].
    eapply eval_Econs with (v1 := Vptr b Ptrofs.zero); [apply eval_Eaddrof, eval_Evar_local, PTree.gss | reflexivity |].
    eapply eval_Econs with (v1 := Vint Int.one); [constructor | reflexivity | constructor].
  - exact Function.
  - reflexivity.
Qed.

(* One proof of the shared lock/unlock wrapper serves both operations.
   The saved continuation owns exactly the private sembuf passed to apply. *)
Theorem linked_mutex_reaches_semop program k unlock sid jm view (F : mpred) :
  ProgramLink.linked = Some program -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists b final,
    Smallstep.star ordinary_view_step (globalenv program) (at_mutex k unlock sid (m_dry jm), Some view) E0
      (IpcApply.at_apply_semop (mutex_cont k unlock sid b)
        (IpcApply.apply_temps sid (Vptr b Ptrofs.zero) 1) sid (Vptr b Ptrofs.zero) 1 (m_dry final), Some view) /\
    b <> shared_block view /\ import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (batch_at Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero) * F)%logic (m_phi final).
Proof.
  intros Linked Live Current Frame.
  destruct (allocate_mutex_frame program unlock sid jm F Linked Frame)
    as (stack & b & Entry & Fresh & AllocGhost & Owned).
  assert (Private : b <> shared_block view) by congruence.
  assert (StackCurrent : import_shared (Some view) (m_dry stack) = Some (m_dry stack)).
  { inversion Entry; subst. eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
  destruct (field_update program k unlock sid b stack view Number (default_val t_sembuf)
    (Ssequence (write_change unlock Delta) (Ssequence (write_change unlock Flags) after_fields))
    F Linked Private StackCurrent Owned)
    as (num & Num & NumCurrent & NumGhost & NumOwned).
  destruct (field_update program k unlock sid b num view Delta _ (Ssequence (write_change unlock Flags) after_fields)
    F Linked Private NumCurrent NumOwned)
    as (delta & DeltaStep & DeltaCurrent & DeltaGhost & DeltaOwned).
  destruct (field_update program k unlock sid b delta view Flags _ after_fields F Linked Private DeltaCurrent DeltaOwned)
    as (final & FlagsStep & FinalCurrent & FinalGhost & Initialized).
  exists b, final. split.
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
      (s2 := (at_mutex_body k unlock sid b (fn_body (mutex_function unlock)) (m_dry stack), Some view));
      [| | reflexivity].
    + apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | |].
      * exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Entry).
      * exact (shared_snapshot_round_trip _ _ _ StackCurrent).
    + rewrite mutex_body_code.
      eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Num | | reflexivity].
      eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact DeltaStep | | reflexivity].
      eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact FlagsStep | | reflexivity].
      eapply Smallstep.star_trans with (t1 := E0) (t2 := E0).
      * apply ProcessLinuxFile.unchanged_c_steps_view; [apply control_path_at; now apply mutex_apply_path | exact FinalCurrent].
      * apply ProcessLinuxFile.unchanged_c_steps_view; [apply IpcApply.linked_apply_requests_semop; [exact Linked | exact I] | exact FinalCurrent].
      * reflexivity.
  - split; [exact Private |]. split; [exact FinalCurrent |]. split.
    + now rewrite FinalGhost, DeltaGhost, NumGhost, AllocGhost.
    + destruct unlock; exact Initialized.
Qed.
