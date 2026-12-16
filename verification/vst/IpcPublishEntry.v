From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_ops compcert_rmaps semax_call.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ClightControl Ipc IpcClight IpcMutexEntry ProcessCore ProcessSequential SysV.
From SemFlow Require ClightLocal ClightPrivateField IpcApply IpcCreateInit ProcessLinuxFile ProcessStackView
  ProgramLink Protocol WritevMemory.

Import JuicyMemOps.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition publish_func := ProgramLink.rename_func IpcCreateInit.ipc_global f_ipc_publish.
Local Definition publish_array := tarray t_sembuf 2.
Definition publish_env b := PTree.set _changes (b, publish_array) empty_env.
Definition publish_regs sid lane n := PTree.set _permits (Vint (Int.repr n))
  (PTree.set _type (Vint (Int.repr (lane_number lane)))
     (PTree.set _semid (Vint sid) (create_undef_temps (fn_temps publish_func)))).
Definition publish_cont k sid lane n b := Kcall (Some _t'1) publish_func (publish_env b)
  (publish_regs sid lane n) (Kseq IpcMutexEntry.mutex_return k).
Definition publish_begin k sid lane n m :=
  Callstate (Internal publish_func) [Vint sid; Vint (Int.repr (lane_number lane)); Vint (Int.repr n)] k m.
Local Definition publish_body k sid lane n b s m :=
  State publish_func s k (publish_env b) (publish_regs sid lane n) m.

Local Lemma linked_array_size :
  match ProgramLink.linked with Some program => @Ctypes.sizeof (globalenv program) publish_array = 12
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma allocate_publish_array program jm sid lane n F :
  ProgramLink.linked = Some program -> app_pred F (m_phi jm) ->
  exists stack b,
    function_entry2 (globalenv program) publish_func [Vint sid; Vint (Int.repr (lane_number lane)); Vint (Int.repr n)]
      (m_dry jm) (publish_env b) (publish_regs sid lane n) (m_dry stack) /\
    ~ Mem.valid_block (m_dry jm) b /\ ghost_of (m_phi stack) = ghost_of (m_phi jm) /\
    app_pred (data_at_ Tsh publish_array (Vptr b Ptrofs.zero) * F)%logic (m_phi stack) /\
    Mem.alloc (m_dry jm) 0 12 = (m_dry stack, b).
Proof.
  intros Linked Frame. pose proof linked_array_size as Layout. rewrite Linked in Layout.
  destruct (juicy_mem_alloc jm 0 12) as (stack & b) eqn:Alloc.
  assert (Juicy : alloc_juicy_variables (globalenv program) empty_env jm (fn_vars publish_func) = (publish_env b, stack)).
  { change (alloc_juicy_variables (globalenv program) empty_env jm [(_changes, publish_array)] = (publish_env b, stack)).
    cbn [alloc_juicy_variables]. now rewrite Layout, Alloc. }
  assert (Dry : Mem.alloc (m_dry jm) 0 12 = (m_dry stack, b)) by (symmetry; eapply juicy_mem_alloc_succeeds; exact Alloc).
  exists stack, b. split.
  - apply function_entry2_intro.
    + constructor; [simpl; tauto | constructor].
    + vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil.
    + unfold list_disjoint. vm_compute. intros x y X Y ->. intuition congruence.
    + exact (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)).
    + reflexivity.
  - split; [eapply Mem.fresh_block_alloc; exact Dry |]. split.
    + pose proof (alloc_juicy_variables_ghost (fn_vars publish_func) (globalenv program) empty_env jm) as Ghost.
      now rewrite Juicy in Ghost.
    + split; [|exact Dry].
      assert (Owned : app_pred (F * data_at_ Tsh publish_array (Vptr b Ptrofs.zero))%logic (m_phi stack)).
      { rewrite <- memory_block_data_at_.
        - eapply juicy_mem_alloc_block; [exact Alloc | exact Frame | vm_compute; split; congruence].
        - unfold field_compatible, size_compatible, align_compatible;
            repeat split; try reflexivity; try exact I;
            try (apply la_env_cs_sound; reflexivity); vm_compute; congruence. }
      eapply WritevMemory.use_derives; [|exact Owned]. cancel.
Qed.

Local Definition slot (second : bool) : Z := if second then 1 else 0.
Local Definition field_path second fld := [StructField (IpcMutexEntry.member fld); ArraySubsc (slot second)].
Local Definition lhs second fld := Efield
  (Ederef (Ebinop Oadd (Evar _changes publish_array) (Econst_int (Int.repr (slot second)) tint) (tptr t_sembuf)) t_sembuf)
  (IpcMutexEntry.member fld) (IpcMutexEntry.member_type fld).
Local Definition rhs (second : bool) fld := if second then match fld with
  | Number => Ebinop Oadd (Econst_int (Int.repr 4) tint) (Etempvar _type tint) tint
  | Delta => Ecast (Etempvar _permits tuint) tshort
  | Flags => Econst_int Int.zero tint
  end else IpcMutexEntry.member_rhs true fld.
Local Definition word (second : bool) lane n fld := if second then match fld with
  | Number => Int.repr (4 + lane_number lane)
  | Delta => Int.repr n
  | Flags => Int.zero
  end else IpcMutexEntry.member_word true fld.
Local Definition written second (lane : Protocol.Kind) (n : Z) fld : reptype (nested_field_type publish_array (field_path second fld)).
Proof.
  destruct fld.
  - exact (Vint (word second lane n Number)).
  - exact (Vint (word second lane n Delta)).
  - exact (Vint (word second lane n Flags)).
Defined.
Local Definition store_field second fld := Sassign (lhs second fld) (rhs second fld).
Local Definition byte_offset second fld := 6 * slot second + IpcMutexEntry.member_offset fld.

Local Lemma eval_publish_lhs program b te m second fld :
  ProgramLink.linked = Some program -> @Clight.eval_lvalue (globalenv program) (publish_env b) te m (lhs second fld)
    b (Ptrofs.repr (byte_offset second fld)) Full.
Proof.
  intro Linked.
  pose proof (IpcMutexEntry.linked_member_layout fld) as Layout. rewrite Linked in Layout.
  pose proof IpcMutexEntry.linked_mutex_stack_layout as Size. rewrite Linked in Size.
  unfold IpcMutexEntry.member_layout in Layout.
  destruct (PTree.get _sembuf (genv_cenv (globalenv program))) as [co |] eqn:Composite; [|contradiction].
  unfold lhs.
  replace (Ptrofs.repr (byte_offset second fld)) with
    (Ptrofs.add (Ptrofs.repr (6 * slot second)) (Ptrofs.repr (IpcMutexEntry.member_offset fld))) by
    (destruct second, fld; reflexivity).
  eapply eval_Efield_struct with (co := co) (id := _sembuf) (ofs := Ptrofs.repr (6 * slot second))
    (delta := IpcMutexEntry.member_offset fld); [|reflexivity | exact Composite | exact Layout].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr (6 * slot second)) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b Ptrofs.zero) (v2 := Vint (Int.repr (slot second))).
    + eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Evar_local, PTree.gss.
      * apply deref_loc_reference. reflexivity.
    + constructor.
    + change (Some (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof (globalenv program) t_sembuf))
         (Ptrofs.of_ints (Int.repr (slot second)))))) = Some (Vptr b (Ptrofs.repr (6 * slot second)))).
      unfold IpcMutexEntry.mutex_stack_layout in Size. rewrite Size. now destruct second.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Lemma eval_publish_rhs ge b sid lane n m second fld :
  1 <= n <= 8 ->
  @Clight.eval_expr ge (publish_env b) (publish_regs sid lane n) m (rhs second fld) (Vint (word second lane n fld)).
Proof.
  intro Count. destruct second, fld; cbn [rhs word].
  - eapply eval_Ebinop with (v1 := Vint (Int.repr 4)) (v2 := Vint (Int.repr (lane_number lane))).
    + constructor.
    + apply eval_Etempvar. unfold publish_regs. rewrite PTree.gso by discriminate. apply PTree.gss.
    + now destruct lane.
  - eapply eval_Ecast with (v1 := Vint (Int.repr n)).
    + apply eval_Etempvar, PTree.gss.
    + change (Some (Vint (Int.sign_ext 16 (Int.repr n))) = Some (Vint (Int.repr n))).
      now rewrite Ipc.publish_fits_short.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
Qed.

Local Definition advance_contents lane n contents '(second, fld) :=
  upd_reptype publish_array (field_path second fld) contents (written second lane n fld).

Lemma publish_field_store program k sid lane n b jm view second fld contents tail F :
  ProgramLink.linked = Some program -> 1 <= n <= 8 -> b <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh publish_array contents (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step (globalenv program)
      (publish_body (Kseq tail k) sid lane n b (store_field second fld) (m_dry jm), Some view) E0
      (publish_body (Kseq tail k) sid lane n b Sskip (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh publish_array (advance_contents lane n contents (second, fld)) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Linked Count Private Current Owned.
  pose proof (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Owned) as Valid.
  assert (Compatible : field_compatible publish_array (field_path second fld) (Vptr b Ptrofs.zero)).
  { unfold field_path. rewrite field_compatible_cons.
    change (in_members (IpcMutexEntry.member fld) (co_members (get_co _sembuf)) /\
      field_compatible publish_array [ArraySubsc (slot second)] (Vptr b Ptrofs.zero)).
    split.
    - apply compute_in_members_true_iff. now destruct fld.
    - apply field_compatible_cons. split; [destruct second; cbn [slot]; lia | exact Valid]. }
  assert (Address : field_address publish_array (field_path second fld) (Vptr b Ptrofs.zero) =
    Vptr b (Ptrofs.repr (byte_offset second fld))).
  { rewrite field_compatible_field_address by exact Compatible. now destruct second, fld. }
  assert (Cast : Cop.sem_cast (Vint (word second lane n fld)) (typeof (rhs second fld))
    (typeof (lhs second fld)) (m_dry jm) = Some (Vint (word second lane n fld))).
  { destruct second, fld; try (destruct lane; reflexivity).
    change (Some (Vint (Int.sign_ext 16 (Int.repr n))) = Some (Vint (Int.repr n))).
    now rewrite Ipc.publish_fits_short. }
  assert (Typed : tc_val (typeof (lhs second fld)) (Vint (word second lane n fld))).
  { destruct second, fld;
      [destruct lane; vm_compute; intuition discriminate | | vm_compute; intuition discriminate ..].
    change (-32768 <= Int.signed (Int.repr n) <= 32767).
    rewrite Int.signed_repr by rep_lia. rep_lia. }
  assert (RoundTrip : decode_val (IpcMutexEntry.member_chunk fld)
    (encode_val (IpcMutexEntry.member_chunk fld) (Vint (word second lane n fld))) = Vint (word second lane n fld)).
  { destruct second, fld; try (destruct lane; reflexivity).
    pose proof (decode_encode_val_general (Vint (Int.repr n)) Mint16signed Mint16signed) as Decoded.
    change (decode_val Mint16signed (encode_val Mint16signed (Vint (Int.repr n))) =
      Vint (Int.sign_ext 16 (Int.repr n))) in Decoded.
    now rewrite Ipc.publish_fits_short in Decoded. }
  destruct (ClightPrivateField.private_field_assignment (globalenv program) publish_func (Kseq tail k)
    (publish_env b) (publish_regs sid lane n) jm view b Ptrofs.zero (Ptrofs.repr (byte_offset second fld)) publish_array
    (field_path second fld) (IpcMutexEntry.member_chunk fld) contents (written second lane n fld)
    (lhs second fld) (rhs second fld) (Vint (word second lane n fld)) (Vint (word second lane n fld)) F
    Private Current Compatible Address ltac:(now destruct fld) ltac:(now destruct fld) ltac:(now destruct fld)
    (eval_publish_lhs program b _ _ second fld Linked) (eval_publish_rhs _ _ sid lane n _ second fld Count)
    Cast ltac:(destruct fld; exact (JMeq_refl _)) Typed RoundTrip Owned) as (after & Store & Sync & Ghost & Updated).
  exists after. exact (conj Store (conj Sync (conj Ghost Updated))).
Qed.

Local Lemma publish_field_update program k sid lane n b jm view second fld contents tail F :
  ProgramLink.linked = Some program -> 1 <= n <= 8 -> b <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh publish_array contents (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (publish_body k sid lane n b (Ssequence (store_field second fld) tail) (m_dry jm), Some view) E0
      (publish_body k sid lane n b tail (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh publish_array (advance_contents lane n contents (second, fld)) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Linked Count Private Current Owned.
  destruct (publish_field_store program k sid lane n b jm view second fld contents tail F Linked Count Private Current Owned)
    as (after & Store & Sync & Ghost & Updated).
  exists after. split; [|exact (conj Sync (conj Ghost Updated))].
  unfold publish_body, store_field.
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity].
  - apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | apply ClightLocal.step_seq |].
    exact (shared_snapshot_round_trip _ _ _ Current).
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [exact Store | | reflexivity].
    apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry after);
      [exact Sync | apply ClightLocal.step_skip_seq | exact (shared_snapshot_round_trip _ _ _ Sync)].
Qed.

Local Definition writes := [(false, Number); (false, Delta); (false, Flags);
  (true, Number); (true, Delta); (true, Flags)].
Local Definition write_script changes tail := fold_right (fun '(second, fld) stmt => Ssequence (store_field second fld) stmt) tail changes.
Local Lemma publish_write_script program k sid lane n b jm view fields contents tail F :
  ProgramLink.linked = Some program -> 1 <= n <= 8 -> b <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh publish_array contents (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (publish_body k sid lane n b (write_script fields tail) (m_dry jm), Some view) E0
      (publish_body k sid lane n b tail (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh publish_array (fold_left (advance_contents lane n) fields contents) (Vptr b Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  revert jm contents. induction fields as [|[second fld] fields IH]; intros jm contents Linked Count Private Current Owned.
  - exists jm. split; [apply Smallstep.star_refl | auto].
  - destruct (publish_field_update program k sid lane n b jm view second fld contents (write_script fields tail) F
      Linked Count Private Current Owned) as (mid & First & Sync & Ghost & Hw).
    destruct (IH mid _ Linked Count Private Sync Hw) as (after & Tail & Sync' & Ghost' & Own).
    exists after. split.
    + eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact First | exact Tail | reflexivity].
    + split; [exact Sync' |]. split; [congruence | exact Own].
Qed.

Local Definition count_expr := Ebinop Odiv (Esizeof publish_array tulong) (Esizeof t_sembuf tulong) tulong.
Local Definition invoke_apply := Scall (Some _t'1)
  (Evar (IpcCreateInit.ipc_global _apply) (Tfunction IpcApply.apply_types tint cc_default))
  [Etempvar _semid tint; Evar _changes publish_array; count_expr].
Local Definition after_fields := Ssequence invoke_apply IpcMutexEntry.mutex_return.
Local Lemma publish_body_code : fn_body publish_func = write_script writes after_fields.
Proof. reflexivity. Qed.

Lemma publish_apply_path program k sid lane n b :
  ProgramLink.linked = Some program ->
  control_path (globalenv program)
    (publish_body k sid lane n b after_fields)
    (IpcApply.at_ipc_apply (publish_cont k sid lane n b) sid (Vptr b Ptrofs.zero) 2).
Proof.
  intro Linked.
  pose proof IpcApply.linked_apply_symbol as Symbols. rewrite Linked in Symbols. destruct Symbols as (fn & Position & Function).
  pose proof linked_array_size as ArrSize. rewrite Linked in ArrSize.
  pose proof IpcMutexEntry.linked_mutex_stack_layout as EltSize. rewrite Linked in EltSize.
  unfold IpcMutexEntry.mutex_stack_layout in EltSize.
  unfold publish_body, after_fields, invoke_apply, publish_cont, IpcApply.at_ipc_apply.
  next_control ltac:(apply ClightLocal.step_seq).
  eapply Relation_Operators.rt1n_trans; [split |].
  - intro m. eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := IpcApply.apply_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Evar_global; [unfold publish_env; rewrite PTree.gso by (vm_compute; congruence); reflexivity | exact Position].
      * apply deref_loc_reference. reflexivity.
    + eapply eval_Econs with (v1 := Vint sid).
      { apply eval_Etempvar. unfold publish_regs. do 2 rewrite PTree.gso by discriminate. apply PTree.gss. }
      { reflexivity. }
      eapply eval_Econs with (v1 := Vptr b Ptrofs.zero).
      { eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
          [apply eval_Evar_local, PTree.gss | apply deref_loc_reference; reflexivity]. }
      { reflexivity. }
      eapply eval_Econs with (v1 := Vlong (Int64.repr 2)); [|reflexivity | constructor].
      unfold count_expr.
      eapply eval_Ebinop with (v1 := Vlong (Int64.repr 12)) (v2 := Vlong (Int64.repr 6)).
      * change (@Clight.eval_expr (globalenv program) (publish_env b) (publish_regs sid lane n) m
          (Esizeof publish_array tulong) (Vptrofs (Ptrofs.repr 12))).
        rewrite <- ArrSize. apply eval_Esizeof.
      * change (@Clight.eval_expr (globalenv program) (publish_env b) (publish_regs sid lane n) m
          (Esizeof t_sembuf tulong) (Vptrofs (Ptrofs.repr 6))).
        rewrite <- EltSize. apply eval_Esizeof.
      * reflexivity.
    + exact Function.
    + reflexivity.
  - split; intro; now split.
  - apply Relation_Operators.rt1n_refl.
Qed.

Definition publish_request k sid lane n b te m :=
  IpcApply.at_apply_semop (publish_cont k sid lane n b) te sid (Vptr b Ptrofs.zero) 2 m.

Theorem linked_ipc_publish_reaches_semop program k sid lane n jm view F :
  ProgramLink.linked = Some program -> 1 <= n <= 8 -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists stack ready,
    let te := IpcApply.apply_temps sid (Vptr stack Ptrofs.zero) 2 in
    Smallstep.star ordinary_view_step (globalenv program)
      (publish_begin k sid lane n (m_dry jm), Some view) E0
      (publish_request k sid lane n stack te (m_dry ready), Some view) /\
    stack <> shared_block view /\ import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    ghost_of (m_phi ready) = ghost_of (m_phi jm) /\
    app_pred (batch_at Tsh (publish_batch lane n) (Vptr stack Ptrofs.zero) * F)%logic (m_phi ready).
Proof.
  intros Linked Count Live Current Frame.
  destruct (allocate_publish_array program jm sid lane n F Linked Frame)
    as (alloc & stack & Entry & Fresh & AllocGhost & Owned & _).
  assert (Private : stack <> shared_block view) by congruence.
  assert (StackCurrent : import_shared (Some view) (m_dry alloc) = Some (m_dry alloc)).
  { inversion Entry; subst. eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
  destruct (publish_write_script program k sid lane n stack alloc view writes (default_val publish_array) after_fields F
    Linked Count Private StackCurrent Owned) as (ready & Initialize & Synced & InitGhost & Initialized).
  exists stack, ready. cbn zeta. split.
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
      (s2 := (publish_body k sid lane n stack (fn_body publish_func) (m_dry alloc), Some view)); [| | reflexivity].
    + apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | |].
      * exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Entry).
      * exact (shared_snapshot_round_trip _ _ _ StackCurrent).
    + rewrite publish_body_code.
      eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Initialize | | reflexivity].
      eapply Smallstep.star_trans with (t1 := E0) (t2 := E0).
      * apply ProcessLinuxFile.unchanged_c_steps_view; [apply control_path_at, publish_apply_path; exact Linked | exact Synced].
      * apply ProcessLinuxFile.unchanged_c_steps_view; [apply IpcApply.linked_apply_requests_semop; [exact Linked | exact I] | exact Synced].
      * reflexivity.
  - split; [exact Private |]. split; [exact Synced |]. split; [congruence |].
    destruct lane; exact Initialized.
Qed.
