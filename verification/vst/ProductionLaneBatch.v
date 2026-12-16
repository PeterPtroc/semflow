From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops compcert_rmaps semax_call.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import ClightControl Ipc IpcClight IpcMutexEntry ProcessCore ProcessSequential
  ProductionApply ProductionPrivateProgress ProductionBatch ProductionControl ProductionExecution ProductionMutexEntry ProductionParent ProductionPrivateSteps ProductionSemop
  ProductionStartupFrame ProductionWorkerBound SysV.
From SemFlow Require ClightLocal ClightPrivateField ConfigOwned ConfigReadStack IpcApply IpcCreateInit
  ProductionComposition ProductionDiagnostics ProgramLink Protocol SemopMemory WorkerSpawnResources WritevMemory.

Import JuicyMemOps.
#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero) (only parsing).

Inductive wrapper := BeginPut | BeginGet | FinishGet.
Definition lane_func op := ProgramLink.rename_func IpcCreateInit.ipc_global
  (match op with BeginPut => f_ipc_begin_put | BeginGet => f_ipc_begin_get | FinishGet => f_ipc_finish_get end).
Definition lane_batch op := match op with
  | BeginPut => begin_put_batch | BeginGet => begin_get_batch | FinishGet => finish_get_batch end.
Definition lane_call op k sid lane := Callstate (Ctypes.Internal (lane_func op)) [Vint sid; Vint (Int.repr (lane_number lane))] k.
Local Definition count op : Z := match op with BeginGet => 2 | _ => 3 end.
Local Definition bytes op := 6 * count op.
Local Definition array op := tarray t_sembuf (count op).
Local Definition env op slot := PTree.set _changes (slot, array op) empty_env.
Local Definition regs op sid lane := PTree.set _type (Vint (Int.repr (lane_number lane)))
  (PTree.set _semid (Vint sid) (create_undef_temps (fn_temps (lane_func op)))).

Local Lemma linked_layout : match ProgramLink.linked with Some program => forall op,
    @Ctypes.sizeof (globalenv program) (array op) = bytes op /\
    forall slot, blocks_of_env (globalenv program) (env op slot) = map ConfigReadStack.stack_range (slots slot (bytes op))
  | None => False end.
Proof. vm_compute. intros []; split; reflexivity. Qed.

Local Lemma allocate_array program op jm sid lane F :
  ProgramLink.linked = Some program -> app_pred F (m_phi jm) ->
  exists stack slot, function_entry2 (globalenv program) (lane_func op) [Vint sid; Vint (Int.repr (lane_number lane))]
      (m_dry jm) (env op slot) (regs op sid lane) (m_dry stack) /\
    ~ Mem.valid_block (m_dry jm) slot /\ app_pred (data_at_ Tsh (array op) (ptr slot) * F)%logic (m_phi stack).
Proof.
  intros Linked Frame. pose proof linked_layout as Layout. rewrite Linked in Layout.
  destruct (juicy_mem_alloc jm 0 (bytes op)) as (stack & slot) eqn:Alloc.
  assert (Juicy : alloc_juicy_variables (globalenv program) empty_env jm (fn_vars (lane_func op)) = (env op slot, stack)).
  { assert (Vars : fn_vars (lane_func op) = [(_changes, array op)]) by now destruct op.
    rewrite Vars. cbn [alloc_juicy_variables]. now rewrite (proj1 (Layout op)), Alloc. }
  exists stack, slot. split.
  - apply function_entry2_intro.
    + destruct op; (constructor; [simpl; tauto | constructor]).
    + destruct op; vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate |]); apply list_norepet_nil.
    + destruct op; unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence.
    + exact (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)).
    + now destruct op.
  - split; [eapply Mem.fresh_block_alloc; symmetry; eapply juicy_mem_alloc_succeeds; exact Alloc|].
    assert (Owned : app_pred (F * data_at_ Tsh (array op) (ptr slot))%logic (m_phi stack)).
    { rewrite <- memory_block_data_at_.
      - replace (sizeof (array op)) with (bytes op) by now destruct op.
        eapply juicy_mem_alloc_block; [exact Alloc | exact Frame | destruct op; vm_compute; split; congruence].
      - destruct op; unfold field_compatible, size_compatible, align_compatible;
          repeat split; try reflexivity; try exact I;
          try (apply la_env_cs_sound; reflexivity); vm_compute; congruence. }
    eapply WritevMemory.use_derives; [|exact Owned]. cancel.
Qed.

(* The third position only occurs in the two three-element initializers. *)
Local Inductive position := First | Second | Last.
Local Definition offset op pos : Z := match pos with First => 0 | Second => 1 | Last => count op - 1 end.
Local Inductive operand := Literal (n : Z) | Decrement | ByType (base : Z).
Local Definition argument op pos fld := match fld with
  | Number => match op, pos with
    | BeginPut, First | FinishGet, Last => ByType 2
    | BeginGet, First => ByType 4
    | BeginPut, Second | FinishGet, Second => Literal 1
    | _, _ => Literal 0 end
  | Delta => match op with FinishGet => Literal 1 | _ => Decrement end
  | Flags => match op, pos with
    | BeginPut, Last | BeginGet, Second | FinishGet, First => Literal 4096
    | _, _ => Literal 0 end end.
Local Definition expression a := match a with
  | Literal n => Econst_int (Int.repr n) tint
  | Decrement => Eunop Oneg (Econst_int Int.one tint) tint
  | ByType base => Ebinop Oadd (Econst_int (Int.repr base) tint) (Etempvar _type tint) tint end.
Local Definition value lane a := match a with
  | Literal n => Int.repr n | Decrement => Int.mone
  | ByType base => Int.add (Int.repr base) (Int.repr (lane_number lane)) end.
Local Definition path op pos fld := [StructField (IpcMutexEntry.member fld); ArraySubsc (offset op pos)].
Local Definition lhs op pos fld := Efield
  (Ederef (Ebinop Oadd (Evar _changes (array op)) (Econst_int (Int.repr (offset op pos)) tint) (tptr t_sembuf)) t_sembuf)
  (IpcMutexEntry.member fld) (IpcMutexEntry.member_type fld).
Local Definition write op '(pos, fld) := Sassign (lhs op pos fld) (expression (argument op pos fld)).
Local Definition row (pos : position) := [(pos, Number); (pos, Delta); (pos, Flags)].
Local Definition script op := row First ++ row Second ++ match op with BeginGet => [] | _ => row Last end.
Local Definition tail op := Ssequence (Scall (Some _t'1)
  (Evar (IpcCreateInit.ipc_global _apply) (Tfunction IpcApply.apply_types tint cc_default))
  [Etempvar _semid tint; Evar _changes (array op); Ebinop Odiv (Esizeof (array op) tulong) (Esizeof t_sembuf tulong) tulong])
  IpcMutexEntry.mutex_return.
Local Lemma body_code op : fn_body (lane_func op) = write_list (write op) (script op) (tail op).
Proof. now destruct op. Qed.

Local Definition word op lane pos fld := value lane (argument op pos fld).
Local Definition written op (lane : Protocol.Kind) pos fld : reptype (nested_field_type (array op) (path op pos fld)).
Proof.
  destruct fld.
  - exact (Vint (word op lane pos Number)).
  - exact (Vint (word op lane pos Delta)).
  - exact (Vint (word op lane pos Flags)).
Defined.
Local Definition advance op lane c '(pos, fld) :=
  upd_reptype (array op) (path op pos fld) c (written op lane pos fld).
Local Definition addr op pos fld := Ptrofs.repr (6 * offset op pos + IpcMutexEntry.member_offset fld).

Local Lemma eval_lhs program op b te m pos fld :
  ProgramLink.linked = Some program -> @Clight.eval_lvalue (globalenv program) (env op b) te m (lhs op pos fld)
    b (addr op pos fld) Full.
Proof.
  intro Linked.
  pose proof (IpcMutexEntry.linked_member_layout fld) as Layout. rewrite Linked in Layout.
  pose proof IpcMutexEntry.linked_mutex_stack_layout as Size. rewrite Linked in Size.
  unfold IpcMutexEntry.member_layout in Layout.
  destruct (PTree.get _sembuf (genv_cenv (globalenv program))) as [co |] eqn:Composite; [|contradiction].
  unfold lhs.
  replace (addr op pos fld) with
    (Ptrofs.add (Ptrofs.repr (6 * offset op pos)) (Ptrofs.repr (IpcMutexEntry.member_offset fld))) by
    (destruct op, pos, fld; reflexivity).
  eapply eval_Efield_struct with (co := co) (id := _sembuf) (ofs := Ptrofs.repr (6 * offset op pos))
    (delta := IpcMutexEntry.member_offset fld); [|reflexivity | exact Composite | exact Layout].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr (6 * offset op pos)) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := ptr b) (v2 := Vint (Int.repr (offset op pos))).
    + eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Evar_local, PTree.gss.
      * apply deref_loc_reference. reflexivity.
    + constructor.
    + change (Some (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr (@Ctypes.sizeof (globalenv program) t_sembuf))
         (Ptrofs.of_ints (Int.repr (offset op pos)))))) = Some (Vptr b (Ptrofs.repr (6 * offset op pos)))).
      unfold IpcMutexEntry.mutex_stack_layout in Size. rewrite Size. now destruct op, pos.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Lemma eval_rhs ge op b sid lane m a :
  @Clight.eval_expr ge (env op b) (regs op sid lane) m (expression a) (Vint (value lane a)).
Proof.
  destruct a as [n| |base]; cbn [expression value].
  - constructor.
  - eapply eval_Eunop; [constructor|reflexivity].
  - eapply eval_Ebinop with (v1 := Vint (Int.repr base)) (v2 := Vint (Int.repr (lane_number lane)));
      [constructor|apply eval_Etempvar, PTree.gss|reflexivity].
Qed.

Local Lemma field_store program op k sid lane b jm view pos fld contents rest F :
  ProgramLink.linked = Some program -> b <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh (array op) contents (ptr b) * F)%logic (m_phi jm) ->
  exists after,
    ordinary_view_step (globalenv program)
      (State (lane_func op) (write op (pos,fld)) (Kseq rest k) (env op b) (regs op sid lane) (m_dry jm), Some view) E0
      (State (lane_func op) Sskip (Kseq rest k) (env op b) (regs op sid lane) (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    app_pred (data_at Tsh (array op) (advance op lane contents (pos, fld)) (ptr b) * F)%logic (m_phi after).
Proof.
  intros Linked Private Current Owned.
  pose proof (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Owned) as Valid.
  assert (Compatible : field_compatible (array op) (path op pos fld) (ptr b)).
  { unfold path. rewrite field_compatible_cons.
    change (in_members (IpcMutexEntry.member fld) (co_members (get_co _sembuf)) /\
      field_compatible (array op) [ArraySubsc (offset op pos)] (ptr b)).
    split.
    - apply compute_in_members_true_iff. now destruct fld.
    - apply field_compatible_cons. split; [destruct op, pos; cbn [offset count]; lia | exact Valid]. }
  assert (Address : field_address (array op) (path op pos fld) (ptr b) = Vptr b (addr op pos fld)).
  { rewrite field_compatible_field_address by exact Compatible. now destruct op, pos, fld. }
  set (v := Vint (word op lane pos fld)).
  assert (Cast : Cop.sem_cast v (typeof (expression (argument op pos fld))) (typeof (lhs op pos fld)) (m_dry jm) = Some v)
    by now destruct op, pos, fld, lane.
  assert (Typed : tc_val (typeof (lhs op pos fld)) v) by (destruct op, pos, fld, lane; vm_compute; intuition discriminate).
  assert (RoundTrip : decode_val (IpcMutexEntry.member_chunk fld) (encode_val (IpcMutexEntry.member_chunk fld) v) = v)
    by now destruct op, pos, fld, lane.
  destruct (ClightPrivateField.private_field_assignment (globalenv program) (lane_func op) (Kseq rest k)
    (env op b) (regs op sid lane) jm view b Ptrofs.zero (addr op pos fld) (array op)
    (path op pos fld) (IpcMutexEntry.member_chunk fld) contents (written op lane pos fld)
    (lhs op pos fld) (expression (argument op pos fld)) v v F Private Current Compatible Address
    ltac:(now destruct fld) ltac:(now destruct fld) ltac:(now destruct fld)
    (eval_lhs program op b _ _ pos fld Linked) (eval_rhs _ op _ sid lane _ (argument op pos fld))
    Cast ltac:(destruct fld; exact (JMeq_refl _)) Typed RoundTrip Owned) as (after & Store & Sync & _ & Updated).
  exists after. exact (conj Store (conj Sync Updated)).
Qed.

Local Lemma apply_path program op k sid lane slot :
  ProgramLink.linked = Some program ->
  control_path (globalenv program)
    (State (lane_func op) (tail op) k (env op slot) (regs op sid lane))
    (IpcApply.at_ipc_apply (batch_caller (lane_func op) (env op slot) (regs op sid lane) k) sid (ptr slot) (count op)).
Proof.
  intro Linked.
  pose proof IpcApply.linked_apply_symbol as Symbols. rewrite Linked in Symbols. destruct Symbols as (fn & Position & Function).
  pose proof linked_layout as Layout. rewrite Linked in Layout.
  pose proof IpcMutexEntry.linked_mutex_stack_layout as EltSize. rewrite Linked in EltSize.
  unfold IpcMutexEntry.mutex_stack_layout in EltSize.
  unfold tail, batch_caller, IpcApply.at_ipc_apply.
  next_control ltac:(apply ClightLocal.step_seq).
  eapply Relation_Operators.rt1n_trans; [split |].
  - intro m. eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := IpcApply.apply_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
      * apply eval_Evar_global; [unfold env; rewrite PTree.gso by (vm_compute; congruence); reflexivity | exact Position].
      * apply deref_loc_reference. reflexivity.
    + eapply eval_Econs with (v1 := Vint sid).
      { apply eval_Etempvar. unfold regs. rewrite PTree.gso by discriminate. apply PTree.gss. }
      { reflexivity. }
      eapply eval_Econs with (v1 := ptr slot).
      { eapply eval_Elvalue with (loc := slot) (ofs := Ptrofs.zero) (bf := Full);
          [apply eval_Evar_local, PTree.gss | apply deref_loc_reference; reflexivity]. }
      { now destruct op. }
      eapply eval_Econs with (v1 := Vlong (Int64.repr (count op))); [|reflexivity | constructor].
      eapply eval_Ebinop with (v1 := Vptrofs (Ptrofs.repr (bytes op))) (v2 := Vlong (Int64.repr 6)).
      * rewrite <- (proj1 (Layout op)). apply eval_Esizeof.
      * change (@Clight.eval_expr (globalenv program) (env op slot) (regs op sid lane) m
          (Esizeof t_sembuf tulong) (Vptrofs (Ptrofs.repr 6))).
        rewrite <- EltSize. apply eval_Esizeof.
      * now destruct op.
    + exact Function.
    + reflexivity.
  - split; intro; now split.
  - apply Relation_Operators.rt1n_refl.
Qed.

Local Lemma owns_array op lane slot :
  VST.msl.seplog.derives (batch_at Tsh (lane_batch op lane) (ptr slot)) (ConfigOwned.owned (slots slot (bytes op))).
Proof.
  set (cell := memory_block Tsh (bytes op) (ptr slot)).
  change (VST.msl.seplog.derives (batch_at Tsh (lane_batch op lane) (ptr slot)) (VST.msl.seplog.sepcon cell VST.msl.seplog.emp)).
  rewrite VST.msl.seplog.sepcon_emp. unfold cell.
  pose proof (data_at_memory_block Tsh (array op) (map repr_change (lane_batch op lane)) (ptr slot)) as Stack.
  destruct op; exact Stack.
Qed.

Theorem deadline_lane_batch points program call run n stop pid parent eb eo b base op k sid lane P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (lane_call op k sid lane) (at_state run n) ->
  exists j, (n < j <= stop)%nat /\ batch_event run j pid sid (lane_batch op lane) Committed /\ private_span run pid n j /\
    after_commit run pid j (fun t => exists after, Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err Private Owned Start.
  pose proof (deadline_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  destruct (progress_array_entry _ _ _ n (fun t => (t <= stop)%nat) _ _ _ _ _ k (lane_func op) _ (env op) (regs op sid lane) (array op) R
    Linked Time Progress Live Private Owned
    ltac:(intros jm Frame; exact (allocate_array program op jm sid lane (R * TT)%logic Linked Frame)) Start)
    as (u & slot & stack & U & C1 & L1 & Fresh & Valid & Init & Enter).
  set (cell := fun contents => data_at Tsh (array op) contents (ptr slot)).
  assert (Outside : forall contents, private_to b (cell contents)).
  { intros c bs. apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Fresh. }
  rewrite body_code in Enter.
  destruct (progress_private_writes _ _ _ (fun t => (t <= stop)%nat) pid parent ep b (lane_func op) k (env op slot) (regs op sid lane)
    (write op) (advance op lane) cell R Linked Progress Private Outside
    ltac:(intros [pos fld] rest m; eapply stack_store with (slot:=slot) (id:=_changes);
      [destruct op; intro Eq; discriminate Eq|apply PTree.gss|
       exact (fun fresh => eval_lhs program op slot (regs op sid lane) fresh pos fld Linked)])
    ltac:(intros bs jm [pos fld] c rest view Sync Own;
      exact (field_store program op k sid lane slot jm (shared_view b bs) pos fld c rest (R * TT)%logic Linked Fresh Sync Own))
    (script op) (tail op) u stack (default_val (array op)) C1 Valid Init Enter)
    as (v & ready & V & C2 & L2 & Now & Initialized & Done).
  destruct (progress_path _ _ _ _ _ _ v _ _ _ _ _ Progress C2
    (apply_path program op k sid lane slot Linked) Done) as (w & W & C3 & L3 & Apply).
  pose proof linked_layout as Layout. rewrite Linked in Layout.
  pose proof (SemopMemory.production_semop_batches_fit lane 1 ltac:(lia)) as Bounds. rewrite Forall_forall in Bounds.
  destruct (Bounds (lane_batch op lane) ltac:(destruct op; cbn; auto 7)) as (Good & Deltas).
  assert (Batch : (batch_at Tsh (lane_batch op lane) (ptr slot) * (R * TT))%logic (m_phi ready))
    by (destruct op, lane; exact Initialized).
  replace (count op) with (Zlength (lane_batch op lane)) in Apply by now destruct op.
  destruct (deadline_batch_apply _ _ _ _ w stop pid parent eb eo b ready k (lane_func op) (env op slot)
    (regs op sid lane) slot (bytes op) (lane_batch op lane) sid P Linked Exec Healthy C3 End Now
    Caller Fresh Err Private ltac:(destruct op; cbv [bytes count]; lia) ltac:(destruct op; intro Eq; discriminate Eq) ltac:(now destruct op)
    (proj2 (Layout op) slot) (owns_array op lane slot) Good Deltas Batch Apply) as (j & J & Event & L4 & Post).
  exists j. split; [lia|]. exact (conj Event
    (conj (span_join _ _ _ _ _ L1 (span_join _ _ _ _ _ L2 (span_join _ _ _ _ _ L3 L4))) Post)).
Qed.

Theorem bounded_lane_batch points program call run n stop pid parent eb eo b base op k sid lane P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (lane_call op k sid lane) (at_state run n) ->
  exists j t after, (n < j < t)%nat /\ (t < stop)%nat /\ batch_event run j pid sid (lane_batch op lane) Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err Private Owned Start.
  destruct (deadline_lane_batch _ _ _ _ n stop pid parent eb eo b base op k sid lane P Linked Exec Healthy
    Time (or_introl End) Live Caller Err Private Owned Start)
    as (j & J & Event & Left & Resume).
  assert (j <> stop) by (intro Eq; subst j; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (t & T & Right & after & V & Own & Next).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact Next).
  exists j,t,after. split; [lia|]. split; [lia|exact (conj Event (conj Left (conj Right (conj V (conj Own Next)))))].
Qed.
