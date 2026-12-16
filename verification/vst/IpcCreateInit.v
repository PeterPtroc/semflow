From Coq Require Import Lia Strings.String Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From VST.veric Require juicy_base.
From compcert Require Import Maps Memdata Events Globalenvs.
From SemFlow Require Import IpcClight Ipc Protocol SysV ProgramLink.
From SemFlow Require ClightLocal ProcessCore ProcessReadOnly ProcessSleep ScalarArray WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Import juicy_base.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Close Scope string_scope.

Fixpoint split_sequence n s :=
  match n, s with
  | S remaining, Ssequence head tail =>
      let '(prefix, suffix) := split_sequence remaining tail in (Ssequence head prefix, suffix)
  | _, _ => (Sskip, s)
  end.

Definition setall_parts code :=
  match fn_body code with
  | Ssequence _ (Ssequence _ setup) => split_sequence 7 setup
  | s => (Sskip, s)
  end.

Definition setall_vector k := map ProcessCore.int_arg [1; k; k - 1; k - 1; 0; 0].
Definition setall_values_type := tarray tushort 6.
Definition setall_arg_type := Tunion _semun noattr.
(* Fields of glibc's complete variadic union, in declaration order. *)
Definition setall_arg_repr (values : val) : reptype setall_arg_type := inr (inr (inl values)).
Definition setall_memory k values arg :=
  (data_at Tsh setall_values_type (setall_vector k) values *
   data_at Tsh setall_arg_type (setall_arg_repr values) arg)%logic.

Definition create_context := func_tycontext f_ipc_create Vprog [] [].

(* Reuse Floyd's array and union field rules for the assignments between
   the successful semget guard and the variadic semctl call. *)
Theorem ipc_create_prepares_setall {Espec : OracleKind} k values arg :
  semax create_context
    (PROP (2 <= k <= 32)
     LOCAL (lvar _values setall_values_type values; lvar _arg setall_arg_type arg; temp _capacity (ProcessCore.int_arg k))
     SEP (data_at_ Tsh setall_values_type values; data_at_ Tsh setall_arg_type arg))
    (fst (setall_parts f_ipc_create))
    (normal_ret_assert (PROP () LOCAL () SEP (setall_memory k values arg))).
Proof.
  unfold create_context, setall_parts, setall_values_type, setall_arg_type.
  cbn [fn_body f_ipc_create split_sequence fst].
  simplify_func_tycontext. abbreviate_semax. Intros.
  unfold ProcessCore.int_arg. do 7 forward.
  unfold setall_memory, setall_vector, setall_arg_repr, setall_values_type, setall_arg_type.
  cbn [map]. unfold ProcessCore.int_arg. repeat rewrite Int.zero_ext_idem by lia.
  rewrite sub_repr. repeat rewrite zero_ext_inrange by
    (rewrite Int.unsigned_repr by rep_lia; change (two_p 16 - 1) with 65535; lia).
  entailer!.
Qed.

Local Lemma initialization_values_in_range {Job : Type} k (pa pb : list (list Job)) ca cb :
  2 <= k <= 32 -> set_in_range (permits (initial k pa pb ca cb)).
Proof. intros Bounds key. destruct key; cbn [initial permits sem_get mutex Protocol.empty quota_a quota_b ready_a ready_b];
  unfold in_sem_range, semvmx; lia. Qed.

Local Lemma setall_entry_in_memory jm k b ofs R i z :
  0 <= i < 6 -> Znth i (setall_vector k) = ProcessCore.int_arg z ->
  0 <= z <= 65535 ->
  (data_at Tsh setall_values_type (setall_vector k) (Vptr b ofs) * R)%logic (m_phi jm) ->
  ProcessCore.read_u16 (m_dry jm) b (Ptrofs.unsigned ofs + 2 * i) = Some z.
Proof.
  intros Index Entry Range Own.
  assert (Len : Zlength (setall_vector k) = 6) by (unfold setall_vector; rewrite Zlength_map; reflexivity).
  assert (Load : Mem.load Mint16unsigned (m_dry jm) b (Ptrofs.unsigned ofs + 2 * i) =
    Some (ProcessCore.int_arg z)).
  { apply (ScalarArray.load_owned_array_cell jm tushort Mint16unsigned 6 (setall_vector k) b ofs i
      (ProcessCore.int_arg z) R); try reflexivity; try assumption; try discriminate.
    - split; [reflexivity | exact I].
    - change (JMeq (ProcessCore.int_arg z) (Znth i (setall_vector k))). rewrite Entry. apply JMeq_refl. }
  unfold ProcessCore.read_u16. rewrite Load. change (Some (Int.unsigned (Int.repr z)) = Some z).
  now rewrite Int.unsigned_repr by rep_lia.
Qed.

Local Lemma setall_array_in_memory {Job : Type} jm k b ofs R (pa pb : list (list Job)) ca cb :
  2 <= k <= 32 ->
  (data_at Tsh setall_values_type (setall_vector k) (Vptr b ofs) * R)%logic (m_phi jm) ->
  ProcessCore.read_initial_values (m_dry jm) b (Ptrofs.unsigned ofs) = Some (permits (initial k pa pb ca cb)).
Proof.
  intros Bounds Own. unfold ProcessCore.read_initial_values.
  replace (Ptrofs.unsigned ofs) with (Ptrofs.unsigned ofs + 2 * 0) at 1 by lia.
  replace (Ptrofs.unsigned ofs + 2) with (Ptrofs.unsigned ofs + 2 * 1) by reflexivity.
  replace (Ptrofs.unsigned ofs + 4) with (Ptrofs.unsigned ofs + 2 * 2) by reflexivity.
  replace (Ptrofs.unsigned ofs + 6) with (Ptrofs.unsigned ofs + 2 * 3) by reflexivity.
  replace (Ptrofs.unsigned ofs + 8) with (Ptrofs.unsigned ofs + 2 * 4) by reflexivity.
  replace (Ptrofs.unsigned ofs + 10) with (Ptrofs.unsigned ofs + 2 * 5) by reflexivity.
  assert (At : forall i z, 0 <= i < 6 -> Znth i (setall_vector k) = ProcessCore.int_arg z ->
    0 <= z <= 65535 -> ProcessCore.read_u16 (m_dry jm) b (Ptrofs.unsigned ofs + 2 * i) = Some z)
    by (intros; eapply setall_entry_in_memory; eauto).
  rewrite (At 0 1), (At 1 k), (At 2 (k - 1)), (At 3 (k - 1)), (At 4 0), (At 5 0);
    try reflexivity; lia.
Qed.

Local Lemma setall_union_field values p :
  data_at Tsh setall_arg_type (setall_arg_repr values) p =
  field_at Tsh setall_arg_type [UnionField _array] values p.
Proof.
  unfold_data_at (@data_at Ipc.CompSpecs Tsh setall_arg_type (setall_arg_repr values) p).
  reflexivity.
Qed.

Local Lemma setall_union_in_memory jm values arg R :
  isptr values ->
  (data_at Tsh setall_arg_type (setall_arg_repr values) arg * R)%logic (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) arg = Some values.
Proof.
  intros Ptr Own.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  pose proof (proj1 Fit) as ArgPtr.
  destruct arg as [| | | | |b ofs]; try contradiction.
  assert (Field : field_compatible setall_arg_type [UnionField _array] (Vptr b ofs)).
  { rewrite field_compatible_cons.
    change (in_members _array (co_members (get_co _semun)) /\
            field_compatible setall_arg_type [] (Vptr b ofs)).
    split; [vm_compute; auto | exact Fit]. }
  rewrite setall_union_field in Own.
  rewrite <- (@mapsto_field_at Ipc.CompSpecs Tsh setall_arg_type [UnionField _array]
    values values (Vptr b ofs) eq_refl eq_refl Field (JMeq_refl _)) in Own.
  rewrite field_compatible_field_address in Own by exact Field.
  change (nested_field_offset setall_arg_type [UnionField _array]) with 0 in Own.
  rewrite isptr_offset_val_zero in Own by exact I.
  cbn [Mem.loadv]. apply (WritevMemory.readable_mapsto_load jm Tsh (tptr tushort));
    try reflexivity; try apply readable_share_top.
  - intros ->. contradiction.
  - eapply WritevMemory.from_frame; [apply VST.msl.seplog.derives_refl | exact Own].
Qed.

Theorem ipc_create_setall_operands {Job : Type} jm k b ofs arg R (pa pb : list (list Job)) ca cb :
  2 <= k <= 32 -> (setall_memory k (Vptr b ofs) arg * R)%logic (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) arg = Some (Vptr b ofs) /\
  ProcessCore.read_initial_values (m_dry jm) b (Ptrofs.unsigned ofs) = Some (permits (initial k pa pb ca cb)).
Proof.
  intros Bounds Own. unfold setall_memory in Own. split.
  - eapply setall_union_in_memory with (R := VST.msl.seplog.TT); [exact I |].
    eapply WritevMemory.use_derives; [|exact Own]. cancel.
  - eapply setall_array_in_memory with (R := VST.msl.seplog.TT); [exact Bounds |].
    eapply WritevMemory.use_derives; [|exact Own]. cancel.
Qed.


Definition setall_cc := {| cc_vararg := Some 3; cc_unproto := false; cc_structret := false |}.
Definition setall_fixed := [tint; tint; tint].
Definition semctl_signature := mksignature [AST.Xint; AST.Xint; AST.Xint] AST.Xint setall_cc.
Definition semctl_external : Clight.fundef :=
  Ctypes.External (EF_external "semctl"%string semctl_signature) setall_fixed tint setall_cc.
Definition setall_call := Scall (Some _t'5) (Evar _semctl (Tfunction setall_fixed tint setall_cc))
  [Etempvar _semid tint; Econst_int Int.zero tint; Econst_int (Int.repr 17) tint; Evar _arg setall_arg_type].
Definition setall_request sid arg k m :=
  Clight.Callstate semctl_external [Vint sid; ProcessCore.int_arg 0; ProcessCore.int_arg 17; arg] k m.

Definition ipc_global := renamed_global IpcClight.prog (ceiling units) 3%positive.
Definition linked_create := rename_func ipc_global f_ipc_create.

Theorem linked_ipc_create_setall :
  match linked with
  | Some program =>
      PTree.get _ipc_create (prog_defmap program) = Some (Gfun (Ctypes.Internal linked_create)) /\
      PTree.get _semctl (prog_defmap program) = Some (Gfun semctl_external) /\
      exists on_reply finish,
        snd (setall_parts linked_create) = Ssequence (Ssequence setall_call on_reply) finish
  | None => False
  end.
Proof. vm_compute. repeat split. do 2 eexists. reflexivity. Qed.

Local Lemma ordinary_ipc_step ge pid p w s t : ClightLocal.ordinary_step ge s t ->
  ProcessCore.reduce ProcessCore.clight_internal_step ge pid p w s ProcessCore.CStep (ProcessCore.Running t) w.
Proof. intro Step. apply ProcessCore.ReduceC; [eapply ClightLocal.ordinary_step_has_local_source |]; exact Step. Qed.

Definition setall_cont code ve te on_reply finish k :=
  Clight.Kcall (Some _t'5) code ve te (Clight.Kseq on_reply (Clight.Kseq finish k)).

(* Clight evaluates the union operand using By_copy. The argument
   conversion uses the union type, not a coerced pointer-typed C operand. *)
Theorem ipc_create_enters_setall (ge : Clight.genv) pid p w ve te k m sid arg fn on_reply finish :
  snd (setall_parts linked_create) = Ssequence (Ssequence setall_call on_reply) finish ->
  PTree.get _semid te = Some (Vint sid) -> PTree.get _arg ve = Some (arg, setall_arg_type) ->
  PTree.get _semctl ve = None -> Genv.find_symbol ge _semctl = Some fn ->
  Genv.find_funct_ptr ge fn = Some semctl_external ->
  ProcessReadOnly.readonly_c_steps ge pid p w
    (Clight.State linked_create (snd (setall_parts linked_create)) k ve te m)
    (setall_request sid (Vptr arg Ptrofs.zero) (setall_cont linked_create ve te on_reply finish k) m).
Proof.
  intros Tail Id Arg Shadow Symbol Fun. rewrite Tail. unfold ProcessReadOnly.readonly_c_steps.
  do 2 (eapply Relation_Operators.rt1n_trans;
    [split; [|apply ordinary_ipc_step, ClightLocal.step_seq]; reflexivity |]).
  eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
  split; [reflexivity |].
  unfold setall_call, setall_request, setall_cont, semctl_external.
  eapply ProcessCore.ReduceVararg with (ptr := Vptr fn Ptrofs.zero);
    try reflexivity.
  - cbn [setall_fixed List.length]. lia.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - exact Fun.
  - cbn [setall_fixed List.length List.skipn List.map Ctypes.default_argument_conversion Clight.typeof List.app].
    eapply eval_Econs with (v1 := Vint sid); [now apply eval_Etempvar | reflexivity |].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor | reflexivity |].
    eapply eval_Econs with (v1 := Vint (Int.repr 17)); [constructor | reflexivity |].
    eapply eval_Econs with (v1 := Vptr arg Ptrofs.zero).
    + eapply eval_Elvalue with (loc := arg) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_local | now apply deref_loc_copy].
    + reflexivity.
    + constructor.
Qed.

Definition configured_set w sid values := ProcessCore.replace_set w (Some (sid, values)).

Theorem ipc_create_setall_enabled {Job : Type} ge pid p w jm k capacity sid old b ofs arg R
    (pa pb : list (list Job)) ca cb :
  let values := permits (initial capacity pa pb ca cb) in
  2 <= capacity <= 32 -> ProcessCore.semaphore_set w = Some (sid, old) ->
  (setall_memory capacity (Vptr b ofs) arg * R)%logic (m_phi jm) ->
  ProcessCore.reduce ProcessCore.clight_internal_step ge pid p w (setall_request sid arg k (m_dry jm))
    (ProcessCore.SemaphoreConfigured values)
    (ProcessCore.Running (Clight.Returnstate (Vint Int.zero) k (m_dry jm))) (configured_set w sid values).
Proof.
  cbn zeta. intros Bounds Live Own.
  destruct (ipc_create_setall_operands jm capacity b ofs arg R pa pb ca cb Bounds Own) as [Union Array].
  unfold setall_request, semctl_external, configured_set.
  eapply ProcessCore.ReduceSetAll; [exact Live | exact Union | exact Array |].
  now apply initialization_values_in_range.
Qed.

(* The initializer runs after mmap in main. Import the shared snapshot before
   checking the private arguments, and publish the unchanged bytes on success. *)
Theorem ipc_create_setall_scheduled {Job : Type} ge pid p w original jm k capacity sid old b ofs arg R
    (pa pb : list (list Job)) ca cb :
  let values := permits (initial capacity pa pb ca cb) in
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running original ->
  ProcessCore.with_mem original (m_dry jm) = setall_request sid arg k (m_dry jm) ->
  ProcessCore.import_shared (ProcessCore.mapping w) (ProcessCore.state_mem original) = Some (m_dry jm) ->
  2 <= capacity <= 32 -> ProcessCore.semaphore_set w = Some (sid, old) ->
  (setall_memory capacity (Vptr b ofs) arg * R)%logic (m_phi jm) ->
  ProcessCore.schedule ProcessCore.clight_internal_step ge w pid (ProcessCore.SemaphoreConfigured values)
    (ProcessCore.update_life (configured_set w sid values) pid p
      (ProcessCore.Running (Clight.Returnstate (Vint Int.zero) k (m_dry jm)))).
Proof.
  cbn zeta. intros Present Running Sync Import Bounds Live Own.
  eapply ProcessCore.Scheduled with (w' := configured_set w sid (permits (initial capacity pa pb ca cb)))
      (original := original) (synchronized := m_dry jm); try eassumption.
  - rewrite Sync. eapply ipc_create_setall_enabled; eassumption.
  - cbn [ProcessCore.reconcile ProcessCore.state_mem configured_set ProcessCore.replace_set ProcessCore.mapping].
    exact (ProcessSleep.shared_snapshot_round_trip _ _ _ Import).
Qed.

Theorem ipc_create_setall_outcomes {Job : Type} ge pid p w jm k capacity sid old b ofs arg R event life after
    (pa pb : list (list Job)) ca cb :
  let values := permits (initial capacity pa pb ca cb) in
  2 <= capacity <= 32 -> ProcessCore.semaphore_set w = Some (sid, old) ->
  (setall_memory capacity (Vptr b ofs) arg * R)%logic (m_phi jm) ->
  ProcessCore.reduce ProcessCore.clight_internal_step ge pid p w (setall_request sid arg k (m_dry jm)) event life after ->
  (event = ProcessCore.SemaphoreConfigured values /\
   life = ProcessCore.Running (Clight.Returnstate (Vint Int.zero) k (m_dry jm)) /\
   after = configured_set w sid values) \/
  (event = ProcessCore.SemaphoreCallFailed /\ after = w /\
   exists err m', ProcessCore.set_errno p (m_dry jm) err = Some m' /\
     life = ProcessCore.Running (Clight.Returnstate (ProcessCore.int_arg (-1)) k m')).
Proof.
  cbn zeta. intros Bounds Live Own Step.
  destruct (ipc_create_setall_operands jm capacity b ofs arg R pa pb ca cb Bounds Own) as [Union Array].
  unfold setall_request, semctl_external in Step.
  inversion Step; subst; cbn [ProcessCore.local_c_state ClightLocal.local_c_state] in *; try contradiction.
  - left.
    match goal with
    | Load : Mem.loadv Mptr _ _ = Some (Vptr _ _) |- _ =>
        rewrite Union in Load; injection Load as <- <-
    end.
    match goal with
    | Load : ProcessCore.read_initial_values _ _ _ = Some _ |- _ =>
        rewrite Array in Load; injection Load as <-
    end.
    repeat split; reflexivity.
  - right. repeat split; eauto.
Qed.
