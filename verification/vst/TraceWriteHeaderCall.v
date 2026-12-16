From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import TraceClight TraceWriteAll TraceWriteHeaderEntry ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ProcessPrivateStore ScalarFieldStore MainCleanupTrace ProcessLinuxFile ProgramLink TraceCall TraceRecordWrite WritevMemory.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition header_symbol := TraceCall.trace_rename _header.
Definition header_vector global sh := vector (payload (Vptr global Ptrofs.zero) sh csv_header_bytes) 0.
Definition write_all_func := ProgramLink.rename_func TraceCall.trace_rename f_write_all.
Local Definition write_all_symbol := TraceCall.trace_rename _write_all.
Local Definition write_all_types := [tint; tptr t_iovec; tint].

Local Definition header_base := Evar header_symbol (tarray tuchar 41).
Local Definition header_size := Ebinop Osub (Esizeof (tarray tuchar 41) tulong) (Econst_int Int.one tint) tulong.
Local Definition member_id (base : bool) := if base then _iov_base else _iov_len.
Local Definition member_type (base : bool) := if base then tptr tvoid else tulong.
Local Definition member_offset (base : bool) : Z := if base then 0 else 8.
Local Definition member_chunk (base : bool) := if base then Mptr else Mint64.
Local Definition member_path base := [StructField (member_id base)].
Local Definition header_lhs base := Efield (Evar _head t_iovec) (member_id base) (member_type base).
Local Definition header_rhs (base : bool) := if base then header_base else header_size.
Local Definition header_word (base : bool) global := if base then Vptr global Ptrofs.zero else Vlong (Int64.repr 40).
Local Definition header_repr base global : reptype (nested_field_type t_iovec (member_path base)) :=
  match base as flag return reptype (nested_field_type t_iovec (member_path flag)) with
  | true => Vptr global Ptrofs.zero | false => Vlong (Int64.repr 40) end.
Local Definition assign_header base := Sassign (header_lhs base) (header_rhs base).

Local Definition after_header_init := match fn_body MainCleanupTrace.trace_write_func with
  | Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Local Definition header_guard := match after_header_init with
  | Ssequence (Ssequence _ guard) _ => guard | _ => Sskip end.
Definition after_header_check := match after_header_init with Ssequence _ tail => tail | _ => Sskip end.
Definition write_header_cont caller shared fd head text parts :=
  Kcall (Some _t'1) MainCleanupTrace.trace_write_func (trace_write_env head text parts) (trace_write_regs shared fd)
    (Kseq header_guard (Kseq after_header_check caller)).
Definition at_header_write_all caller shared fd head text parts m :=
  Callstate (Ctypes.Internal write_all_func) [Vint fd; Vptr head Ptrofs.zero; Vint Int.one]
    (write_header_cont caller shared fd head text parts) m.

Local Lemma linked_header_layout :
  match ProgramLink.linked with Some program => forall base : bool,
    match (genv_cenv (globalenv program)) ! _iovec with
    | Some co => Ctypes.field_offset (globalenv program) (member_id base) (co_members co) = Errors.OK (member_offset base, Full)
    | None => False end
  | None => False end.
Proof. vm_compute. intros []; reflexivity. Qed.

Local Lemma eval_header_lhs program head text parts shared fd jm base :
  ProgramLink.linked = Some program ->
  @Clight.eval_lvalue (globalenv program) (trace_write_env head text parts) (trace_write_regs shared fd) (m_dry jm)
    (header_lhs base) head (Ptrofs.repr (member_offset base)) Full.
Proof.
  intro Linked. pose proof linked_header_layout as Layout. rewrite Linked in Layout. specialize (Layout base).
  destruct ((genv_cenv (globalenv program)) ! _iovec) as [co|] eqn:Found; [|contradiction].
  unfold header_lhs. replace (Ptrofs.repr (member_offset base)) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr (member_offset base))) by (now destruct base).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (co := co) (delta := member_offset base);
    [|reflexivity | exact Found | exact Layout].
  eapply eval_Elvalue with (loc := head) (ofs := Ptrofs.zero) (bf := Full).
  - apply eval_Evar_local. unfold trace_write_env. do 2 rewrite PTree.gso by discriminate. apply PTree.gss.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Lemma eval_header_rhs program head text parts shared fd jm base global :
  Genv.find_symbol (globalenv program) header_symbol = Some global ->
  @Clight.eval_expr (globalenv program) (trace_write_env head text parts) (trace_write_regs shared fd) (m_dry jm)
    (header_rhs base) (header_word base global).
Proof.
  intro Header. destruct base; cbn [header_rhs header_word].
  - unfold header_base. eapply eval_Elvalue with (loc := global) (ofs := Ptrofs.zero) (bf := Full).
    + apply eval_Evar_global; [reflexivity | exact Header].
    + apply deref_loc_reference. reflexivity.
  - unfold header_size. eapply eval_Ebinop with (v1 := Vlong (Int64.repr 41)) (v2 := Vint Int.one);
      [constructor | constructor | reflexivity].
Qed.

Local Lemma stores_header_member program caller shared fd head text parts jm view base global contents tail F :
  ProgramLink.linked = Some program -> Genv.find_symbol (globalenv program) header_symbol = Some global ->
  head <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh t_iovec contents (Vptr head Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (trace_write_body caller shared fd head text parts (Ssequence (assign_header base) tail) (m_dry jm), Some view) E0
      (trace_write_body caller shared fd head text parts tail (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    Mem.unchanged_on (fun a _ => a <> head) (m_dry jm) (m_dry after) /\
    app_pred (data_at Tsh t_iovec (upd_reptype t_iovec (member_path base) contents (header_repr base global))
      (Vptr head Ptrofs.zero) * F)%logic (m_phi after).
Proof.
  intros Linked Header Private Current Owned.
  pose proof (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Owned) as Valid.
  assert (Field : field_compatible t_iovec (member_path base) (Vptr head Ptrofs.zero)).
  { unfold member_path. apply field_compatible_cons. split; [destruct base; vm_compute; tauto | exact Valid]. }
  assert (Address : field_address t_iovec (member_path base) (Vptr head Ptrofs.zero) = Vptr head (Ptrofs.repr (member_offset base))).
  { rewrite field_compatible_field_address by exact Field. now destruct base. }
  assert (RoundTrip : decode_val (member_chunk base) (encode_val (member_chunk base) (header_word base global)) = header_word base global).
  { apply TraceRecordWrite.scalar_round_trip. now destruct base. }
  destruct (ScalarFieldStore.store_owned_scalar_field jm t_iovec (member_path base) (member_chunk base) contents
    (header_repr base global) (header_word base global) (Vptr head Ptrofs.zero) F Field ltac:(now destruct base)
    ltac:(now destruct base) ltac:(destruct base; exact (JMeq_refl _)) ltac:(destruct base; exact I) RoundTrip Owned)
    as (after & Write & Ghost & Updated).
  rewrite Address in Write. cbn [Mem.storev] in Write.
  assert (Sync : import_shared (Some view) (m_dry after) = Some (m_dry after)).
  { eapply ProcessPrivateStore.private_store_keeps_import; eassumption. }
  assert (Keep : Mem.unchanged_on (fun a _ => a <> head) (m_dry jm) (m_dry after)).
  { eapply Mem.store_unchanged_on; [exact Write|]. intros; congruence. }
  exists after. split; [|exact (conj Sync (conj Ghost (conj Keep Updated)))].
  unfold trace_write_body, assign_header.
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| | reflexivity].
  - apply OrdinaryViewStep with (synchronized := m_dry jm);
      [exact Current | apply ClightLocal.step_seq | exact (shared_snapshot_round_trip _ _ _ Current)].
  - eapply Smallstep.star_left with (t1 := E0) (t2 := E0)
      (s2 := (State MainCleanupTrace.trace_write_func Sskip (Kseq tail caller) (trace_write_env head text parts)
        (trace_write_regs shared fd) (m_dry after), Some view)); [| | reflexivity].
    { apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | |exact (shared_snapshot_round_trip _ _ _ Sync)].
      eapply ClightLocal.step_assign with (loc := head) (ofs := Ptrofs.repr (member_offset base)) (bf := Full)
        (v2 := header_word base global) (v := header_word base global);
        [exact (eval_header_lhs _ _ _ _ _ _ _ _ Linked)|exact (eval_header_rhs _ _ _ _ _ _ _ _ _ Header)|now destruct base|].
      eapply assign_loc_value with (chunk := member_chunk base); [now destruct base|exact Write]. }
    apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry after);
      [exact Sync | apply ClightLocal.step_skip_seq | exact (shared_snapshot_round_trip _ _ _ Sync)].
Qed.

Local Lemma linked_write_all_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) write_all_symbol = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some (Ctypes.Internal write_all_func)
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Lemma linked_header_init_shape :
  fn_body MainCleanupTrace.trace_write_func =
  Ssequence (assign_header true) (Ssequence (assign_header false) after_header_init).
Proof. reflexivity. Qed.

Local Lemma header_calls_write_all program caller shared fd head text parts m :
  ProgramLink.linked = Some program ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (trace_write_body caller shared fd head text parts after_header_init m)
    (at_header_write_all caller shared fd head text parts m).
Proof.
  intro Linked. pose proof linked_write_all_symbol as Symbols. rewrite Linked in Symbols.
  destruct Symbols as (fn & Position & Function).
  unfold trace_write_body.
  do 2 (eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_seq | reflexivity] |]).
  unfold at_header_write_all, write_header_cont.
  eapply Relation_Operators.rt1n_trans; [split | apply Relation_Operators.rt1n_refl].
  - eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := write_all_types) (tyres := tint) (cconv := cc_default).
    + reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [apply eval_Evar_global; [reflexivity | exact Position] | apply deref_loc_reference; reflexivity].
    + unfold write_all_types. eapply eval_Econs with (v1 := Vint fd);
        [apply eval_Etempvar, PTree.gss | reflexivity |].
      eapply eval_Econs with (v1 := Vptr head Ptrofs.zero).
      * apply eval_Eaddrof, eval_Evar_local. unfold trace_write_env. do 2 rewrite PTree.gso by discriminate. apply PTree.gss.
      * reflexivity.
      * eapply eval_Econs with (v1 := Vint Int.one); [constructor | reflexivity | constructor].
    + exact Function.
    + reflexivity.
  - reflexivity.
Qed.

Theorem linked_header_descriptors program caller shared fd head text parts jm view global sh F :
  let header := header_vector global sh in
  ProgramLink.linked = Some program -> Genv.find_symbol (globalenv program) header_symbol = Some global ->
  head <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> readable_share sh ->
  app_pred (trace_head_at head * F)%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (trace_write_body caller shared fd head text parts (fn_body MainCleanupTrace.trace_write_func) (m_dry jm), Some view) E0
      (at_header_write_all caller shared fd head text parts (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    Mem.unchanged_on (fun a _ => a <> head) (m_dry jm) (m_dry after) /\
    vector_ok header /\ flatten [header] = csv_header_bytes /\
    app_pred (descriptors (Vptr head Ptrofs.zero) [header] * F)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Header Private Current Readable Owned.
  set (v := header_vector global sh) in *.
  destruct (stores_header_member program caller shared fd head text parts jm view true global (default_val t_iovec)
    (Ssequence (assign_header false) after_header_init) F Linked Header Private Current Owned)
    as (first & Base & FirstSync & FirstGhost & FirstKeep & FirstOwn).
  destruct (stores_header_member program caller shared fd head text parts first view false global
    (upd_reptype t_iovec (member_path true) (default_val t_iovec) (header_repr true global)) after_header_init F
    Linked Header Private FirstSync FirstOwn) as (after & Extent & LastSync & LastGhost & LastKeep & LastOwn).
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _
    (header_calls_write_all program caller shared fd head text parts (m_dry after) Linked) LastSync) as Invoke.
  exists after. split.
  { rewrite linked_header_init_shape.
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Base | | reflexivity].
    eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Extent | exact Invoke | reflexivity]. }
  split; [exact LastSync |]. split; [now rewrite LastGhost, FirstGhost |].
  split; [exact (Mem.unchanged_on_trans _ _ _ _ FirstKeep LastKeep)|].
  split.
  { unfold v, vector_ok, header_vector. cbn [vector_payload vector_offset payload_address payload_share payload_bytes].
    split; [exact I |]. split; [exact Readable |].
    split; [change (0 < 40)%nat; lia | change (40 <= Ptrofs.max_unsigned); rep_lia]. }
  split; [reflexivity |].
  change (app_pred (VST.msl.seplog.sepcon
    (VST.msl.seplog.sepcon (data_at Tsh t_iovec (vector_repr v) (Vptr head Ptrofs.zero)) VST.msl.seplog.emp) F) (m_phi after)).
  rewrite VST.msl.seplog.sepcon_emp. exact LastOwn.
Qed.

Theorem linked_trace_write_passes_csv_header program caller shared fd head text parts jm view global sh F :
  let header := header_vector global sh in
  let payload_mem := payload_at (vector_payload header) in
  ProgramLink.linked = Some program -> Genv.find_symbol (globalenv program) header_symbol = Some global ->
  head <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> readable_share sh ->
  app_pred (trace_head_at head * (payload_mem * F))%logic (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (trace_write_body caller shared fd head text parts (fn_body MainCleanupTrace.trace_write_func) (m_dry jm), Some view) E0
      (at_header_write_all caller shared fd head text parts (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    vector_ok header /\ flatten [header] = csv_header_bytes /\
    app_pred (descriptors (Vptr head Ptrofs.zero) [header] * (payload_mem * F))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Header Private Current Readable Owned.
  destruct (linked_header_descriptors program caller shared fd head text parts jm view global sh _
    Linked Header Private Current Readable Owned) as (after & Path & Sync & Ghost & _ & Rest).
  exists after. exact (conj Path (conj Sync (conj Ghost Rest))).
Qed.
