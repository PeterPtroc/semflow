From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps binop_lemmas4.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProcessSleep ProcessWritev TraceClight TraceRecordProof.
From SemFlow Require ClightLocal ClightSharedField ProcessLinuxFile ProgramLink ScalarStore TraceCall TraceLockedEntry
  SharedStoreView TraceAtomic TraceRelease WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Local Definition member_at ge tag member offset :=
  match PTree.get tag (genv_cenv ge) with
  | Some co => Ctypes.field_offset ge member (co_members co) = Errors.OK (offset, Full)
  | None => False
  end.

Local Lemma eval_member ge te m reg tag id ty b ofs z :
  member_at ge tag id z -> PTree.get reg te = Some (Vptr b ofs) ->
  @Clight.eval_lvalue ge empty_env te m
    (Efield (Ederef (Etempvar reg (tptr (Tstruct tag noattr))) (Tstruct tag noattr)) id ty)
    b (Ptrofs.add ofs (Ptrofs.repr z)) Full.
Proof.
  unfold member_at. destruct (PTree.get tag (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  intros Layout Reg. eapply eval_Efield_struct with (co := co) (delta := z); try eassumption; [|reflexivity].
  eapply eval_Elvalue with (bf := Full).
  - apply eval_Ederef, eval_Etempvar. exact Reg.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Definition trace_members :=
  [(_Shared, _trace, 792); (_Shared, _buffer, 0); (_Buffer, _count, 4);
   (_Actor, _type, 4); (_Task, _id, 0); (_Task, _type, 8);
   (_TraceRecord, _actor, 0); (_TraceRecord, _id, 8); (_TraceRecord, _pid, 16);
   (_TraceRecord, _event, 20); (_TraceRecord, _value, 24); (_TraceRecord, _kind, 28);
   (_TraceRecord, _na, 29); (_TraceRecord, _nb, 30)].

Local Definition trace_layout ge :=
  @Ctypes.sizeof (genv_cenv ge) t_record = 32 /\
  Forall (fun '(tag, member, offset) => member_at ge tag member offset) trace_members.

Local Definition member_check (env : composite_env) tag member offset :=
  match PTree.get tag env with
  | Some co =>
      match Ctypes.field_offset env member (co_members co) with
      | Errors.OK (z, Full) => Z.eqb z offset
      | _ => false
      end
  | None => false
  end.

Local Lemma member_check_sound ge tag member offset :
  member_check (genv_cenv ge) tag member offset = true -> member_at ge tag member offset.
Proof.
  unfold member_check, member_at.
  destruct (PTree.get tag (genv_cenv ge)) as [co |]; [|discriminate].
  destruct (Ctypes.field_offset ge member (co_members co)) as [[z bf] |]; [|discriminate].
  destruct bf; [|discriminate]. intros Eq. now apply Z.eqb_eq in Eq; subst.
Qed.

Local Lemma linked_layout :
  match ProgramLink.linked with Some program => trace_layout (globalenv program) | None => False end.
Proof.
  assert (Check :
    option_map (fun p : Clight.program => (@Ctypes.sizeof (prog_comp_env p) t_record,
      forallb (fun '(tag, member, offset) => member_check (prog_comp_env p) tag member offset)
        trace_members)) ProgramLink.linked = Some (32, true)) by (vm_compute; reflexivity).
  destruct ProgramLink.linked as [p |]; [|discriminate]. cbn in Check.
  inversion Check as [[Size Members]]. split; [exact Size |].
  apply Forall_forall. intros [[tag member] offset] InMember.
  apply member_check_sound. exact (proj1 (forallb_forall (fun '(tag, member, offset) =>
    member_check (prog_comp_env p) tag member offset) trace_members) Members _ InMember).
Qed.

Local Lemma layout_member ge tag m n :
  trace_layout ge -> In (tag, m, n) trace_members -> member_at ge tag m n.
Proof. intros [_ Layout] InList. exact (proj1 (Forall_forall _ _) Layout (tag, m, n) InList). Qed.

Local Ltac member_layout Layout := apply layout_member; [exact Layout | cbn [trace_members In]; tauto].
Local Ltac temp_lookup := repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity.

Local Definition slot_offset i := 792 + 32 * i.
Local Definition slot_ptr b i := Vptr b (Ptrofs.repr (slot_offset i)).

Local Lemma owned_field_compatible jm t path sh (v : reptype (nested_field_type t path)) p F :
  app_pred (field_at sh t path v p * F)%logic (m_phi jm) -> field_compatible t path p.
Proof.
  intro Own. pose proof (WritevMemory.from_frame jm _ _ F (field_at_local_facts sh t path v p) Own) as Facts.
  destruct Facts as (part & rest & _ & [Compatible _] & _). exact Compatible.
Qed.

Local Lemma field_load jm t path (v : reptype (nested_field_type t path)) p F address ch x :
  app_pred (field_at Tsh t path v p * F)%logic (m_phi jm) ->
  field_address t path p = address ->
  access_mode (nested_field_type t path) = By_value ch -> type_is_volatile (nested_field_type t path) = false ->
  JMeq x v -> x <> Vundef -> Mem.loadv ch (m_dry jm) address = Some x.
Proof.
  intros Own Address Mode Volatile Repr Defined. rewrite field_at_data_at, Address in Own.
  eapply ScalarStore.load_owned_scalar; try eassumption. eapply access_mode_by_value'; eassumption.
Qed.

Local Lemma field_eval ge te m reg tag id ty b ofs z ch v :
  member_at ge tag id z -> PTree.get reg te = Some (Vptr b ofs) -> access_mode ty = By_value ch ->
  Mem.loadv ch m (Vptr b (Ptrofs.add ofs (Ptrofs.repr z))) = Some v ->
  @Clight.eval_expr ge empty_env te m
    (Efield (Ederef (Etempvar reg (tptr (Tstruct tag noattr))) (Tstruct tag noattr)) id ty) v.
Proof.
  intros Layout Reg Mode Load. eapply eval_Elvalue with (bf := Full).
  - eapply eval_member; eassumption.
  - eapply deref_loc_value; eassumption.
Qed.

Local Lemma trace_view_step ge s t m v :
  state_mem s = m -> state_mem t = m -> import_shared (Some v) m = Some m ->
  ClightLocal.ordinary_step ge s t -> ordinary_view_step ge (s, Some v) E0 (t, Some v).
Proof.
  intros From To Current Step. apply OrdinaryViewStep with (synchronized := m).
  - now rewrite From.
  - rewrite <- From at 1. replace (with_mem s (state_mem s)) with s by now destruct s. exact Step.
  - rewrite To. exact (shared_snapshot_round_trip _ _ _ Current).
Qed.

(* Keep the dry stores alongside the scheduled path. Each assignment is
   confined to this slot and may publish only the two supplied pointers. *)
Definition record_value actor id v := v = actor \/ v = id \/ exists n, v = Vint n.
Definition record_edit b i actor id m after := exists ch delta v,
  0 <= delta /\ delta + size_chunk ch <= 32 /\ record_value actor id v /\
  Mem.store ch m b (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (slot_offset i)) (Ptrofs.repr delta))) v = Some after.
Definition record_stores b i actor id := clos_refl_trans_1n mem (record_edit b i actor id).

(* Preserve the individual frame of each assignment as well as the
   aggregate list of dry stores. The scheduler can interleave at each one. *)
Definition record_motion b i ge (src : process_view) tr (dst : process_view) :=
  ordinary_view_step ge src tr dst /\
  import_shared (snd src) (state_mem (fst src)) = Some (state_mem (fst src)) /\
  option_map shared_block (snd dst) = option_map shared_block (snd src) /\
  (state_mem (fst src) = state_mem (fst dst) \/ exists actor id,
    record_edit b i actor id (state_mem (fst src)) (state_mem (fst dst))).

Local Lemma motion_steps b i ge src dst : Smallstep.star (record_motion b i) ge src E0 dst ->
  Smallstep.star ordinary_view_step ge src E0 dst.
Proof.
  refine (@Smallstep.star_E0_ind Clight.genv process_view (record_motion b i) ge
    (fun s t => Smallstep.star ordinary_view_step ge s E0 t) _ _ src dst).
  - intro. apply Smallstep.star_refl.
  - intros s m t [Move _] Tail. eapply Smallstep.star_left; [exact Move|exact Tail|reflexivity].
Qed.

Local Lemma prepend_trace_step ge from middle b i actor id (finish : juicy_mem -> SharedView -> temp_env -> process_view)
    (P : juicy_mem -> SharedView -> temp_env -> Prop) :
  ordinary_view_step ge from E0 middle ->
  import_shared (snd from) (state_mem (fst from)) = Some (state_mem (fst from)) ->
  option_map shared_block (snd middle) = option_map shared_block (snd from) ->
  (state_mem (fst from) = state_mem (fst middle) \/ record_edit b i actor id (state_mem (fst from)) (state_mem (fst middle))) ->
  (exists after next regs, Smallstep.star (record_motion b i) ge middle E0 (finish after next regs) /\
    record_stores b i actor id (state_mem (fst middle)) (m_dry after) /\ P after next regs) ->
  exists after next regs, Smallstep.star (record_motion b i) ge from E0 (finish after next regs) /\
    record_stores b i actor id (state_mem (fst from)) (m_dry after) /\ P after next regs.
Proof.
  intros Step Sync Block Edit (after & next & regs & Rest & Stores & Post).
  exists after, next, regs. split.
  { eapply Smallstep.star_left with (t1:=E0); [|exact Rest|reflexivity].
    refine (conj Step (conj Sync (conj Block _))). destruct Edit as [Same|Write].
    - now left.
    - right. exists actor, id. exact Write. }
  split; [|exact Post].
  destruct Edit as [Same|Write]; [now rewrite Same|econstructor 2; eassumption].
Qed.

Local Ltac trace_step next :=
  eapply prepend_trace_step;
  [eapply trace_view_step; [ | | | next]; [reflexivity | reflexivity | eassumption] |cbn [fst snd state_mem]; eassumption|reflexivity|left; reflexivity|].
Local Ltac trace_seq := trace_step ltac:(apply ClightLocal.step_seq).
Local Ltac trace_skip := trace_step ltac:(apply ClightLocal.step_skip_seq).
Local Ltac trace_set value evaluator := trace_step ltac:(eapply ClightLocal.step_set with (v := value); evaluator).

Local Lemma trace_scalar_write ge k te jm view b i F field delta lhs_rhs ty chunk
    (contents : reptype t_record) (new : reptype (nested_field_type t_record [StructField field])) raw value :
  trace_layout ge -> In (_TraceRecord, field, delta) trace_members ->
  PTree.get _record te = Some (slot_ptr b i) ->
  field_compatible t_record [StructField field] (slot_ptr b i) ->
  nested_field_offset t_record [StructField field] = delta ->
  nested_field_type t_record [StructField field] = ty -> access_mode ty = By_value chunk ->
  type_is_volatile ty = false ->
  @Clight.eval_expr ge empty_env te (m_dry jm) lhs_rhs raw ->
  Cop.sem_cast raw (typeof lhs_rhs) ty (m_dry jm) = Some value ->
  JMeq new value -> tc_val ty value -> decode_val chunk (encode_val chunk value) = value ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh t_record contents (slot_ptr b i) * F)%logic (m_phi jm) ->
  exists after next,
    ordinary_view_step ge
      (State TraceCall.trace_locked_fn
        (Sassign (Efield (Ederef (Etempvar _record (tptr t_record)) t_record) field ty) lhs_rhs)
        k empty_env te (m_dry jm), Some view) E0
      (State TraceCall.trace_locked_fn Sskip k empty_env te (m_dry after), Some next) /\
    Mem.store chunk (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add (Ptrofs.repr (slot_offset i)) (Ptrofs.repr delta))) value = Some (m_dry after) /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = shared_block view /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t_record (upd_reptype t_record [StructField field] contents new) (slot_ptr b i) * F)%logic
      (m_phi after).
Proof.
  intros Layout Member Pointer Compatible Offset FieldType Mode Nonvolatile Read Cast Repr Typed Encoding Synced Own.
  apply ClightSharedField.shared_field_assignment with (chunk := chunk) (address := Ptrofs.add (Ptrofs.repr (slot_offset i)) (Ptrofs.repr delta))
    (raw := raw) (value := value); try assumption.
  - rewrite field_compatible_field_address, Offset by exact Compatible. unfold slot_ptr. cbn [offset_val].
    now rewrite Ptrofs.add_commut.
  - symmetry. exact FieldType.
  - eapply eval_member; [eapply layout_member; eassumption | exact Pointer].
Qed.

Local Definition occupancy_expr i :=
  Ederef (Ebinop Oadd
    (Efield (Efield (Ederef (Etempvar _shared (tptr t_shared)) t_shared)
      _buffer (Tstruct _Buffer noattr)) _count (tarray tuint 2))
    (Econst_int (Int.repr i) tint) (tptr tuint)) tuint.

Local Lemma eval_occupancy ge te (jm : juicy_mem) b i n F :
  trace_layout ge -> PTree.get _shared te = Some (Vptr b Ptrofs.zero) ->
  (i = 0 \/ i = 1) ->
  (field_at Tsh t_shared (occupancy_path i) (vint n) (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  @Clight.eval_expr ge empty_env te (m_dry jm) (occupancy_expr i) (vint n).
Proof.
  intros Layout Shared Index Own.
  assert (Field : field_compatible t_shared (occupancy_path i) (Vptr b Ptrofs.zero))
    by (eapply owned_field_compatible; exact Own).
  assert (Addr : field_address t_shared (occupancy_path i) (Vptr b Ptrofs.zero) = Vptr b (Ptrofs.repr (4 + 4*i))).
  { rewrite field_compatible_field_address by exact Field. destruct Index as [-> | ->]; reflexivity. }
  pose proof (field_load jm t_shared (occupancy_path i) (vint n) (Vptr b Ptrofs.zero) F _ Mint32
    (vint n) Own Addr eq_refl eq_refl (JMeq_refl _) ltac:(discriminate)) as Read.
  assert (Buffer : @Clight.eval_expr ge empty_env te (m_dry jm)
    (Efield (Ederef (Etempvar _shared (tptr t_shared)) t_shared) _buffer (Tstruct _Buffer noattr))
    (Vptr b Ptrofs.zero)).
  { apply eval_Elvalue with (bf := Full) (loc := b) (ofs := Ptrofs.zero).
    - apply (eval_member ge te (m_dry jm) _shared _Shared _buffer (Tstruct _Buffer noattr) b Ptrofs.zero 0);
        [member_layout Layout | exact Shared].
    - now apply deref_loc_copy. }
  pose proof (ltac:(member_layout Layout) : member_at ge _Buffer _count 4) as Count.
  unfold member_at in Count. destruct (PTree.get _Buffer (genv_cenv ge)) as [co |] eqn:Composite; [|contradiction].
  unfold occupancy_expr. apply eval_Elvalue with (bf := Full) (loc := b) (ofs := Ptrofs.repr (4 + 4*i)).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.repr 4)) (v2 := vint i).
    + apply eval_Elvalue with (bf := Full) (loc := b) (ofs := Ptrofs.repr 4).
      * eapply eval_Efield_struct with (ofs := Ptrofs.zero) (co := co) (delta := 4);
          [exact Buffer | reflexivity | exact Composite | exact Count].
      * now apply deref_loc_reference.
    + constructor.
    + destruct Index as [-> | ->]; reflexivity.
  - eapply deref_loc_value; [reflexivity | exact Read].
Qed.

Local Lemma scalar_round_trip chunk v :
  Val.load_result chunk v = v -> decode_val chunk (encode_val chunk v) = v.
Proof.
  intro Result. rewrite <- Result at 2.
  eapply decode_encode_val_similar; [reflexivity | reflexivity | apply decode_encode_val_general].
Qed.

Local Ltac compatible_member Own :=
  apply field_compatible_cons; split;
  [vm_compute; repeat (first [left; reflexivity | right]); try reflexivity | eapply owned_field_compatible with (path := []); exact Own].

Local Ltac write_record_field Layout Synced Own Pointer field delta chunk raw value Read result :=
  cbn [ProgramLink.rename_expr];
  lazymatch goal with
  | |- exists _ _ _, Smallstep.star _ ?ge
        (State _ (Sassign (Efield _ _ ?lhs_ty) ?rhs) ?k _ ?te _, Some ?view) _ _ /\ _ =>
    lazymatch type of Own with
    | context [data_at Tsh t_record ?contents (slot_ptr ?b ?i)] =>
      let F := lazymatch type of Own with context [(data_at Tsh t_record contents (slot_ptr b i) * ?F)%logic] => F | _ => fail "record frame pattern" end in
      let jm := lazymatch type of Own with context [m_phi ?jm] => jm end in
      let new := constr:((value : val) : reptype (nested_field_type t_record [StructField field])) in
      let After := fresh "after" in let Next := fresh "next" in let Step := fresh "Write" in
      let Current := fresh "Current" in let Block := fresh "Block" in let Size := fresh "Size" in
      let Ghost := fresh "Ghost" in let Updated := fresh "Updated" in let Store := fresh "Store" in
      destruct (trace_scalar_write ge k te jm view b i F field delta rhs lhs_ty chunk contents new raw value
        Layout ltac:(cbn [trace_members In]; tauto) ltac:(Pointer) ltac:(compatible_member Own)
        eq_refl eq_refl eq_refl eq_refl ltac:(Read)
        ltac:(first [reflexivity | lazymatch value with vint ?z =>
          change (Some (Vint (Int.zero_ext 8 (Int.repr z))) = Some (vint z));
          rewrite byte_store_range by lia; reflexivity end]) (JMeq_refl _)
        ltac:(first [exact I | lazymatch value with vint ?z =>
          change (Int.unsigned (Int.repr z) <= 255); rewrite Int.unsigned_repr by rep_lia; lia end | fail "untyped field value" ])
        ltac:(apply scalar_round_trip; first [reflexivity | lazymatch value with vint ?z =>
          change (Vint (Int.zero_ext 8 (Int.repr z)) = vint z); rewrite byte_store_range by lia; reflexivity end]) Synced Own)
        as (After & Next & Step & Store & Current & Block & Size & Ghost & Updated);
      eapply prepend_trace_step; [exact Step |exact Synced|exact (f_equal (@Some block) Block)|right; exists chunk, delta, value;
        split; [lia|]; split; [change (delta + size_chunk chunk <= 32); vm_compute; discriminate || reflexivity|];
        split; [first [left; reflexivity | right; left; reflexivity | right; right; eexists; reflexivity] | exact Store] |];
      clear Step Store; result After Next Current Block Size Ghost Updated
    | _ => fail "record ownership pattern"
    end
  | _ => fail "record assignment pattern"
  end.

Local Definition seq_tail stmt := match stmt with Ssequence _ tail => tail | _ => Sskip end.
Local Definition trace_record_body := seq_tail (seq_tail (seq_tail (seq_tail (seq_tail (fn_body TraceCall.trace_locked_fn))))).
Local Definition at_trace_occupancies k te m :=
  State TraceCall.trace_locked_fn
    (seq_tail (seq_tail (seq_tail (seq_tail (seq_tail (seq_tail trace_record_body)))))) k empty_env te m.

Local Definition occupancy_inputs b na nb F :=
  (field_at Tsh t_shared (occupancy_path 0) (vint na) (Vptr b Ptrofs.zero) *
   (field_at Tsh t_shared (occupancy_path 1) (vint nb) (Vptr b Ptrofs.zero) * F))%logic.

Local Definition before_occupancy actor id pid ev result kind na nb : reptype t_record :=
  (actor, (id, (Vint pid, (vint ev, (Vint result, (vint kind, (na, nb))))))).

Local Lemma trace_writes_occupancies ge k te jm view b i F actor id pid ev result kind old_na old_nb na nb :
  trace_layout ge -> PTree.get _shared te = Some (Vptr b Ptrofs.zero) ->
  PTree.get _record te = Some (slot_ptr b i) ->
  0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (data_at Tsh t_record (before_occupancy actor id pid ev result kind old_na old_nb) (slot_ptr b i) *
    occupancy_inputs b na nb F)%logic (m_phi jm) ->
  exists after next regs,
    Smallstep.star (record_motion b i) ge (at_trace_occupancies k te (m_dry jm), Some view) E0
      (TraceRelease.at_trace_publish k regs (m_dry after), Some next) /\
    record_stores b i actor id (m_dry jm) (m_dry after) /\
    PTree.get _shared regs = PTree.get _shared te /\ PTree.get _index regs = PTree.get _index te /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = shared_block view /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t_record (record_fields actor id pid ev result kind na nb) (slot_ptr b i) *
      occupancy_inputs b na nb F)%logic (m_phi after).
Proof.
  intros Layout Shared Pointer Na Nb Synced Own.
  unfold at_trace_occupancies.
  trace_seq. trace_seq.
  trace_set (vint na) ltac:(eapply eval_occupancy with (i := 0) (F := TT%logic);
    [exact Layout | exact Shared | now left |
     eapply WritevMemory.use_derives; [|exact Own]; unfold occupancy_inputs; cancel; apply (@TT_right mpred Nveric)]).
  trace_skip.
  let read := ltac:(apply eval_Etempvar, PTree.gss) in
  let rest := ltac:(fun after next current block size ghost updated => rename after into after_a; rename next into view_a;
    rename current into CurrentA; rename block into BlockA; rename size into SizeA; rename ghost into GhostA;
    rename updated into UpdatedA) in
  write_record_field Layout Synced Own ltac:(rewrite PTree.gso by discriminate; exact Pointer)
    _na 29 Mint8unsigned (vint na) (vint na) read rest.
  trace_skip. trace_seq. trace_seq.
  trace_set (vint nb) ltac:(eapply eval_occupancy with (i := 1) (F := TT%logic);
    [exact Layout | rewrite PTree.gso by discriminate; exact Shared | now right |
     eapply WritevMemory.use_derives; [|exact UpdatedA]; unfold occupancy_inputs; cancel; apply (@TT_right mpred Nveric)]).
  trace_skip.
  let read := ltac:(apply eval_Etempvar, PTree.gss) in
  let rest := ltac:(fun after next current block size ghost updated => rename after into after_b; rename next into view_b;
    rename current into CurrentB; rename block into BlockB; rename size into SizeB; rename ghost into GhostB;
    rename updated into UpdatedB) in
  write_record_field Layout CurrentA UpdatedA ltac:(do 2 (rewrite PTree.gso by discriminate); exact Pointer)
    _nb 30 Mint8unsigned (vint nb) (vint nb) read rest.
  trace_skip.
  exists after_b, view_b, (PTree.set _t'6 (vint nb) (PTree.set _t'7 (vint na) te)).
  split; [apply Smallstep.star_refl |].
  split; [constructor|].
  split; [temp_lookup |]. split; [temp_lookup |].
  repeat split; try eassumption; congruence.
Qed.

Local Definition at_trace_values k te m :=
  State TraceCall.trace_locked_fn (seq_tail (seq_tail trace_record_body)) k empty_env te m.

Local Lemma event_is_reap ev : 0 <= ev <= 5 -> Int.eq (Int.repr ev) (Int.repr 5) = (ev =? 5).
Proof.
  intro Range. unfold Int.eq. rewrite !Int.unsigned_repr by rep_lia.
  destruct (zeq ev 5) as [-> | Different]; [reflexivity | symmetry; now apply Z.eqb_neq].
Qed.

Local Ltac trace_if_int lhs rhs comparison decision :=
  trace_step ltac:(eapply ClightLocal.step_ifthenelse with (b := decision) (v1 := Val.of_bool decision);
    [eapply eval_Ebinop with (v1 := lhs) (v2 := rhs);
      [apply eval_Etempvar; eassumption | apply eval_Econst_int | comparison] | reflexivity]).

Local Ltac name_store tag :=
  fun after next current block size ghost updated =>
    let dry := fresh "memory_" tag in let mapping := fresh "view_" tag in
    let sync := fresh "Current_" tag in let mapped := fresh "Block_" tag in
    let length := fresh "Size_" tag in let history := fresh "Ghost_" tag in let own := fresh "Owned_" tag in
    rename after into dry; rename next into mapping; rename current into sync;
    rename block into mapped; rename size into length; rename ghost into history; rename updated into own.

Local Lemma trace_writes_values ge k te jm view b i F (actor id : val) pid ev result typ
    (old_pid old_ev old_result old_kind old_na old_nb : val) na nb :
  trace_layout ge -> PTree.get _shared te = Some (Vptr b Ptrofs.zero) ->
  PTree.get _record te = Some (slot_ptr b i) -> PTree.get _pid te = Some (Vint pid) ->
  PTree.get _event te = Some (vint ev) -> PTree.get _value te = Some (Vint result) ->
  PTree.get _type te = Some (vint (kind_code typ)) ->
  0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (data_at Tsh t_record (actor, (id, (old_pid, (old_ev, (old_result, (old_kind, (old_na, old_nb)))))))
    (slot_ptr b i) * occupancy_inputs b na nb F)%logic (m_phi jm) ->
  exists after next regs,
    Smallstep.star (record_motion b i) ge (at_trace_values k te (m_dry jm), Some view) E0
      (TraceRelease.at_trace_publish k regs (m_dry after), Some next) /\
    record_stores b i actor id (m_dry jm) (m_dry after) /\
    PTree.get _shared regs = PTree.get _shared te /\ PTree.get _index regs = PTree.get _index te /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = shared_block view /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (data_at Tsh t_record (record_fields actor id pid ev result (kind_byte ev typ) na nb) (slot_ptr b i) *
      occupancy_inputs b na nb F)%logic (m_phi after).
Proof.
  intros Layout Shared Pointer Pid Event Result ActorType Ev Na Nb Synced Own.
  unfold at_trace_values. trace_seq.
  write_record_field Layout Synced Own ltac:(exact Pointer) _pid 16 Mint32 (Vint pid) (Vint pid)
    ltac:(now apply eval_Etempvar) ltac:(let tag := fresh "stored_pid" in name_store tag).
  trace_skip. trace_seq.
  write_record_field Layout Current_stored_pid Owned_stored_pid ltac:(exact Pointer) _event 20 Mint32 (vint ev) (vint ev)
    ltac:(now apply eval_Etempvar) ltac:(let tag := fresh "stored_event" in name_store tag).
  trace_skip. trace_seq.
  write_record_field Layout Current_stored_event Owned_stored_event ltac:(exact Pointer) _value 24 Mint32 (Vint result) (Vint result)
    ltac:(now apply eval_Etempvar) ltac:(let tag := fresh "stored_value" in name_store tag).
  trace_skip. trace_seq. trace_seq.
  assert (Eq := event_is_reap ev Ev).
  assert (Range : 0 <= kind_byte ev typ <= 255) by apply kind_byte_bound.
  destruct (ev =? 5) eqn:Reap.
  1: trace_if_int (vint ev) (vint 5) ltac:(change (Some (Val.of_bool (Int.eq (Int.repr ev) (Int.repr 5))) =
        Some (Val.of_bool true)); now rewrite Eq) true.
  1: trace_set (vint 45) ltac:(eapply eval_Ecast; [apply eval_Econst_int | reflexivity]).
  2: trace_if_int (vint ev) (vint 5) ltac:(change (Some (Val.of_bool (Int.eq (Int.repr ev) (Int.repr 5))) =
        Some (Val.of_bool false)); now rewrite Eq) false.
  2: destruct typ.
  2: trace_if_int (vint 1) (vint 0) ltac:(reflexivity) false.
  3: trace_if_int (vint 0) (vint 0) ltac:(reflexivity) true.
  2-3: trace_seq.
  2: trace_set (vint 66) ltac:(eapply eval_Ecast; [apply eval_Econst_int | reflexivity]).
  3: trace_set (vint 65) ltac:(eapply eval_Ecast; [apply eval_Econst_int | reflexivity]).
  2-3: trace_skip.
  2: trace_set (vint 66) ltac:(eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | reflexivity]).
  3: trace_set (vint 65) ltac:(eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | reflexivity]).
  all: trace_skip.
  all: let role := lazymatch type of ActorType with context [kind_code ?role] => role end in
    let read := ltac:(apply eval_Etempvar; rewrite PTree.gss; unfold kind_byte; now rewrite Reap) in
    write_record_field Layout Current_stored_value Owned_stored_value
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Pointer) _kind 28 Mint8unsigned
      (vint (kind_byte ev role)) (vint (kind_byte ev role)) read ltac:(let tag := fresh "stored_kind" in name_store tag).
  all: trace_skip.
  all: lazymatch goal with
  | |- exists _ _ _, Smallstep.star _ _ (State _ _ _ _ ?regs _, Some _) _ _ /\ _ =>
    let role := lazymatch type of ActorType with context [kind_code ?role] => role end in
    destruct (trace_writes_occupancies ge k regs memory_stored_kind view_stored_kind b i F actor id pid ev result
      (kind_byte ev role) old_na old_nb na nb Layout
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Shared)
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Pointer) Na Nb Current_stored_kind Owned_stored_kind)
      as (after & next & out & Path & Stores & SharedOut & IndexOut & Current & Block & Size & Ghost & Owned);
    exists after, next, out; split; [exact Path |]; split; [exact Stores|];
    split; [rewrite SharedOut; temp_lookup |]; split; [rewrite IndexOut; temp_lookup |];
    repeat split; try eassumption; congruence
  end.
Qed.

Local Definition task_test :=
  Ebinop Oeq (Etempvar _task (tptr t_task)) (Ecast (Econst_int Int.zero tint) (tptr tvoid)) tint.

Local Lemma eval_task_test ge te jm j (R : mpred) :
  PTree.get _task te = Some (task_param j) -> (task_fields j * R)%logic (m_phi jm) ->
  @Clight.eval_expr ge empty_env te (m_dry jm) task_test (Val.of_bool (match j with None => true | Some _ => false end)).
Proof.
  intros Task Fields.
  eapply eval_Ebinop with (v1 := task_param j) (v2 := nullval).
  - now apply eval_Etempvar.
  - eapply eval_Ecast; [apply eval_Econst_int | reflexivity].
  - destruct j as [[job jid bt] |]; [|reflexivity].
    assert (JobPtr : isptr job).
    { assert (Compatible : field_compatible t_task [StructField _id] job).
      { eapply owned_field_compatible with (v := jid) (sh := Tsh) (F := TT%logic).
        eapply WritevMemory.use_derives; [|exact Fields]. cbn [task_fields]. cancel.
        apply (@TT_right mpred Nveric). }
      exact (proj1 Compatible). }
    destruct job as [| | | | |job ofs]; try contradiction.
    change (option_map Val.of_bool (if Mem.weak_valid_pointer (m_dry jm) job (Ptrofs.unsigned ofs)
      then Some false else None) = Some Vfalse).
    assert (Valid : Mem.weak_valid_pointer (m_dry jm) job (Ptrofs.unsigned ofs) = true).
    { apply weak_valid_pointer_dry. eapply WritevMemory.use_derives; [|exact Fields].
      cbn [task_fields]. apply valid_pointer_weak', sepcon_valid_pointer1, sepcon_valid_pointer2, task_id_valid. }
    now rewrite Valid.
Qed.

Local Lemma eval_task_id ge te jm job jid bt (R : mpred) :
  trace_layout ge -> PTree.get _task te = Some job -> isptr jid ->
  (task_fields (Some (logged_task job jid bt)) * R)%logic (m_phi jm) ->
  @Clight.eval_expr ge empty_env te (m_dry jm)
    (Efield (Ederef (Etempvar _task (tptr t_task)) t_task) _id (tptr tuchar)) jid.
Proof.
  intros Layout Task IdPtr Fields.
  assert (Own : (field_at Tsh t_task [StructField _id] jid job * TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Fields]. cbn [task_fields]. cancel.
    apply (@TT_right mpred Nveric). }
  pose proof (owned_field_compatible _ _ _ _ _ _ _ Own) as Fit.
  destruct job as [| | | | |job ofs]; try solve [exfalso; exact (proj1 Fit)].
  eapply field_eval with (z := 0) (ch := Mptr); [member_layout Layout | exact Task | reflexivity |].
  eapply field_load; [exact Own | | reflexivity | reflexivity | apply JMeq_refl | destruct jid; contradiction || discriminate].
  rewrite field_compatible_field_address by exact Fit. reflexivity.
Qed.

Local Lemma eval_dash (ge : genv) te m dash :
  Genv.find_symbol ge (TraceCall.trace_rename ___stringlit_1) = Some dash ->
  @Clight.eval_expr ge empty_env te m
    (Ecast (Evar (TraceCall.trace_rename ___stringlit_1) (tarray tuchar 2)) (tptr tuchar)) (Vptr dash Ptrofs.zero).
Proof.
  intro Symbol. eapply eval_Ecast with (v1 := Vptr dash Ptrofs.zero); [|reflexivity].
  apply eval_Elvalue with (bf := Full) (loc := dash) (ofs := Ptrofs.zero).
  - now apply eval_Evar_global.
  - now apply deref_loc_reference.
Qed.

Definition at_trace_record_fields k te m :=
  State TraceCall.trace_locked_fn trace_record_body k empty_env te m.

Local Lemma trace_writes_record ge k te jm view b i F ab ao dash j pid ev result typ
    (old_actor old_id old_pid old_ev old_result old_kind old_na old_nb : val) na nb :
  trace_layout ge -> PTree.get _shared te = Some (Vptr b Ptrofs.zero) ->
  PTree.get _record te = Some (slot_ptr b i) -> PTree.get _actor te = Some (Vptr ab ao) ->
  PTree.get _task te = Some (task_param j) -> PTree.get _pid te = Some (Vint pid) ->
  PTree.get _event te = Some (vint ev) -> PTree.get _value te = Some (Vint result) ->
  PTree.get _type te = Some (vint (kind_code typ)) ->
  Genv.find_symbol ge (TraceCall.trace_rename ___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (data_at Tsh t_record (old_actor, (old_id, (old_pid, (old_ev, (old_result, (old_kind, (old_na, old_nb)))))))
    (slot_ptr b i) * occupancy_inputs b na nb (task_fields j * F))%logic (m_phi jm) ->
  exists after next regs,
    Smallstep.star (record_motion b i) ge (at_trace_record_fields k te (m_dry jm), Some view) E0
      (TraceRelease.at_trace_publish k regs (m_dry after), Some next) /\
    record_stores b i (Vptr ab ao) (record_id j (Vptr dash Ptrofs.zero)) (m_dry jm) (m_dry after) /\
    PTree.get _shared regs = PTree.get _shared te /\ PTree.get _index regs = PTree.get _index te /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = shared_block view /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (data_at Tsh t_record (record_fields (Vptr ab ao) (record_id j (Vptr dash Ptrofs.zero)) pid ev result (kind_byte ev typ) na nb)
      (slot_ptr b i) * occupancy_inputs b na nb (task_fields j * F))%logic (m_phi after).
Proof.
  intros Layout Shared Pointer Actor Task Pid Event Result ActorType Dash IdPtr Ev Na Nb Synced Own.
  unfold at_trace_record_fields. trace_seq.
  write_record_field Layout Synced Own ltac:(exact Pointer) _actor 0 Mptr (Vptr ab ao) (Vptr ab ao)
    ltac:(now apply eval_Etempvar) ltac:(let tag := fresh "stored_actor" in name_store tag).
  trace_skip. trace_seq. trace_seq.
  assert (Fields : (task_fields j * TT)%logic (m_phi memory_stored_actor)).
  { eapply WritevMemory.use_derives; [|exact Owned_stored_actor]. unfold occupancy_inputs.
    cancel. apply (@TT_right mpred Nveric). }
  destruct j as [[job jid bt] |].
  1: trace_step ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
      [exact (eval_task_test _ _ _ _ _ Task Fields) | reflexivity]).
  1: trace_seq.
  1: trace_set jid ltac:(apply (eval_task_id _ _ _ job jid bt _ Layout Task IdPtr Fields)).
  1: trace_skip.
  1: destruct jid as [| | | | |jb jo]; try contradiction.
  1: trace_set (Vptr jb jo) ltac:(eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | reflexivity]).
  2: trace_step ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
      [exact (eval_task_test _ _ _ _ _ Task Fields) | reflexivity]).
  2: trace_set (Vptr dash Ptrofs.zero) ltac:(now apply eval_dash).
  all: trace_skip.
  all: lazymatch goal with
  | |- exists _ _ _, Smallstep.star _ _ (State _ _ _ _ (PTree.set _t'4 ?id _) _, Some _) _ _ /\ _ =>
    write_record_field Layout Current_stored_actor Owned_stored_actor
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Pointer) _id 8 Mptr id id
      ltac:(apply eval_Etempvar, PTree.gss) ltac:(let tag := fresh "stored_id" in name_store tag)
  end.
  all: trace_skip.
  all: lazymatch goal with
  | |- exists _ _ _, Smallstep.star _ _ (State _ _ _ _ ?regs _, Some _) _ _ /\ _ =>
    let id := lazymatch regs with PTree.set _t'4 ?id _ => id end in
    destruct (trace_writes_values ge k regs memory_stored_id view_stored_id b i _ (Vptr ab ao) id pid ev result typ
      old_pid old_ev old_result old_kind old_na old_nb na nb Layout
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Shared)
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Pointer)
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Pid)
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Event)
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Result)
      ltac:(repeat (rewrite PTree.gso by discriminate); exact ActorType)
      Ev Na Nb Current_stored_id Owned_stored_id)
      as (after & next & out & Path & Stores & SharedOut & IndexOut & Current & Block & Size & Ghost & Owned);
    exists after, next, out; split; [exact Path |]; split; [exact Stores|];
    split; [rewrite SharedOut; temp_lookup |]; split; [rewrite IndexOut; temp_lookup |];
    repeat split; try eassumption; congruence
  end.
Qed.

Local Definition slot_expr := Ebinop Oadd
  (Efield (Ederef (Etempvar _shared (tptr t_shared)) t_shared) _trace (tarray t_record 548))
  (Etempvar _index tuint) (tptr t_record).

Local Lemma eval_slot_addr ge te m b i :
  trace_layout ge -> PTree.get _shared te = Some (Vptr b Ptrofs.zero) ->
  PTree.get _index te = Some (vint i) -> 0 <= i < trace_cap ->
  @Clight.eval_expr ge empty_env te m slot_expr (slot_ptr b i).
Proof.
  intros Layout Shared Index Space. pose proof (proj1 Layout) as Size.
  unfold slot_expr. eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.repr 792)) (v2 := vint i).
  - eapply eval_Elvalue with (bf := Full) (loc := b) (ofs := Ptrofs.repr 792).
    + apply (eval_member ge te m _shared _Shared _trace (tarray t_record 548) b Ptrofs.zero 792);
        [member_layout Layout | exact Shared].
    + now apply deref_loc_reference.
  - now apply eval_Etempvar.
  - change (Some (Vptr b (Ptrofs.add (Ptrofs.repr 792) (Ptrofs.mul
      (Ptrofs.repr (@Ctypes.sizeof ge t_record)) (Ptrofs.repr (Int.unsigned (Int.repr i)))))) = Some (slot_ptr b i)).
    rewrite Size, Int.unsigned_repr by (unfold trace_cap in Space; rep_lia).
    unfold slot_ptr, slot_offset. f_equal. f_equal. now rewrite ptrofs_mul_repr, ptrofs_add_repr.
Qed.

Local Lemma eval_kind_field ge te jm reg tag actor typ F ofs b
    (v : reptype (nested_field_type actor [StructField _type])) :
  actor = Tstruct tag noattr ->
  member_at ge tag _type ofs -> nested_field_type actor [StructField _type] = tint ->
  nested_field_offset actor [StructField _type] = ofs ->
  PTree.get reg te = Some b ->
  JMeq (vint (kind_code typ)) v ->
  (field_at Tsh actor [StructField _type] v b * F)%logic (m_phi jm) ->
  @Clight.eval_expr ge empty_env te (m_dry jm)
    (Efield (Ederef (Etempvar reg (tptr actor)) actor) _type tint) (vint (kind_code typ)).
Proof.
  intros -> Layout FieldType Offset Lookup Repr Own.
  pose proof (owned_field_compatible _ _ _ _ _ _ _ Own) as Fit.
  destruct b as [| | | | |b off]; try solve [exfalso; exact (proj1 Fit)].
  eapply field_eval with (z := ofs) (ch := Mint32); [exact Layout | exact Lookup | reflexivity |].
  eapply field_load; [exact Own | | rewrite FieldType; reflexivity | rewrite FieldType; reflexivity | | discriminate].
  - rewrite field_compatible_field_address, Offset by exact Fit. cbn [offset_val]. now rewrite Ptrofs.add_commut.
  - exact Repr.
Qed.

Local Lemma owned_slot_address jm b i F :
  (data_at_ Tsh t_record (record_address (Vptr b Ptrofs.zero) i) * F)%logic (m_phi jm) ->
  record_address (Vptr b Ptrofs.zero) i = slot_ptr b i.
Proof.
  intro Own. pose proof (owned_field_compatible jm t_record [] Tsh (default_val t_record) _ F Own) as Fit.
  unfold record_address in *.
  destruct (field_compatible_dec t_shared (slot_path i) (Vptr b Ptrofs.zero)) as [Compatible | Invalid].
  - rewrite field_compatible_field_address by exact Compatible.
    change (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr (slot_offset i))) = slot_ptr b i).
    now rewrite Ptrofs.add_commut, Ptrofs.add_zero.
  - exfalso. unfold field_address in Fit.
    destruct (field_compatible_dec t_shared (slot_path i) (Vptr b Ptrofs.zero)); [contradiction | exact (proj1 Fit)].
Qed.

Local Definition guard_temps run ev actor pid task code b i :=
  PTree.set _index (vint i) (PTree.set _t'1 (vint i)
    (TraceLockedEntry.captured_shared run ev actor pid task code b)).

Definition trace_record_inputs actor typ p j na nb F :=
  occupancy_inputs p na nb (task_fields j * (field_at Tsh t_actor [StructField _type]
    (vint (kind_code typ)) actor * F)).

(* The Clight capacity check actually falls through, and all eight writes
   reach the release site while retaining the input cells and frame. *)
Theorem linked_trace_guard_writes_record program k run ab ao b i dash j pid ev result typ na nb jm view F :
  let actor := Vptr ab ao in
  let ptr := Vptr b Ptrofs.zero in
  let record_id_value := record_id j (Vptr dash Ptrofs.zero) in
  ProgramLink.linked = Some program ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename ___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (uncommitted ptr i * trace_record_inputs actor typ b j na nb F)%logic (m_phi jm) ->
  exists after next regs,
    Smallstep.star (record_motion b i) (globalenv program)
      (TraceLockedEntry.at_trace_count_guard k run (vint ev) actor (Vint pid) (task_param j) (Vint result) b i (m_dry jm), Some view) E0
      (TraceRelease.at_trace_publish k regs (m_dry after), Some next) /\
    record_stores b i actor record_id_value (m_dry jm) (m_dry after) /\
    PTree.get _shared regs = Some ptr /\ PTree.get _index regs = Some (vint i) /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = shared_block view /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (record_slot ptr i actor record_id_value pid ev result (kind_byte ev (record_kind j typ)) na nb *
      trace_record_inputs actor typ b j na nb F)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Dash IdPtr Space Ev Na Nb Synced Own.
  pose proof linked_layout as Layout. rewrite Linked in Layout.
  set (regs := guard_temps run (vint ev) (Vptr ab ao) (Vint pid) (task_param j) (Vint result) b i).
  assert (Shared : PTree.get _shared regs = Some (Vptr b Ptrofs.zero)).
  { unfold regs, guard_temps, TraceLockedEntry.captured_shared. temp_lookup. }
  assert (Index : PTree.get _index regs = Some (vint i)).
  { unfold regs, guard_temps. temp_lookup. }
  assert (Task : PTree.get _task regs = Some (task_param j)).
  { unfold regs, guard_temps, TraceLockedEntry.captured_shared, TraceLockedEntry.locked_temps. temp_lookup. }
  unfold TraceLockedEntry.at_trace_count_guard. fold regs.
  trace_if_int (vint i) (vint 548) ltac:(
    change (Some (Val.of_bool (negb (Int.ltu (Int.repr i) (Int.repr 548)))) = Some Vfalse);
    unfold Int.ltu; rewrite !Int.unsigned_repr by (unfold trace_cap in Space; rep_lia);
    destruct (zlt i 548); [reflexivity | unfold trace_cap in Space; lia]) false.
  trace_skip. trace_seq. trace_seq.
  assert (Fields : (task_fields j * TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold trace_record_inputs, occupancy_inputs. cancel.
    apply (@TT_right mpred Nveric). }
  unfold trace_record_inputs in Own |- *.
  destruct j as [[job jid bt] |].
  1: trace_step ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
      [exact (eval_task_test _ _ _ _ _ Task Fields) | reflexivity]).
  2: trace_step ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
      [exact (eval_task_test _ _ _ _ _ Task Fields) | reflexivity]).
  all: trace_seq.
  1: trace_set (vint (kind_code bt)) ltac:(eapply eval_kind_field with (ofs := 8) (F := TT%logic);
    [reflexivity | member_layout Layout | reflexivity | reflexivity | exact Task | apply JMeq_refl |
     eapply WritevMemory.use_derives; [|exact Fields]; cbn [task_fields]; rewrite VST.msl.seplog.sepcon_assoc;
     apply VST.msl.seplog.sepcon_derives; [apply VST.msl.seplog.derives_refl | apply (@TT_right mpred Nveric)]]).
  2: trace_set (vint (kind_code typ)) ltac:(eapply eval_kind_field with (ofs := 4) (F := TT%logic);
    [reflexivity | member_layout Layout | reflexivity | reflexivity |
     unfold regs, guard_temps, TraceLockedEntry.captured_shared, TraceLockedEntry.locked_temps; temp_lookup |
     apply JMeq_refl | eapply WritevMemory.use_derives; [|exact Own]; unfold occupancy_inputs;
     cancel; apply (@TT_right mpred Nveric)]).
  all: trace_skip.
  1: trace_set (vint (kind_code bt)) ltac:(eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | reflexivity]).
  2: trace_set (vint (kind_code typ)) ltac:(eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | reflexivity]).
  all: trace_skip.
  1: trace_set (vint (kind_code bt)) ltac:(apply eval_Etempvar, PTree.gss).
  2: trace_set (vint (kind_code typ)) ltac:(apply eval_Etempvar, PTree.gss).
  all: trace_skip; trace_seq.
  all: trace_set (slot_ptr b i) ltac:(
    eapply (eval_slot_addr (globalenv program) _ (m_dry jm) b i Layout);
    [do 3 (rewrite PTree.gso by discriminate); exact Shared |
     do 3 (rewrite PTree.gso by discriminate); exact Index | exact Space]).
  all: trace_skip.
  all: unfold uncommitted in Own; destruct (zlt i trace_cap) as [Within | NotWithin]; [|lia].
  all: pose proof (owned_slot_address _ _ _ _ Own) as Slot.
  all: rewrite Slot in Own; unfold record_slot; rewrite Slot.
  all: lazymatch goal with
  | |- exists _ _ _, Smallstep.star _ _ (State _ _ _ _ ?cur _, Some _) _ _ /\ _ =>
    let j := lazymatch type of Task with context [task_param ?arg] => arg end in
    let role := lazymatch cur with context [PTree.set _type (vint (kind_code ?role)) _] => role end in
    let saved := ltac:(repeat (rewrite PTree.gso by discriminate); unfold regs, guard_temps,
      TraceLockedEntry.captured_shared, TraceLockedEntry.locked_temps; temp_lookup) in
    destruct (trace_writes_record (globalenv program) k cur jm view b i _ ab ao dash j pid ev result role
      Vundef Vundef Vundef Vundef Vundef Vundef Vundef Vundef na nb Layout
      ltac:(repeat (rewrite PTree.gso by discriminate); exact Shared) ltac:(apply PTree.gss)
      ltac:(saved) ltac:(saved) ltac:(saved) ltac:(saved) ltac:(saved)
      ltac:(rewrite PTree.gso by discriminate; apply PTree.gss) Dash IdPtr Ev Na Nb Synced Own)
      as (after & next & out & Path & Stores & SharedOut & IndexOut & Current & Block & Size & Ghost & Owned);
    cbv beta iota zeta delta [at_trace_record_fields trace_record_body seq_tail fn_body
      TraceCall.trace_locked_fn ProgramLink.rename_func ProgramLink.rename_stmt] in Path;
    exists after, next, out; split; [exact Path |]; split; [exact Stores|];
    split; [rewrite SharedOut; repeat (rewrite PTree.gso by discriminate); exact Shared |];
    split; [refine (eq_trans IndexOut _); do 4 (rewrite PTree.gso by discriminate); exact Index |];
    repeat split; assumption
  end.
Qed.

Theorem scheduled_trace_guard_reaches_release program w now sleeps out self p k run ab ao b i dash j
    pid ev result typ na nb jm view F :
  let actor := Vptr ab ao in
  let ptr := Vptr b Ptrofs.zero in
  let record_id_value := record_id j (Vptr dash Ptrofs.zero) in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (TraceLockedEntry.at_trace_count_guard k run (vint ev) actor (Vint pid)
    (task_param j) (Vint result) b i (m_dry jm)) ->
  mapping w = Some view ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename ___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (uncommitted ptr i * trace_record_inputs actor typ b j na nb F)%logic (m_phi jm) ->
  exists after next regs,
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life (replace_mapping w next) self p
        (Running (TraceRelease.at_trace_store k regs b i (m_dry after)))) now sleeps) out) /\
    import_shared (Some next) (m_dry after) = Some (m_dry after) /\
    shared_block next = shared_block view /\ length (shared_bytes next) = length (shared_bytes view) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    (record_slot ptr i actor record_id_value pid ev result (kind_byte ev (record_kind j typ)) na nb *
      trace_record_inputs actor typ b j na nb F)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Dash IdPtr Space Ev Na Nb Synced Own.
  destruct (linked_trace_guard_writes_record program k run ab ao b i dash j pid ev result typ na nb jm view F
    Linked Dash IdPtr Space Ev Na Nb Synced Own)
    as (after & next & regs & Fill & _ & Shared & Index & Current & Block & Size & Ghost & Updated).
  pose proof (TraceRelease.linked_trace_publish_calls_release program k regs b i (m_dry after)
    Linked Shared Index Space) as Call.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Call Current) as CallView.
  pose proof (Smallstep.star_trans (motion_steps _ _ _ _ _ Fill) CallView eq_refl) as Path.
  pose proof (ordinary_view_path_schedules _ self _ _ Path w p Found At Mapped) as Scheduled.
  exists after, next, regs. split; [|repeat split; assumption].
  eapply ProcessLinuxFile.ordinary_c_steps_schedule_with_file; [exact Linked | exact Idle | exact Scheduled].
Qed.

Local Lemma trace_release_enabled program w now sleeps out self p k te b i jm view F :
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (TraceRelease.at_trace_store k te b i (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count (Vptr b Ptrofs.zero) i * F)%logic (m_phi jm) ->
  exists after, ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self CStep)) after.
Proof.
  intros Linked Idle Found At Mapped Current Owned.
  pose proof (TraceAtomic.owned_count_scalar _ _ _ _ Owned) as Count.
  destruct (ScalarStore.scalar_store jm tuint Mint32 (vint i) (vint (i+1)) (Vptr b TraceAtomic.trace_count_offset) F
    (vint i) (vint (i+1)) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I
    (scalar_round_trip Mint32 (vint (i+1)) eq_refl) Count) as (after & Store & Ghost & Updated).
  cbn [Mem.storev] in Store.
  destruct (SharedStoreView.scalar_store_synchronizes_view view (m_dry jm) (m_dry jm) (m_dry after) Mint32 b
    (Ptrofs.unsigned TraceAtomic.trace_count_offset) (vint (i+1)) Current Store) as (next & Export & Confirm).
  eexists. apply ScheduledTimed. apply ScheduleOrdinary; [exact Idle |].
  apply ProcessLinuxFile.stock_fragment_is_linux_fragment. exists program. split; [exact Linked |].
  eapply Scheduled with (p := p) (original := TraceRelease.at_trace_store k te b i (m_dry jm)) (synchronized := m_dry jm).
  - exact Found.
  - exact At.
  - cbn [TraceRelease.at_trace_store TraceAtomic.trace_release_call syscall state_mem]. now rewrite Mapped.
  - cbn [TraceRelease.at_trace_store TraceAtomic.trace_release_call syscall with_mem].
    apply ReduceReleaseStore. exact Store.
  - exact (eq_ind_r (fun region => export_shared region (m_dry after) = Some (Some next)) Export Mapped).
Qed.

Theorem scheduled_trace_guard_publishes program w now sleeps out self p k run ab ao b i dash j
    pid ev result typ na nb jm view F :
  let actor := Vptr ab ao in
  let ptr := Vptr b Ptrofs.zero in
  let record_id_value := record_id j (Vptr dash Ptrofs.zero) in
  let offset := 792 + i * sizeof t_record in
  let inputs := trace_record_inputs actor typ b j na nb F in
  let slot := record_slot ptr i actor record_id_value pid ev result (kind_byte ev (record_kind j typ)) na nb in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p ->
  life p = Running (TraceLockedEntry.at_trace_count_guard k run (vint ev) actor (Vint pid)
    (task_param j) (Vint result) b i (m_dry jm)) ->
  mapping w = Some view -> shared_block view = b ->
  offset + sizeof t_record <= Z.of_nat (length (shared_bytes view)) ->
  Genv.find_symbol (globalenv program) (TraceCall.trace_rename ___stringlit_1) = Some dash ->
  (match j with Some x => isptr (id_ptr x) | None => True end) ->
  0 <= i < trace_cap -> 0 <= ev <= 5 -> 0 <= na <= 32 -> 0 <= nb <= 32 ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  (trace_count ptr i * (uncommitted ptr i * inputs))%logic (m_phi jm) ->
  exists final new_view,
    ProcessLinuxFile.linux_file_c_steps self (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life (replace_mapping w new_view) self p
        (Running (Returnstate (vint 0) (call_cont k) (m_dry final)))) now sleeps) out) /\
    import_shared (Some new_view) (m_dry final) = Some (m_dry final) /\
    shared_block new_view = b /\ length (shared_bytes new_view) = length (shared_bytes view) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    (trace_count ptr (i+1) * (slot * inputs))%logic (m_phi final) /\
    forall reader synced,
      import_shared (Some new_view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (i+1)) /\
      Mem.loadbytes synced b offset (sizeof t_record) = Mem.loadbytes (m_dry final) b offset (sizeof t_record).
Proof.
  cbn zeta. intros Linked Idle Found At Mapped Block Fit Dash IdPtr Space Ev Na Nb Synced Owned.
  assert (WriteOwn : (uncommitted (Vptr b Ptrofs.zero) i * trace_record_inputs (Vptr ab ao) typ b j na nb
    (trace_count (Vptr b Ptrofs.zero) i * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold trace_record_inputs, occupancy_inputs. cancel. }
  destruct (scheduled_trace_guard_reaches_release program w now sleeps out self p k run ab ao b i dash j
    pid ev result typ na nb jm view _ Linked Idle Found At Mapped Dash IdPtr Space Ev Na Nb Synced WriteOwn)
    as (after & next & regs & Fill & Current & SameBlock & Size & Ghost & Updated).
  set (ptr := Vptr b Ptrofs.zero) in *.
  set (slot := record_slot ptr i (Vptr ab ao) (record_id j (Vptr dash Ptrofs.zero)) pid ev result
    (kind_byte ev (record_kind j typ)) na nb) in *.
  set (inputs := trace_record_inputs (Vptr ab ao) typ b j na nb F) in *.
  assert (ReleaseOwn : (trace_count ptr i * (slot * inputs))%logic (m_phi after)).
  { eapply WritevMemory.use_derives; [|exact Updated]. unfold inputs, trace_record_inputs, occupancy_inputs. cancel. }
  set (at_call := TraceRelease.at_trace_store k regs b i (m_dry after)).
  set (call_host := update_life (replace_mapping w next) self p (Running at_call)).
  set (proc := process (parent_pid p) (errno_cell p) (Running at_call)).
  assert (Here : PTree.get self (processes call_host) = Some proc) by apply PTree.gss.
  destruct (trace_release_enabled program call_host now sleeps out self proc k regs b i after next _
    Linked Idle Here eq_refl eq_refl Current ReleaseOwn) as (reply & Step).
  assert (NextBlock : shared_block next = b) by congruence.
  assert (NextFit : 792 + i * sizeof t_record + sizeof t_record <= Z.of_nat (length (shared_bytes next))) by now rewrite Size.
  destruct (TraceRelease.scheduled_trace_publish_returns program call_host now sleeps out self proc k regs b
    (m_dry after) after next i (Vptr ab ao) (record_id j (Vptr dash Ptrofs.zero)) pid ev result
    (kind_byte ev (record_kind j typ)) na nb inputs reply Linked Idle Here eq_refl eq_refl NextBlock NextFit Space Current ReleaseOwn Step)
    as (final & new_view & Return & Imported & PublishedBlock & PublishedSize & PublishedGhost & FinalOwn & Visible).
  unfold call_host, replace_mapping, update_life, replace_processes, proc in Return. cbn in Return.
  rewrite PTree.set2 in Return.
  exists final, new_view. split.
  - apply Operators_Properties.clos_rt_rt1n. eapply rt_trans.
    + apply Operators_Properties.clos_rt1n_rt. exact Fill.
    + apply Operators_Properties.clos_rt1n_rt.
      eapply Relation_Operators.rt1n_trans with (y := reply); [exact Step | exact Return].
  - split; [exact Imported |]. split; [exact PublishedBlock |].
    split; [now rewrite PublishedSize, Size |]. split; [now rewrite PublishedGhost, Ghost |].
    exact (conj FinalOwn Visible).
Qed.
