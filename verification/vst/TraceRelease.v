From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev TraceClight TraceRecordProof.
From SemFlow Require ClightLocal IpcMutexComposition ProcessLinuxFile ProcessPublication ProgramLink TraceAtomic TraceCall TraceLockedEntry.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope logic.

Local Definition release_types := [tptr tvoid; tuint; tint].
Local Definition release_sig := mksignature [AST.Xptr; AST.Xint; AST.Xint] AST.Xvoid cc_default.
Local Definition release_external : Clight.fundef :=
  External (EF_external "__atomic_store_4"%string release_sig) release_types tvoid cc_default.
Local Definition finish_record := Sreturn (Some (Econst_int Int.zero tint)).
Local Fixpoint last_sequence s := match s with
  | Ssequence _ (Ssequence _ _ as tail) => last_sequence tail
  | _ => s end.
Definition at_trace_publish k te m :=
  State TraceCall.trace_locked_fn (last_sequence (fn_body TraceCall.trace_locked_fn)) k empty_env te m.
Definition release_cont k te :=
  Kcall None TraceCall.trace_locked_fn empty_env te (Kseq finish_record k).
Definition at_trace_store k te b i m :=
  TraceAtomic.trace_release_call release_sig release_types tvoid cc_default b (i + 1) (release_cont k te) m.

Local Lemma linked_release_symbol :
  match ProgramLink.linked with Some program => exists block,
    Genv.find_symbol (globalenv program) ___atomic_store_4 = Some block /\
    Genv.find_funct_ptr (globalenv program) block = Some release_external
  | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Ltac control next := eapply Relation_Operators.rt1n_trans; [split; [next | reflexivity] |].

(* The actual last call takes the address of the shared count field and
   passes _index + 1 to the release intrinsic. *)
Theorem linked_trace_publish_calls_release program k te b i m :
  ProgramLink.linked = Some program -> te ! _shared = Some (Vptr b Ptrofs.zero) -> te ! _index = Some (vint i) ->
  0 <= i < trace_cap ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) (at_trace_publish k te m) (at_trace_store k te b i m).
Proof.
  intros Linked Shared Index Bounds. pose proof linked_release_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Position & Function).
  unfold at_trace_publish. control ltac:(apply ClightLocal.step_seq).
  unfold at_trace_store, release_cont, TraceAtomic.trace_release_call, syscall.
  eapply Relation_Operators.rt1n_trans; [|apply Relation_Operators.rt1n_refl].
  split; [|reflexivity].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := release_types) (tyres := tvoid) (cconv := cc_default).
  - reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full).
    + now apply eval_Evar_global.
    + now apply deref_loc_reference.
  - eapply eval_Econs with (v1 := Vptr b TraceAtomic.trace_count_offset).
    + now apply TraceLockedEntry.eval_count_ptr.
    + reflexivity.
    + eapply eval_Econs with (v1 := vint (i + 1)).
      * eapply eval_Ebinop with (v1 := vint i) (v2 := Vint Int.one).
        -- now apply eval_Etempvar.
        -- apply eval_Econst_int.
        -- change (Some (Vint (Int.add (Int.repr i) Int.one)) = Some (vint (i + 1))).
           rewrite Int.add_unsigned, Int.unsigned_repr by (unfold trace_cap in Bounds; rep_lia).
           reflexivity.
      * reflexivity.
      * eapply eval_Econs with (v1 := int_arg 3).
        -- apply eval_Econst_int.
        -- reflexivity.
        -- constructor.
  - exact Function.
  - reflexivity.
Qed.

Local Lemma trace_release_reply_returns ge k te m :
  ProcessLinuxFile.unchanged_c_steps ge (Returnstate Vundef (release_cont k te) m)
    (Returnstate (vint 0) (call_cont k) m).
Proof.
  unfold release_cont, finish_record.
  control ltac:(apply ClightLocal.step_returnstate).
  control ltac:(apply ClightLocal.step_skip_seq).
  control ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.zero); [constructor | reflexivity | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

(* Consume the actual release reply. A later importer sees the new count
   and the same record bytes as the writer, given the slot is in the view. *)
Theorem scheduled_trace_publish_returns program w now sleeps out self p k te b archived jm view i
    actor id pid ev result kind na nb F after :
  let ptr := Vptr b Ptrofs.zero in
  let slot := record_slot ptr i actor id pid ev result kind na nb in
  let offset := 792 + i * sizeof t_record in
  ProgramLink.linked = Some program -> PTree.get self sleeps = None ->
  PTree.get self (processes w) = Some p -> life p = Running (at_trace_store k te b i archived) ->
  mapping w = Some view -> shared_block view = b ->
  offset + sizeof t_record <= Z.of_nat (List.length (shared_bytes view)) ->
  0 <= i < trace_cap -> import_shared (Some view) archived = Some (m_dry jm) ->
  app_pred (trace_count ptr i * (slot * F))%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction self CStep)) after ->
  exists final new_view,
    ProcessLinuxFile.linux_file_c_steps self after
      (file_host (timed_host (update_life (replace_mapping w new_view) self p
        (Running (Returnstate (vint 0) (call_cont k) (m_dry final)))) now sleeps) out) /\
    import_shared (Some new_view) (m_dry final) = Some (m_dry final) /\
    shared_block new_view = b /\ List.length (shared_bytes new_view) = List.length (shared_bytes view) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (trace_count ptr (i + 1) * (slot * F))%logic (m_phi final) /\
    forall reader synced,
      import_shared (Some new_view) reader = Some synced ->
      Mem.load Mint32 synced b 788 = Some (vint (i + 1)) /\
      Mem.loadbytes synced b offset (sizeof t_record) = Mem.loadbytes (m_dry final) b offset (sizeof t_record).
Proof.
  cbn zeta. intros Linked Idle Found At Map Block Bounds Index Import Own Step.
  assert (RecordSize : sizeof t_record = 32) by reflexivity.
  assert (CountInView : 792 <= Z.of_nat (List.length (shared_bytes view))) by (rewrite RecordSize in Bounds; lia).
  destruct (TraceAtomic.scheduled_trace_count_publish w now sleeps out self p release_sig release_types tvoid cc_default b
    (release_cont k te) archived jm view i actor id pid ev result kind na nb F after Found At Map Block CountInView Index Import Own Step)
    as (final & new_view & -> & Current & Mapped & Size & Ghost & Updated & CountVisible).
  set (base := replace_mapping w new_view).
  set (from := Returnstate Vundef (release_cont k te) (m_dry final)).
  set (proc := process (parent_pid p) (errno_cell p) (Running from)).
  pose proof (trace_release_reply_returns (globalenv program) k te (m_dry final)) as Reply.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Reply Current) as ViewPath.
  pose proof (IpcMutexComposition.schedule_in_view program self (update_life base self p (Running from)) proc _ _ new_view
    now sleeps out Linked Idle (PTree.gss _ _ _) eq_refl eq_refl ViewPath) as Path.
  unfold proc, update_life, replace_processes in Path. cbn in Path. rewrite PTree.set2 in Path.
  exists final, new_view. split; [exact Path |]. split; [exact Current |].
  split; [exact Mapped |]. split; [exact Size |]. split; [exact Ghost |]. split; [exact Updated |].
  intros reader synced Synced. split; [exact (CountVisible reader synced Synced) |].
  pose proof (imported_view_is_current _ _ _ Current) as OnWriter.
  pose proof (imported_view_is_current _ _ _ Synced) as OnReader.
  rewrite Mapped, Size in OnWriter, OnReader.
  eapply ProcessPublication.same_mapped_subrange; [exact OnReader | exact OnWriter | | | exact Bounds]; rewrite RecordSize; lia.
Qed.
