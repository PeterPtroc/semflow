From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessReadOnly ProcessSleep ProcessWritev TraceClight TraceWriteHeaderEntry TraceWriteHeaderFinish.
From SemFlow Require ClightLocal MainCleanupTrace MainTraceInit ProcessLinuxFile ProcessSequential ProgramLink ScalarStore TraceAtomic TraceLockedEntry
  TraceRecordProof TraceWriteHeaderCall.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Transparent mpred Nveric Sveric.

Local Definition after_count := match TraceWriteHeaderCall.after_header_check with Ssequence _ tail => tail | _ => Sskip end.
Local Definition rows_loop := match after_count with Ssequence (Ssequence _ loop) _ => loop | _ => Sskip end.
Local Definition rows_tail := match after_count with Ssequence _ tail => tail | _ => Sskip end.
Definition trace_rows_regs b fd count index :=
  PTree.set _index (TraceRecordProof.vint index) (PTree.set _count (TraceRecordProof.vint count)
    (PTree.set _t'2 (TraceRecordProof.vint count)
      (PTree.set _t'1 (Vint Int.zero) (trace_write_regs (Vptr b Ptrofs.zero) fd)))).
Definition at_trace_rows_loop caller b fd head text parts count index m :=
  State MainCleanupTrace.trace_write_func rows_loop (Kseq rows_tail caller) (trace_write_env head text parts)
    (trace_rows_regs b fd count index) m.

Local Lemma eval_rows_count_ptr program ve regs m b :
  ProgramLink.linked = Some program -> regs ! _shared = Some (Vptr b Ptrofs.zero) ->
  @Clight.eval_expr (globalenv program) ve regs m (Eaddrof TraceLockedEntry.count_lhs (tptr tuint))
    (Vptr b TraceAtomic.trace_count_offset).
Proof.
  intros Linked Shared. pose proof MainTraceInit.linked_trace_count_offset as Layout. rewrite Linked in Layout.
  change (match PTree.get _Shared (prog_comp_env program) with
    | Some co => Ctypes.field_offset (prog_comp_env program) _trace_count (co_members co) = Errors.OK (788, Full)
    | None => False end) in Layout.
  destruct (PTree.get _Shared (prog_comp_env program)) as [co |] eqn:Composite; [|contradiction].
  apply eval_Eaddrof. unfold TraceLockedEntry.count_lhs.
  change TraceAtomic.trace_count_offset with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 788)).
  eapply eval_Efield_struct with (ofs := Ptrofs.zero) (delta := 788) (co := co);
    [|reflexivity | exact Composite | exact Layout].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
  - now apply eval_Ederef, eval_Etempvar.
  - apply deref_loc_copy. reflexivity.
Qed.

Local Ltac readonly rule := eapply Relation_Operators.rt1n_trans; [split; [|rule]; reflexivity |].
Local Ltac ordinary rule := readonly ltac:(apply ReduceC; [exact I | rule]).
Local Ltac seq := ordinary ltac:(apply ClightLocal.step_seq).
Local Ltac skip := ordinary ltac:(apply ClightLocal.step_skip_seq).

Theorem linked_trace_write_acquires_loaded_count program w pid p caller m b fd head text parts count :
  ProgramLink.linked = Some program ->
  Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint count) ->
  readonly_c_steps (globalenv program) pid p w
    (at_trace_rows caller (Vptr b Ptrofs.zero) fd head text parts m)
    (at_trace_rows_loop caller b fd head text parts count 0 m).
Proof.
  intros Linked Value.
  pose proof TraceLockedEntry.linked_load_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Position & Function).
  unfold at_trace_rows. do 2 seq.
  ordinary ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := TraceLockedEntry.acquire_types) (tyres := tuint) (cconv := cc_default);
    [reflexivity
    | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | eapply eval_Econs with (v1 := Vptr b TraceAtomic.trace_count_offset);
      [apply eval_rows_count_ptr; [exact Linked | unfold trace_write_regs; do 2 (rewrite PTree.gso by discriminate); apply PTree.gss]
      | reflexivity | eapply eval_Econs with (v1 := int_arg 2); [constructor | reflexivity | constructor]]
    | exact Function | reflexivity]).
  readonly ltac:(apply ReduceAcquireLoad; exact Value).
  ordinary ltac:(apply ClightLocal.step_returnstate). skip.
  ordinary ltac:(eapply ClightLocal.step_set with (v := TraceRecordProof.vint count); apply eval_Etempvar, PTree.gss). skip.
  do 2 seq.
  ordinary ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); constructor). skip.
  apply Relation_Operators.rt1n_refl.
Qed.

Theorem linked_trace_write_acquires_count program w pid p caller jm b fd head text parts count F :
  ProgramLink.linked = Some program ->
  app_pred (TraceRecordProof.trace_count (Vptr b Ptrofs.zero) count * F)%logic (m_phi jm) ->
  readonly_c_steps (globalenv program) pid p w
    (at_trace_rows caller (Vptr b Ptrofs.zero) fd head text parts (m_dry jm))
    (at_trace_rows_loop caller b fd head text parts count 0 (m_dry jm)).
Proof.
  intros Linked Owned.
  pose proof (ScalarStore.load_owned_scalar jm tuint Mint32 (Vptr b TraceAtomic.trace_count_offset)
    (TraceRecordProof.vint count) F (TraceRecordProof.vint count) eq_refl eq_refl eq_refl
    (JMeq_refl _) ltac:(discriminate) (TraceAtomic.owned_count_scalar _ _ _ _ Owned)) as Value.
  apply linked_trace_write_acquires_loaded_count; [exact Linked|exact Value].
Qed.

Theorem scheduled_trace_write_acquires_count program w now sleeps out pid p caller jm view b fd head text parts count F :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (at_trace_rows caller (Vptr b Ptrofs.zero) fd head text parts (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (TraceRecordProof.trace_count (Vptr b Ptrofs.zero) count * F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life w pid p (Running (at_trace_rows_loop caller b fd head text parts count 0 (m_dry jm)))) now sleeps) out).
Proof.
  intros Linked Idle Found At Mapped Current Owned.
  pose proof (linked_trace_write_acquires_count program w pid p caller jm b fd head text parts count F Linked Owned) as Path.
  pose proof (readonly_c_path_schedules _ _ _ _ _ _ Path w p (Some view) eq_refl Found At Mapped Current) as Schedule.
  apply (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program); [exact Linked | exact Idle |].
  unfold ProcessSequential.install_view in Schedule. destruct w. cbn in Mapped. now subst.
Qed.
