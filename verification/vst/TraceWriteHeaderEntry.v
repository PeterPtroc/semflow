From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_ops semax_call compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import TraceClight TraceWriteAll ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ConfigWords MainCleanupTrace Observation ProcessStackView ProgramLink TraceCall WritevMemory.
Import JuicyMemOps.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Open Scope logic.
Local Transparent mpred Nveric Sveric.

Definition csv_header_bytes := (ConfigWords.bytes Observation.csv_header ++ [Byte.repr 10])%list.

Theorem generated_trace_header_matches_csv :
  gvar_init v_header = map (fun b => Init_int8 (Int.repr (Byte.unsigned b))) (csv_header_bytes ++ [Byte.zero]) /\
  Zlength csv_header_bytes = 40.
Proof. vm_compute. split; reflexivity. Qed.

Definition trace_text_type := tarray (Tstruct __1595 noattr) 32.
Definition trace_parts_type := tarray t_iovec 96.
Definition trace_write_env head text parts := PTree.set _parts (parts, trace_parts_type)
  (PTree.set _text (text, trace_text_type) (PTree.set _head (head, t_iovec) empty_env)).
Definition trace_write_regs shared fd := PTree.set _fd (Vint fd)
  (PTree.set _shared shared (create_undef_temps (fn_temps MainCleanupTrace.trace_write_func))).
Definition trace_write_entry caller shared fd m :=
  Callstate (Ctypes.Internal MainCleanupTrace.trace_write_func) [shared; Vint fd] caller m.
Definition trace_write_body caller shared fd head text parts stmt m :=
  State MainCleanupTrace.trace_write_func stmt caller (trace_write_env head text parts) (trace_write_regs shared fd) m.
Definition trace_head_at head := data_at_ Tsh t_iovec (Vptr head Ptrofs.zero).
Definition trace_rows_at text parts :=
  (data_at_ Tsh trace_text_type (Vptr text Ptrofs.zero) * data_at_ Tsh trace_parts_type (Vptr parts Ptrofs.zero))%logic.

Local Lemma linked_header_stack_layout :
  match ProgramLink.linked with Some program =>
    (@Ctypes.sizeof (globalenv program) t_iovec = 16 /\ @Ctypes.sizeof (globalenv program) trace_text_type = 4608 /\
     @Ctypes.sizeof (globalenv program) trace_parts_type = 1536)
  | None => False end.
Proof. vm_compute. repeat split. Qed.

Local Ltac stack_compatible :=
  unfold field_compatible, size_compatible, align_compatible;
  repeat split; try reflexivity; try exact I;
  try (apply la_env_cs_sound; reflexivity);
  vm_compute; congruence.

Local Ltac own_stack_alloc allocated frame :=
  rewrite <- memory_block_data_at_ by stack_compatible;
  eapply juicy_mem_alloc_block; [exact allocated | exact frame | vm_compute; split; congruence].

Definition rows_fresh old new head text parts :=
  text <> parts /\ head <> text /\ head <> parts /\
  Mem.valid_block new text /\ Mem.valid_block new parts /\
  (forall a, Mem.valid_block old a -> a <> text /\ a <> parts).

Theorem linked_trace_write_allocates_header_and_rows program caller shared fd jm view F :
  ProgramLink.linked = Some program -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists head text parts after,
    Smallstep.star ordinary_view_step (globalenv program)
      (trace_write_entry caller shared fd (m_dry jm), Some view) E0
      (trace_write_body caller shared fd head text parts (fn_body MainCleanupTrace.trace_write_func) (m_dry after), Some view) /\
    Mem.unchanged_on (fun _ _ => True) (m_dry jm) (m_dry after) /\
    rows_fresh (m_dry jm) (m_dry after) head text parts /\
    ~ Mem.valid_block (m_dry jm) head /\
    head <> shared_block view /\ text <> shared_block view /\ parts <> shared_block view /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    ghost_of (m_phi after) = ghost_of (m_phi jm) /\
    app_pred (trace_head_at head * (trace_rows_at text parts * F))%logic (m_phi after).
Proof.
  intros Linked Valid Current Frame.
  pose proof linked_header_stack_layout as Layout. rewrite Linked in Layout. destruct Layout as (LH & LT & LP).
  destruct (juicy_mem_alloc jm 0 16) as (first & head) eqn:Head.
  destruct (juicy_mem_alloc first 0 4608) as (second & text) eqn:Text.
  destruct (juicy_mem_alloc second 0 1536) as (after & parts) eqn:Parts.
  assert (Juicy : alloc_juicy_variables (globalenv program) empty_env jm (fn_vars MainCleanupTrace.trace_write_func) =
    (trace_write_env head text parts, after)).
  { change (alloc_juicy_variables (globalenv program) empty_env jm
      [(_head, t_iovec); (_text, trace_text_type); (_parts, trace_parts_type)] = (trace_write_env head text parts, after)).
    cbn [alloc_juicy_variables]. now rewrite LH, LT, LP, Head, Text, Parts. }
  pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
  assert (Entry : function_entry2 (globalenv program) MainCleanupTrace.trace_write_func [shared; Vint fd] (m_dry jm)
    (trace_write_env head text parts) (trace_write_regs shared fd) (m_dry after)).
  { apply function_entry2_intro; try exact Dry; try reflexivity.
    - vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    - vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    - vm_compute. intros x y FromVar FromParam Same. subst y. intuition congruence. }
  pose proof (ProcessStackView.stack_allocation_preserves_view _ _ _ _ _ _ _ Dry Valid Current) as Synced.
  pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Head)) as AllocHead.
  pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Text)) as AllocText.
  pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Parts)) as AllocParts.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocHead _ Valid) as Still.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocText _ Still) as Also.
  exists head, text, parts, after. split.
  { apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | |].
    - exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Entry).
    - exact (shared_snapshot_round_trip _ _ _ Synced). }
  split.
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact AllocHead|].
    eapply Mem.unchanged_on_trans; eapply Mem.alloc_unchanged_on; [exact AllocText|exact AllocParts]. }
  split.
  { pose proof (Mem.valid_new_block _ _ _ _ _ AllocHead) as H.
    pose proof (Mem.valid_new_block _ _ _ _ _ AllocText) as T.
    assert (X : forall a, Mem.valid_block (m_dry first) a -> a <> text).
    { intros a A ->. exact (Mem.fresh_block_alloc _ _ _ _ _ AllocText A). }
    assert (Y : forall a, Mem.valid_block (m_dry second) a -> a <> parts).
    { intros a A ->. exact (Mem.fresh_block_alloc _ _ _ _ _ AllocParts A). }
    split; [exact (Y _ T)|]. split; [exact (X _ H)|].
    split; [exact (Y _ (Mem.valid_block_alloc _ _ _ _ _ AllocText _ H))|].
    split; [exact (Mem.valid_block_alloc _ _ _ _ _ AllocParts _ T)|].
    split; [exact (Mem.valid_new_block _ _ _ _ _ AllocParts)|].
    intros a A. pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocHead _ A) as B.
    exact (conj (X _ B) (Y _ (Mem.valid_block_alloc _ _ _ _ _ AllocText _ B))). }
  split; [exact (Mem.fresh_block_alloc _ _ _ _ _ AllocHead)|].
  split; [intro Same; rewrite Same in AllocHead; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocHead Valid) |].
  split; [intro Same; rewrite Same in AllocText; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocText Still) |].
  split; [intro Same; rewrite Same in AllocParts; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocParts Also) |].
  split; [exact Synced |]. split.
  { pose proof (alloc_juicy_variables_ghost (fn_vars MainCleanupTrace.trace_write_func) (globalenv program) empty_env jm) as Ghost.
    now rewrite Juicy in Ghost. }
  assert (First : app_pred (F * trace_head_at head)%logic (m_phi first)).
  { unfold trace_head_at. own_stack_alloc Head Frame. }
  assert (Second : app_pred ((F * trace_head_at head) * data_at_ Tsh trace_text_type (Vptr text Ptrofs.zero))%logic (m_phi second)).
  { own_stack_alloc Text First. }
  assert (All : app_pred (((F * trace_head_at head) * data_at_ Tsh trace_text_type (Vptr text Ptrofs.zero)) *
    data_at_ Tsh trace_parts_type (Vptr parts Ptrofs.zero))%logic (m_phi after)).
  { rewrite <- (memory_block_data_at_ Tsh trace_parts_type (Vptr parts Ptrofs.zero)) by stack_compatible.
    eapply juicy_mem_alloc_block; [exact Parts | exact Second | vm_compute; split; congruence]. }
  eapply WritevMemory.use_derives; [|exact All]. unfold trace_rows_at. cancel.
Qed.
