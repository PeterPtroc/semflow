From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_ops semax_call compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import ProcessCore ProcessSequential TraceClight TraceRowsCall TraceWriteAll.
From SemFlow Require ClightLocal ProcessStackView ProgramLink TraceWriteHeaderEntry WritevMemory.
Import JuicyMemOps.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition format_env prefix id suffix := PTree.set ___compound__2 (suffix, t_iovec)
  (PTree.set ___compound__1 (id, t_iovec) (PTree.set ___compound (prefix, t_iovec) empty_env)).
Definition format_regs record seq text parts := PTree.set _parts parts
  (PTree.set _text text (PTree.set _seq seq (PTree.set _record record
    (create_undef_temps (fn_temps TraceRowsCall.format_fn))))).
Definition format_entry caller record seq text parts m :=
  Callstate (Ctypes.Internal TraceRowsCall.format_fn) [record; seq; text; parts] caller m.
Definition format_body caller record seq text parts prefix id suffix stmt m :=
  State TraceRowsCall.format_fn stmt caller (format_env prefix id suffix) (format_regs record seq text parts) m.
Definition format_compounds prefix id suffix := (data_at_ Tsh t_iovec (Vptr prefix Ptrofs.zero) *
  (data_at_ Tsh t_iovec (Vptr id Ptrofs.zero) * data_at_ Tsh t_iovec (Vptr suffix Ptrofs.zero)))%logic.

Local Lemma alloc_iovec jm after block F :
  juicy_mem_alloc jm 0 16 = (after, block) -> app_pred F (m_phi jm) ->
  app_pred (F * data_at_ Tsh t_iovec (Vptr block Ptrofs.zero))%logic (m_phi after).
Proof.
  intros Allocated Frame.
  rewrite <- memory_block_data_at_.
  - eapply juicy_mem_alloc_block; [exact Allocated | exact Frame | vm_compute; split; congruence].
  - unfold field_compatible, size_compatible, align_compatible.
    repeat split; try reflexivity; try exact I;
      try (apply la_env_cs_sound; reflexivity); vm_compute; congruence.
Qed.

Theorem linked_format_row_allocates_compounds program caller record seq text parts jm view F :
  ProgramLink.linked = Some program -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists prefix id suffix final,
    Smallstep.star ordinary_view_step (globalenv program)
      (format_entry caller record seq text parts (m_dry jm), Some view) E0
      (format_body caller record seq text parts prefix id suffix
        (fn_body TraceRowsCall.format_fn) (m_dry final), Some view) /\
    Mem.unchanged_on (fun _ _ => True) (m_dry jm) (m_dry final) /\
    (forall a, Mem.valid_block (m_dry jm) a -> a <> prefix /\ a <> id /\ a <> suffix) /\
    prefix <> shared_block view /\ id <> shared_block view /\ suffix <> shared_block view /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (format_compounds prefix id suffix * F)%logic (m_phi final).
Proof.
  intros Linked Valid Current Frame.
  pose proof TraceWriteHeaderEntry.linked_header_stack_layout as Layout. rewrite Linked in Layout.
  destruct Layout as (Size & _).
  destruct (juicy_mem_alloc jm 0 16) as (first & prefix) eqn:Prefix.
  destruct (juicy_mem_alloc first 0 16) as (second & id) eqn:Id.
  destruct (juicy_mem_alloc second 0 16) as (final & suffix) eqn:Suffix.
  assert (Juicy : alloc_juicy_variables (globalenv program) empty_env jm (fn_vars TraceRowsCall.format_fn) =
    (format_env prefix id suffix, final)).
  { change (alloc_juicy_variables (globalenv program) empty_env jm
      [(___compound, t_iovec); (___compound__1, t_iovec); (___compound__2, t_iovec)] = (format_env prefix id suffix, final)).
    cbn [alloc_juicy_variables]. now rewrite Size, Prefix, Id, Suffix. }
  pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
  assert (Entry : function_entry2 (globalenv program) TraceRowsCall.format_fn [record; seq; text; parts] (m_dry jm)
    (format_env prefix id suffix) (format_regs record seq text parts) (m_dry final)).
  { apply function_entry2_intro; try exact Dry; try reflexivity.
    - vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    - vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    - vm_compute. intros x y FromVar FromParam Same. subst y. intuition congruence. }
  pose proof (ProcessStackView.stack_allocation_preserves_view _ _ _ _ _ _ _ Dry Valid Current) as Synced.
  pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Prefix)) as AllocPrefix.
  pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Id)) as AllocId.
  pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Suffix)) as AllocSuffix.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocPrefix _ Valid) as Still.
  pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocId _ Still) as Also.
  exists prefix, id, suffix, final. split.
  { apply Smallstep.star_one, OrdinaryViewStep with (synchronized := m_dry jm); [exact Current | |].
    - exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Entry).
    - exact (shared_snapshot_round_trip _ _ _ Synced). }
  split.
  { eapply Mem.unchanged_on_trans; [eapply Mem.alloc_unchanged_on; exact AllocPrefix|].
    eapply Mem.unchanged_on_trans; eapply Mem.alloc_unchanged_on; [exact AllocId|exact AllocSuffix]. }
  split.
  { intros a Live. pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocPrefix _ Live) as Live1.
    pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocId _ Live1) as Live2.
    split; [intro Same; subst a; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocPrefix Live)|].
    split; intro Same; subst a; [exact (Mem.fresh_block_alloc _ _ _ _ _ AllocId Live1)|
      exact (Mem.fresh_block_alloc _ _ _ _ _ AllocSuffix Live2)]. }
  split; [intro Same; rewrite Same in AllocPrefix; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocPrefix Valid) |].
  split; [intro Same; rewrite Same in AllocId; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocId Still) |].
  split; [intro Same; rewrite Same in AllocSuffix; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocSuffix Also) |].
  split; [exact Synced |]. split.
  { pose proof (alloc_juicy_variables_ghost (fn_vars TraceRowsCall.format_fn) (globalenv program) empty_env jm) as Ghost.
    now rewrite Juicy in Ghost. }
  assert (P : app_pred (F * data_at_ Tsh t_iovec (Vptr prefix Ptrofs.zero))%logic (m_phi first))
    by (eapply alloc_iovec; [exact Prefix | exact Frame]).
  assert (IovecId : app_pred ((F * data_at_ Tsh t_iovec (Vptr prefix Ptrofs.zero)) *
    data_at_ Tsh t_iovec (Vptr id Ptrofs.zero))%logic (m_phi second))
    by (eapply alloc_iovec; [exact Id | exact P]).
  assert (All : app_pred (((F * data_at_ Tsh t_iovec (Vptr prefix Ptrofs.zero)) *
    data_at_ Tsh t_iovec (Vptr id Ptrofs.zero)) * data_at_ Tsh t_iovec (Vptr suffix Ptrofs.zero))%logic (m_phi final))
    by (eapply alloc_iovec; [exact Suffix | exact IovecId]).
  eapply WritevMemory.use_derives; [|exact All]. unfold format_compounds. cancel.
Qed.
