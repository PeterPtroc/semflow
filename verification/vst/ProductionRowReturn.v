From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionIovecPath ProductionRowParts
  TraceClight TraceFormatEntry TraceWriteAll.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack ProcessStackView ProgramLink TraceRowsCall TraceWriteHeaderEntry WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation fn := TraceRowsCall.format_fn.
Definition compound_stack u v s := [ConfigOwned.id_allocation s 16;ConfigOwned.id_allocation v 16;ConfigOwned.id_allocation u 16].
Definition off_compounds (u v s a : block) (_ : Z) := a <> u /\ a <> v /\ a <> s.
Lemma compound_layout p u v s : ProgramLink.linked = Some p ->
  blocks_of_env (globalenv p) (format_env u v s) = map ConfigReadStack.stack_range (compound_stack u v s).
Proof.
  intro Link. pose proof TraceWriteHeaderEntry.linked_header_stack_layout as Layout.
  rewrite Link in Layout. destruct Layout as (Size & _).
  change ([(s,0,@Ctypes.sizeof (globalenv p) t_iovec); (v,0,@Ctypes.sizeof (globalenv p) t_iovec);
    (u,0,@Ctypes.sizeof (globalenv p) t_iovec)] = map ConfigReadStack.stack_range (compound_stack u v s)). rewrite Size. reflexivity.
Qed.
Lemma free_stack_frame (P : block -> Z -> Prop) m m' ranges :
  Forall (fun r => forall z, ~ P (fst (fst r)) z) ranges -> Mem.free_list m ranges = Some m' -> Mem.unchanged_on P m m'.
Proof.
  revert m. induction ranges as [|[[a lo] hi] rest IH]; intros m Outside Free; cbn [Mem.free_list] in Free.
  - injection Free as <-. apply Mem.unchanged_on_refl.
  - inversion Outside as [|? ? Head Tail];subst. destruct (Mem.free m a lo hi) as [mid|] eqn:Step; [|discriminate Free].
    eapply Mem.unchanged_on_trans; [eapply Mem.free_unchanged_on; [exact Step|intros z _;exact (Head z)]|].
    exact (IH mid Tail Free).
Qed.
Theorem format_return p view caller u v s te jm R : ProgramLink.linked = Some p -> is_call_cont caller ->
  u <> shared_block view -> v <> shared_block view -> s <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> (format_compounds u v s * R)%logic (m_phi jm) ->
  exists after, view_path (globalenv p) view (State fn finish_stmt caller (format_env u v s) te (m_dry jm))
    (Returnstate (Vint Int.zero) caller (m_dry after)) /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (off_compounds u v s) (m_dry jm) (m_dry after) /\ R (m_phi after).
Proof.
  intros Link Call U V S Sync Own.
  assert (Stack : (ConfigOwned.owned (compound_stack u v s) * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold format_compounds.
    rewrite <- !memory_block_data_at_ by (unfold field_compatible, size_compatible, align_compatible;
      repeat split; try reflexivity; try exact I; try (apply la_env_cs_sound; reflexivity); vm_compute; congruence).
    unfold ConfigOwned.owned, compound_stack. cbn [map fold_right_sepcon ConfigOwned.allocation_at ConfigOwned.id_size
      ConfigOwned.id_pointer ConfigOwned.id_block]. unfold ConfigOwned.allocation_at,ConfigOwned.id_pointer. cbn [ConfigOwned.id_size ConfigOwned.id_block]. change (sizeof t_iovec) with 16. cancel. }
  destruct (ConfigReadStack.free_owned_stack (compound_stack u v s) jm R ltac:(repeat constructor;cbn;lia) Stack)
    as (after & Free & _ & _ & Frame).
  assert (Outside : Forall (fun r => fst (fst r) <> shared_block view) (map ConfigReadStack.stack_range (compound_stack u v s)))
    by (repeat constructor; assumption).
  pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Outside Free Sync) as Final.
  exists after. refine (conj _ (conj Final (conj _ Frame))).
  - eapply view_next with (t := Returnstate (Vint Int.zero) caller (m_dry after)); [exact Sync| |exact Final|apply Smallstep.star_refl].
    assert (K : call_cont caller = caller) by (destruct caller; try contradiction;reflexivity).
    rewrite <- K at 2.
    eapply ClightLocal.step_return_1 with (v := Vint Int.zero); [constructor|reflexivity|].
    rewrite compound_layout by exact Link. exact Free.
  - eapply free_stack_frame; [|exact Free]. repeat constructor; cbn; unfold off_compounds;intuition.
Qed.
