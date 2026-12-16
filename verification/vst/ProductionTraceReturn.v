From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionBatchParts ProductionFormatPair ProductionHeaderWrite
  ProductionIovecPath TraceClight TraceWriteAll TraceWriteHeaderEntry.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack MainCleanupTrace ProcessStackView ProductionRowReturn ProgramLink WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation fn := MainCleanupTrace.trace_write_func.
Definition trace_stack head text parts := [ConfigOwned.id_allocation head 16;ConfigOwned.id_allocation parts 1536;
  ConfigOwned.id_allocation text 4608].
Lemma trace_layout p head text parts : ProgramLink.linked = Some p ->
  blocks_of_env (globalenv p) (trace_write_env head text parts) = map ConfigReadStack.stack_range (trace_stack head text parts).
Proof.
  intro Link. pose proof TraceWriteHeaderEntry.linked_header_stack_layout as Layout.
  rewrite Link in Layout. destruct Layout as (H & T & P).
  change ([(head,0,@Ctypes.sizeof (globalenv p) t_iovec); (parts,0,@Ctypes.sizeof (globalenv p) trace_parts_type);
    (text,0,@Ctypes.sizeof (globalenv p) trace_text_type)] = map ConfigReadStack.stack_range (trace_stack head text parts)).
  rewrite H,T,P. reflexivity.
Qed.
Theorem release_trace_stack p view head text parts global jm R : ProgramLink.linked = Some p ->
  head <> shared_block view -> text <> shared_block view -> parts <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> rows_owned head text parts global R (m_phi jm) ->
  exists after,
    Mem.free_list (m_dry jm) (blocks_of_env (globalenv p) (trace_write_env head text parts)) = Some (m_dry after) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ R (m_phi after) /\
    forall P : block -> Z -> Prop, (forall a z, P a z -> a <> head /\ a <> text /\ a <> parts) ->
      Mem.unchanged_on P (m_dry jm) (m_dry after).
Proof.
  intros Link H T P Sync (vs & Same & Own).
  assert (Len : Zlength vs = 1) by (rewrite <- (Zlength_map _ _ vector_payload vs),Same;reflexivity).
  pose proof (descriptors_space vs head 0 ltac:(lia) ltac:(lia)) as Head. rewrite Len in Head.
  assert (Stack : (ConfigOwned.owned (trace_stack head text parts) * R)%logic (m_phi jm)).
  { rewrite part_space_start in Own. eapply WritevMemory.use_derives; [|exact Own].
    change (Ptrofs.repr 0) with Ptrofs.zero in Head. sep_apply Head.
    unfold ConfigOwned.owned, trace_stack. cbn [map fold_right_sepcon].
    unfold ConfigOwned.allocation_at,ConfigOwned.id_pointer,part_space,text_buffer. cbn [ConfigOwned.id_size ConfigOwned.id_block].
    change (16*1) with 16. change (1536-48*0) with 1536. change (Ptrofs.repr (48*0)) with Ptrofs.zero. cancel. }
  destruct (ConfigReadStack.free_owned_stack (trace_stack head text parts) jm R ltac:(repeat constructor;cbn;lia) Stack)
    as (after & Free & _ & _ & Frame).
  assert (Outside : Forall (fun r => fst (fst r) <> shared_block view) (map ConfigReadStack.stack_range (trace_stack head text parts)))
    by (repeat constructor; assumption).
  pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Outside Free Sync) as Final.
  exists after. refine (conj _ (conj Final (conj Frame _))).
  - rewrite trace_layout by exact Link. exact Free.
  - intros Q Away. eapply ProductionRowReturn.free_stack_frame; [|exact Free].
    repeat constructor; cbn; intros z In; destruct (Away _ z In) as (A & B & C); congruence.
Qed.

Theorem trace_return p view caller head text parts global te jm R : ProgramLink.linked = Some p -> is_call_cont caller ->
  head <> shared_block view -> text <> shared_block view -> parts <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> rows_owned head text parts global R (m_phi jm) ->
  exists after, view_path (globalenv p) view (State fn (Sreturn (Some (Econst_int Int.zero tint))) caller
    (trace_write_env head text parts) te (m_dry jm)) (Returnstate (Vint Int.zero) caller (m_dry after)) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ R (m_phi after) /\
    Mem.unchanged_on (fun a _ => a = shared_block view) (m_dry jm) (m_dry after).
Proof.
  intros Link Call H T P Sync Own.
  destruct (release_trace_stack _ _ _ _ _ _ _ _ Link H T P Sync Own) as (after & Free & Final & Frame & Keep).
  exists after. refine (conj _ (conj Final (conj Frame _))).
  2: { apply Keep. intros a z ->. repeat split; congruence. }
  eapply view_next with (t := Returnstate (Vint Int.zero) caller (m_dry after)); [exact Sync| |exact Final|apply Smallstep.star_refl].
  assert (K : call_cont caller = caller) by (destruct caller; try contradiction;reflexivity).
  rewrite <- K at 2. eapply ClightLocal.step_return_1 with (v := Vint Int.zero); [constructor|reflexivity|].
  exact Free.
Qed.
