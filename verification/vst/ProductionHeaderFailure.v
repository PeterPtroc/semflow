From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import ProcessCore ProcessSequential ProductionExecution ProductionHeaderWrite ProductionIovecPath
  ProductionTraceReturn ProductionWriteSite TraceClight TraceWriteAll TraceWriteHeaderCall TraceWriteHeaderEntry.
From SemFlow Require ClightLocal MainCleanupTrace ProcessLinuxFile ProductionDiagnostics ProgramLink.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation fn := MainCleanupTrace.trace_write_func.

Lemma header_error_path p view caller b fd head text parts global jm R : ProgramLink.linked = Some p -> is_call_cont caller ->
  head <> shared_block view -> text <> shared_block view -> parts <> shared_block view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> rows_owned head text parts global R (m_phi jm) ->
  exists after, view_path (globalenv p) view
    (Returnstate (Vint Int.mone) (write_header_cont caller (ptr b) fd head text parts) (m_dry jm))
    (Returnstate (Vint Int.mone) caller (m_dry after)) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ R (m_phi after) /\
    forall P : block -> Z -> Prop, (forall a z, P a z -> a <> head /\ a <> text /\ a <> parts) ->
      Mem.unchanged_on P (m_dry jm) (m_dry after).
Proof.
  intros Link Call H T P Sync Own.
  destruct (release_trace_stack _ _ _ _ _ _ _ _ Link H T P Sync Own) as (after & Free & Final & Frame & Keep).
  exists after. refine (conj _ (conj Final (conj Frame Keep))).
  assert (K : call_cont caller = caller) by (destruct caller; try contradiction;reflexivity).
  unfold write_header_cont. eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [| |reflexivity].
  - apply OrdinaryViewStep with (synchronized := m_dry jm);
      [exact Sync|apply ClightLocal.step_returnstate|exact (shared_snapshot_round_trip _ _ _ Sync)].
  - cbn [with_mem]. view_skip Sync.
    eapply view_next; [exact Sync| | |].
    + eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one).
      * eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone).
        -- apply eval_Etempvar, PTree.gss.
        -- eapply eval_Eunop; [constructor|reflexivity].
        -- reflexivity.
      * reflexivity.
    + exact Sync.
    + eapply view_next with (t := Returnstate (Vint Int.mone) caller (m_dry after)); [exact Sync| |exact Final|apply Smallstep.star_refl].
      replace (Returnstate (Vint Int.mone) caller (m_dry after)) with
        (Returnstate (Vint Int.mone) (call_cont (Kseq after_header_check caller)) (m_dry after)) by (cbn [call_cont];now rewrite K).
      eapply ClightLocal.step_return_1 with (v := Vint Int.mone);
        [eapply eval_Eunop; [constructor|reflexivity]|reflexivity|exact Free].
Qed.
