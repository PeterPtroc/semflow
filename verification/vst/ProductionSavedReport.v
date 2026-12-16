From SemFlow Require Import ProductionReportImage.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore MainClight MainMmap ProductionControl ProductionExecution ProductionDiagnosticFrame
  ProductionParent ProductionSpawn ProductionStartupFrame ProductionWorkerDispatch ProductionWorkerStatic
  ProductionWorkerInterval ProductionWorkerReport ProductionWorkerFailure ProductionWorkerBase.
From SemFlow Require ConfigActors ConfigReadPrefix ConfigLibc ProductionFormatInputs ProductionCsvRecord ProductionDiagnostics ProgramLink WritevMemory.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition saved_report program call run b pid s :=
  exists cell stream fmt original, report_image program call run b cell stream fmt original /\
    forall a, a = cell \/ a = stream \/ a = fmt -> saved_block pid a b original s.

Lemma worker_report_interval points program call run pid n t b :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  (n <= t)%nat -> worker_interval program (linux points) run pid n t ->
  saved_report program call run b pid (at_state run n) -> running_at pid (at_state run t) ->
  saved_report program call run b pid (at_state run t).
Proof.
  intros Link Exec Time Interval (cell & stream & fmt & original & Image & Saved) Live.
  exists cell,stream,fmt,original. split; [exact Image|]. intros a Which.
  eapply worker_static_interval; [exact Link|exact Exec| |exact Time|exact Interval|exact (Saved _ Which)|exact Live].
  destruct Image as (_ & _ & _ & S & C & F & _). destruct Which as [->|[-> | ->]];assumption.
Qed.

Lemma snapshot_report_fields eb eo b rb cfg actors tasks jm i :
  worker_snapshot (Vptr eb eo) b rb cfg actors tasks jm -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigActors.valid_actor (Znth i actors) ->
  Mem.valid_access (m_dry jm) Mint32 eb (Ptrofs.unsigned eo) Writable /\
  private_string b (m_dry jm) (actor_at cfg i).
Proof.
  intros [_ (err & pos & sid & conf & producers & status & children & cells & Eq & Err & Align & Table & Cfg & Private & Owned)]
    Range Count Valid. injection Eq as <- <-.
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  unfold spawn_frame,table_frame,spawn_private,parent_payload in Owned. split.
  - apply (errno_bytes_access jm eb eo TT Align). rewrite <- Room.
    eapply WritevMemory.use_derives; [|exact Owned]. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - exists cfg, (actor_ofs i), (ProductionCsvRecord.actor_bytes (Znth i actors)). split; [reflexivity|]. split; [exact Cfg|].
    apply ProductionFormatInputs.actor_name_read with (R:=TT); [exact Range|exact Count|exact Valid|].
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned]. unfold ConfigActors.actor_table.
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

Theorem saved_worker_context program call run pid parent eb eo b rb cfg actors tasks jm i c s :
  saved_report program call run b pid s ->
  worker_snapshot (Vptr eb eo) b rb cfg actors tasks jm -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigActors.valid_actor (Znth i actors) ->
  ClightControl.memory_parametric c -> at_control pid parent (Vptr eb eo) b (m_dry jm) c s ->
  report_context program call run eb eo b cfg i (m_dry jm).
Proof.
  intros (cell & stream & fmt & original & Image & Saved) Snap Range Count Valid Param
    (old & bytes & archived & Found & _ & _ & _ & Import).
  destruct Image as (Symbol & Fmt & Channel & S & C & F & Read & Live & (NoNul & Fits & Text)).
  exists cell,stream,fmt. refine (conj Symbol (conj Fmt (conj Channel (conj S (conj C (conj F _)))))).
  destruct (snapshot_report_fields _ _ _ _ _ _ _ _ _ Snap Range Count Valid) as [Write Name].
  assert (Kept : forall a, a = cell \/ a = stream \/ a = fmt -> ProductionPrivateReply.keeps_block a original archived).
  { intros a InSet. destruct (proj2 (proj2 (Saved _ InSet)) _ _ Found eq_refl) as (_ & _ & Frame).
    rewrite (proj1 (Param archived)) in Frame. exact Frame. }
  split.
  - rewrite <- (Mem.load_storebytes_other _ _ _ _ _ Import Mptr cell _ (or_introl C)).
    eapply Mem.load_unchanged_on; [exact (Kept _ (or_introl eq_refl))|intros;reflexivity|exact Read].
  - split.
    + apply Mem.valid_pointer_nonempty_perm in Live. apply Mem.valid_pointer_nonempty_perm.
      eapply Mem.perm_storebytes_2; [exact Import|].
      eapply Mem.perm_unchanged_on; [exact (Kept _ (or_intror (or_introl eq_refl)))|reflexivity|exact Live].
    + split; [exact Write|]. split; [|exact Name]. split; [exact NoNul|]. split; [exact Fits|].
      rewrite <- (import_preserves_private_reads _ _ _ fmt (Ptrofs.unsigned Ptrofs.zero) (ConfigLibc.cstring_size worker_format) Import F
        ltac:(unfold ConfigLibc.cstring_size; pose proof (Zlength_nonneg worker_format); lia)).
      eapply Mem.loadbytes_unchanged_on; [exact (Kept _ (or_intror (or_intror eq_refl)))|intros;reflexivity|exact Text].
Qed.
