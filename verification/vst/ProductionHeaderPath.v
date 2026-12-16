From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Globalenvs Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessSequential ProductionExecution ProductionRootKernel ProductionSoloPath
  TraceWriteAll TraceWriteHeaderCall TraceWriteHeaderEntry.
From SemFlow Require MainCleanupTrace ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Transparent mpred Nveric Sveric.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Lemma header_present program : ProgramLink.linked = Some program ->
  exists global, Genv.find_symbol (globalenv program) header_symbol = Some global.
Proof.
  assert (Check : match ProgramLink.linked with Some p => exists g, Genv.find_symbol (globalenv p) header_symbol = Some g
    | None => False end) by (vm_compute; eexists; reflexivity).
  intro Link. now rewrite Link in Check.
Qed.

Definition header_owned head text parts global F :=
  (descriptors (ptr head) [header_vector global Tsh] * (trace_rows_at text parts * F))%logic.

Theorem header_path program caller b fd jm bytes F :
  let view := shared_view b bytes in
  ProgramLink.linked = Some program -> Mem.valid_block (m_dry jm) b ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists head text parts global after,
    Smallstep.star ordinary_view_step (globalenv program)
      (trace_write_entry caller (ptr b) fd (m_dry jm), Some view) E0
      (at_header_write_all caller (ptr b) fd head text parts (m_dry after), Some view) /\
    Genv.find_symbol (globalenv program) header_symbol = Some global /\
    rows_fresh (m_dry jm) (m_dry after) head text parts /\
    ~ Mem.valid_block (m_dry jm) head /\ text <> b /\ parts <> b /\
    Mem.unchanged_on (fun _ _ => True) (m_dry jm) (m_dry after) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    app_pred (header_owned head text parts global F) (m_phi after).
Proof.
  intros view Linked Live Sync Frame. destruct (header_present _ Linked) as [global Symbol].
  destruct (linked_trace_write_allocates_header_and_rows program caller (ptr b) fd jm view F Linked Live Sync Frame)
    as (head & text & parts & mid & Entry & Original & New & Fresh & Head & Text & Parts & Imported & _ & Stack).
  destruct (linked_header_descriptors program caller (ptr b) fd head text parts mid view global Tsh _
    Linked Symbol Head Imported readable_share_top Stack) as (after & Path & Final & _ & Keep & _ & _ & Owned).
  exists head,text,parts,global,after. split.
  - eapply Smallstep.star_trans with (t1:=E0) (t2:=E0); [exact Entry|exact Path|reflexivity].
  - split; [exact Symbol|]. split.
    { destruct New as (X & Y & Z & T & P & Old).
      do 3 (split; [assumption|]). do 2 (split; [eapply Mem.valid_block_unchanged_on; [exact Keep|assumption]|]). exact Old. }
    refine (conj Fresh (conj Text (conj Parts (conj _ (conj Final Owned))))).
    eapply Mem.unchanged_on_implies with (P := fun a _ => a <> head).
    + eapply Mem.unchanged_on_trans; [|exact Keep]. eapply Mem.unchanged_on_implies; [exact Original|intros; exact I].
    + intros a ofs _ Valid Eq. subst a. contradiction.
Qed.
