From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionHeaderBytes ProductionHeaderPath ProductionHeaderWrite
  ProductionHeaderFailure ProductionTraceReturn ProductionTraceStorage ProductionCleanupWarning ProductionStartupFrame
  ProductionWriteAll ProductionWriteRetry ProductionWriteSite TraceRowsEntry TraceWriteAll TraceWriteHeaderCall
  TraceWriteHeaderEntry TraceWriteHeaderFinish.
From SemFlow Require MainSharedInit ProcessLinuxFile ProductionBatchEnd ProductionDiagnostics ProductionFirstFork
  ProductionPoolInitial ProgramLink WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Theorem empty_write points program call run origin view eb eo fd caller jm cap F n :
  let b := shared_block view in let ep := Vptr eb eo in
  let R := cleanup_owned b eb eo (MainSharedInit.initialized_shared cap (ptr b) * F)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> aliased_paths call = false ->
  is_call_cont caller -> eb <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> R (m_phi jm) ->
  write_site call origin view ep fd [] (trace_write_entry caller (ptr b) fd (m_dry jm)) (at_state run n) ->
  exists j final prefix v,
    write_site call origin view ep fd prefix (Returnstate (Vint v) caller (m_dry final)) (at_state run j) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ R (m_phi final) /\ cleanup_reply v final eb eo.
Proof.
  destruct view as [b bytes]. intros addr ep R Link Exec Allowed Separate Call Errno Align Sync Own Site.
  unfold addr in *. cbn [shared_block] in R,Errno,Site |- *. set (view := shared_view b bytes) in *.
  assert (Pool : (MainSharedInit.initialized_shared cap (ptr b) * (errno_bytes eb eo * (reserved_trace b ep * F)))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold R,cleanup_owned,ep. cancel. }
  pose proof (ProductionFirstFork.initialized_shared_valid _ _ _ _ Pool) as Live.
  destruct (ProductionPoolInitial.initialized_flags _ _ _ _ Pool) as (_ & _ & Count).
  assert (Valid : Mem.valid_block (m_dry jm) eb).
  { eapply Mem.perm_valid_block. exact (proj1 (errno_bytes_access jm eb eo _ Align Own) (Ptrofs.unsigned eo) ltac:(cbn;lia)). }
  destruct (header_path program caller b fd jm bytes R Link Live Sync Own)
    as (head & text & parts & global & new & Path & Symbol & New & Fresh & Text & Parts & Keep & Imported & Owned).
  assert (Private : head <> b) by (intro Eq; rewrite Eq in Fresh; exact (Fresh Live)).
  assert (Image : trace_image program ep (m_dry jm)).
  { eapply (storage_image program ep jm (errno_bytes eb eo * (MainSharedInit.initialized_shared cap (ptr b) * F))%logic Link).
    eapply WritevMemory.use_derives; [|exact Own]. unfold R,cleanup_owned,reserved_trace,ep. entailer!. }
  destruct (static_header _ _ _ _ _ Link Image Symbol) as (Global & Outside & Bytes).
  assert (Head : global <> head) by (intros <-; contradiction).
  assert (Read : header_readable (m_dry new) global).
  { eapply Mem.loadbytes_unchanged_on; [exact Keep|intros;exact I|exact Bytes]. }
  destruct (header_images _ _ _ _ Head Outside Read) as [Good Images].
  destruct (write_site_path _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Site Path) as (t & _ & Header).
  set (Frame := (trace_rows_at text parts * (reserved_trace b ep * (MainSharedInit.initialized_shared cap (ptr b) * F)))%logic).
  assert (Cells : (descriptors (ptr head) [header_vector global Tsh] * (errno_bytes eb eo * Frame))%logic (m_phi new)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold header_owned,Frame,R,cleanup_owned,ep. cancel. }
  destruct (write_all_choice _ _ _ _ Link Exec Allowed Separate origin view eb eo fd
    (write_header_cont caller (ptr b) fd head text parts) head Ptrofs.zero [header_vector global Tsh] new Frame t []
    (fun _ => Align) I Private Errno Imported ltac:(change (1 <= 1 <= 1024);lia) Good Images Cells Header)
    as (u & after & _ & Current & Unchanged & (vs & Payload & Resources) & Done).
  assert (Rows : rows_owned head text parts global R (m_phi after)).
  { exists vs. split; [exact Payload|]. eapply WritevMemory.use_derives; [|exact Resources]. unfold Frame,R,cleanup_owned,ep. cancel. }
  destruct Done as [Ok|(_ & (err & Load) & prefix & Bad)].
  - assert (Zero : Mem.load Mint32 (m_dry after) b 788 = Some (Vint Int.zero)).
    { eapply Mem.load_unchanged_on; [exact Unchanged|unfold off_write; intros;split;congruence|].
      eapply Mem.load_unchanged_on; [exact Keep|intros;exact I|exact Count]. }
    destruct (write_site_path _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Ok
      (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ (linked_trace_write_passes_header_check _ caller (ptr b) fd head text parts _) Current))
      as (i & _ & Checked).
    destruct (write_site_readonly _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Checked Current
      (linked_trace_write_acquires_loaded_count _ _ _ _ _ _ _ _ _ _ _ 0 Link Zero)) as (h & _ & Loop).
    pose proof (ProductionBatchEnd.outer_done (globalenv program) caller (trace_write_env head text parts)
      (trace_rows_regs b fd 0 0) (m_dry after) b fd 0 ltac:(repeat split;reflexivity)) as End.
    destruct (write_site_path _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Loop
      (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ End Current)) as (l & _ & Ret).
    destruct (trace_return program view caller head text parts global (trace_rows_regs b fd 0 0) after R
      Link Call Private Text Parts Current Rows) as (final & Return & Last & Final & _).
    destruct (write_site_path _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Ret Return) as (j & _ & Exit).
    do 4 eexists. exact (conj Exit (conj Last (conj Final (or_introl eq_refl)))).
  - destruct (header_error_path program view caller b fd head text parts global after R Link Call Private Text Parts Current Rows)
      as (final & Return & Last & Final & Protected).
    destruct (write_site_path _ _ _ _ Link Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Bad Return) as (j & _ & Exit).
    exists j,final,prefix,Int.mone. refine (conj Exit (conj Last (conj Final _))). right. split; [reflexivity|]. exists err.
    eapply Mem.load_unchanged_on; [apply (Protected (fun a _ => a = eb))|intros;reflexivity|exact Load].
    intros a z ->. destruct New as (_ & _ & _ & _ & _ & Old). split; [intros <-; contradiction|exact (Old eb Valid)].
Qed.
