From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionCollectFinish ProductionCollectLoop ProductionCsvTable
  ProductionExecution ProductionHeaderBytes ProductionHeaderPath ProductionMainChildren ProductionMainHeader
  ProductionRecordImage ProductionRootKernel ProductionSoloIO ProductionSoloPath ProductionSpawn ProductionStartupFrame
  ProductionWriteAll ProductionWriteRetry ProductionWriteSite TraceRowsEntry TraceWriteAll TraceWriteHeaderCall
  TraceWriteHeaderEntry TraceWriteHeaderFinish.
From SemFlow Require Input MainClose MainReapFinish MainSharedInit ProcessLinuxFile ProductionComposition
  ProductionDiagnostics ProgramLink TraceRecordProof WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Lemma csv_image_frame program b cfg actors tasks m events count after P :
  Mem.unchanged_on P m after -> (forall z, P b z) -> csv_image program b cfg actors tasks m events count ->
  csv_image program b cfg actors tasks after events count.
Proof.
  intros Keep Protect (Eq & Bound & Rows). split; [exact Eq|]. split; [exact Bound|]. intros r Range.
  destruct (Rows _ Range) as (cell & id & pid & code & result & kind & x & y & key & A & B & C & D & E & F & Image & Tail).
  exists cell,id,pid,code,result,kind,x,y,key. cbn zeta.
  refine (conj A (conj B (conj C (conj D (conj E (conj F (conj _ Tail))))))).
  destruct Image as (Ha & Hb & Hc & Hd & He & Hf & Hg & Hh).
  unfold image_at. cbn zeta. repeat split; (eapply Mem.load_unchanged_on; [exact Keep | intros; apply Protect | eassumption]).
Qed.

Definition rows_owned head text parts global F phi := exists final,
  map vector_payload final = [vector_payload (header_vector global Tsh)] /\
  (descriptors (ptr head) final * (trace_rows_at text parts * F))%logic phi.

Theorem fair_header_write points program call run c sid conf actors tasks caller fd bytes head text parts global jm i events n :
  let b := shared_addr c in let view := shared_view b bytes in let m := m_dry jm in let s := at_state run n in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  attached_root call (host_of s) s -> root_alone call (collector_errno c) (at_header_write_all caller (ptr b) fd head text parts m) (host_of s) ->
  output_ready call fd tasks s -> mapping (host_of s) = Some view -> head <> b -> errno_addr c <> b ->
  header_owned head text parts global (main_frame c sid conf actors tasks) (m_phi jm) ->
  import_shared (Some view) m = Some m -> Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint i) ->
  csv_image program b (config_addr c) actors tasks m events i ->
  global <> head -> global <> errno_addr c -> header_readable m global ->
  exists j after, (n < j)%nat /\ import_shared (Some view) (m_dry after) = Some (m_dry after) /\
    Mem.unchanged_on (off_write head (errno_addr c)) m (m_dry after) /\
    rows_owned head text parts global (main_frame c sid conf actors tasks) (m_phi after) /\
    csv_image program b (config_addr c) actors tasks (m_dry after) events i /\
    write_site call s view (collector_errno c) fd csv_header_bytes
      (at_trace_rows_loop caller b fd head text parts i 0 (m_dry after)) (at_state run j).
Proof.
  intros b view m s Linked Exec Allowed Healthy Root Alone (Separate & _ & _ & _ & Disk & _ & Active & _) Map
    Private Errno Owned Sync Count Rows Head Err Bytes.
  assert (Site : write_site call s view (collector_errno c) fd [] (at_header_write_all caller (ptr b) fd head text parts m) s).
  { constructor; [exact Root|exact Alone|exact Map|]. unfold written_frame. split; [exact Active|]. split; [exact Disk|]. repeat split. }
  destruct (header_images _ _ _ _ Head Err Bytes) as [Good Images].
  set (F := (trace_rows_at text parts * (MainReapFinish.reaped_flag (flag_addr c) true *
    ((MainClose.run_args Tsh (ptr (run_addr c)) (ptr b) sid *
     (MainSharedInit.capacity_at (Input.capacity conf) (ptr (config_addr c)) *
      (ProductionTraceStorage.reserved_trace b (collector_errno c) * (main_aux (shared_addr c) (main_env (ProductionCollectLoop.caller c)) * workload_resources (config_addr c) conf actors tasks)))) * TT)))%logic).
  assert (Own : (descriptors (ptr head) [header_vector global Tsh] * (errno_bytes (errno_addr c) (errno_offset c) * F))%logic (m_phi jm)).
  { unfold header_owned, main_frame, caller_post in Owned. unfold F, b. eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  destruct (fair_write_all _ _ _ _ Linked Exec Allowed Healthy Separate s view (errno_addr c) (errno_offset c) fd
    (write_header_cont caller (ptr b) fd head text parts) head Ptrofs.zero [header_vector global Tsh] jm F n []
    I Private Errno Sync ltac:(change (1 <= 1 <= 1024); lia) Good Images Own Site)
    as (u & after & Later & Imported & Keep & (final & Payload & Resources) & Done).
  assert (Safe : forall z, off_write head (errno_addr c) b z) by (unfold off_write; intros; split; congruence).
  assert (Current : Mem.load Mint32 (m_dry after) b 788 = Some (TraceRecordProof.vint i)).
  { eapply Mem.load_unchanged_on; [exact Keep|intros; apply Safe|exact Count]. }
  destruct (write_site_path _ _ _ _ Linked Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Done
    (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ (linked_trace_write_passes_header_check _ caller (ptr b) fd head text parts _) Imported))
    as (v & Time & Checked).
  destruct (write_site_readonly _ _ _ _ Linked Exec (proj1 Allowed) _ _ _ _ _ _ _ _ Checked Imported
    (linked_trace_write_acquires_loaded_count _ _ _ _ _ _ _ _ _ _ _ _ Linked Current)) as (j & Last & Loop).
  exists j,after. split; [lia|]. refine (conj Imported (conj Keep (conj _ (conj _ Loop)))).
  - exists final. split; [exact Payload|]. unfold F,b in Resources. unfold main_frame, caller_post.
    eapply WritevMemory.use_derives; [|exact Resources]. cancel.
  - eapply csv_image_frame; [exact Keep|exact Safe|exact Rows].
Qed.
