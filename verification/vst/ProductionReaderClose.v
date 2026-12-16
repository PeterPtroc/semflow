From Coq Require Import Lia List Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionReaderImage ConfigClight ConfigGetlineCall ConfigHeapCalls ConfigLineInput ConfigOwned
  ConfigReadEOF ConfigReadPrefix ConfigReadStart ConfigReadState ConfigRecordDispatchStep ConfigScan ConfigTokenizer
  MainReadClose MainReadParser ProcessCore ProcessDiagnostics ProcessInputClose ProductionExecution ProductionReaderDelay
  ProductionReaderEnd ProductionReaderEntry ProductionReaderLine ProductionReaderLoop ProductionReaderPositive.
From SemFlow Require MainClight ClightStackInit ConfigActors ConfigInit ConfigNumber ConfigReadCaller ConfigReadReport ConfigTask ConfigWords ProductionDiagnostics ProductionInput ProgramLink
  StdioToken WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Definition caller_config_frame cfg gv phase reply stderr wb label fmt R :=
  (fold_right_sepcon (reader_result_cells cfg gv phase reply) *
    (stderr_cell gv stderr * (cstring Ers (ConfigWords.bytes ConfigReadReport.report_format) (Vptr fmt Ptrofs.zero) *
      (delimiters_at (Vptr wb Ptrofs.zero) * (reader_local_literals gv label * (embedded_nul_literal gv *
        (fold_right_sepcon (end_literals gv) * R)))))))%logic.

Definition caller_after_close_resources cfg gv phase reply log dslot wb label fmt R :=
  (StdioToken.stdio_at dslot (stderr_pointer log) log *
    caller_config_frame cfg gv phase reply (stderr_pointer log) wb label fmt R)%logic.

Definition other_config_cells cfg gv cap counts actors :=
  (ConfigInit.capacity_field cfg cap * (ConfigInit.counts_field counts cfg *
    (ConfigActors.actor_table actors cfg * (ConfigInit.vacant_actors (Zlength actors) cfg *
      fold_right_sepcon (parser_literals gv)))))%logic.

Local Lemma reader_result_task_cells cfg gv phase reply :
  exists cap counts actors, fold_right_sepcon (reader_result_cells cfg gv phase reply) =
    (ConfigTask.task_table (phase_tasks phase) cfg * (ConfigTask.task_texts (phase_tasks phase) *
      other_config_cells cfg gv cap counts actors))%logic.
Proof.
  assert (Layout : exists cap counts actors, reader_result_cells cfg gv phase reply =
    config_cells cfg cap counts actors (phase_tasks phase) ++ parser_literals gv).
  { unfold reader_result_cells. destruct reply as [r |]; [|unfold phase_cells; eauto].
    destruct phase; destruct r as [[parsed |] capacity counts | delay | task]; do 3 eexists; reflexivity. }
  destruct Layout as (cap & counts & actors & Layout).
  exists cap, counts, actors. rewrite Layout. unfold config_cells, other_config_cells.
  cbn [app fold_right_sepcon]. apply VST.msl.seplog.pred_ext; cancel.
Qed.

Theorem read_input_return_destroy_frame cfg gv phase reply (R : mpred) :
  (exists accepted, prefix_matches accepted phase) ->
  exists cap counts actors,
    let rest := (ConfigTask.table_unused (phase_tasks phase) cfg * other_config_cells cfg gv cap counts actors)%logic in
    (heap_ids (phase_ids phase) * (fold_right_sepcon (reader_result_cells cfg gv phase reply) * R) |--
      ConfigReadCaller.destroy_resources cfg (map ConfigTask.slot (phase_tasks phase)) * (rest * R))%logic.
Proof.
  intros (accepted & Prefix). destruct (reader_result_task_cells cfg gv phase reply) as (cap & counts & actors & Split).
  set (table := ConfigTask.task_table (phase_tasks phase) cfg) in *.
  set (texts := ConfigTask.task_texts (phase_tasks phase)) in *.
  set (ids := heap_ids (phase_ids phase)) in *.
  set (unused := ConfigTask.table_unused (phase_tasks phase) cfg).
  set (cells := other_config_cells cfg gv cap counts actors) in *.
  exists cap, counts, actors. cbn zeta. rewrite Split.
  change ((ids * ((table * (texts * cells)) * R))%logic |--
    (ConfigReadCaller.destroy_resources cfg (map ConfigTask.slot (phase_tasks phase)) * ((unused * cells) * R))%logic).
  pose proof (ConfigReadCaller.reader_prefix_allows_config_destroy accepted phase cfg (cells * R)%logic Prefix) as Destroy.
  fold table texts ids unused in Destroy.
  rewrite !VST.msl.seplog.sepcon_assoc in Destroy |- *.
  rewrite <- (VST.msl.seplog.sepcon_assoc table texts (cells * R)%logic).
  rewrite <- (VST.msl.seplog.sepcon_assoc ids (table * texts)%logic (cells * R)%logic).
  rewrite (VST.msl.seplog.sepcon_comm ids (table * texts)%logic).
  now rewrite !VST.msl.seplog.sepcon_assoc.
Qed.

Definition read_input_final_result result close :=
  match close with CloseSucceeded _ => result | CloseFailed _ => Int.mone end.

(* Connect the full parser's actual return to the real read_input
   continuation. fclose consumes FILE on either reply. A successful
   close preserves the parser's result. A failed close follows perror
   and carries its errno and stderr effects into the caller's frame. *)
Theorem fair_read_input_completes_parser_and_close points program call run ep opened log caller_te caller_k jm
    b ofs gv wb label fmt close_label slot dslot base err R n :
  let ge := Clight.globalenv program in let cfg := Vptr b ofs in let f := stream_pointer opened in
  let close_msg := cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> isptr f -> stderr_owner log = root_pid call ->
  PTree.get MainClight._input caller_te = Some f -> Genv.find_symbol ge read_close_label = Some close_label ->
  ReaderLineSymbols ge gv wb label fmt -> reader_report_bindings ge gv log fmt ->
  return_address_matches ge gv ___stringlit_19 -> reader_end_symbols ge gv ->
  (at_eof (stream_state opened) = true -> unread (stream_state opened) = []) ->
  heap_matches base jm ->
  reader_call_storage cfg gv ep opened log slot dslot wb label fmt base err (close_msg * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log base n (parser_callstate f cfg caller_te caller_k (m_dry jm)) ->
  exists j result close phase reply file log' final_errno after,
    let ids := base ++ phase_ids phase in
    let status := read_input_final_result result close in
    let request := close_callstate f caller_te caller_k result (m_dry jm) in
    let p := process None ep (Running request) in
    (n <= j)%nat /\ stream_pointer file = f /\
    ProductionSingleRoot.single_root call ep (Clight.Returnstate (Vint status) (Clight.call_cont caller_k) (m_dry after))
      (at_state run j) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    input_stream (libc (at_state run j)) = None /\ allocations (libc (at_state run j)) = ids /\ output_handle (at_state run j) = None /\
    reader_finished_ok run (stream_state opened) status phase /\ (status = Int.zero -> reply = None) /\
    (status = Int.zero -> reader_effect b nil nil (phase_tasks phase) (m_dry jm) (m_dry after)) /\
    heap_matches ids after /\
    closed_input_frame p slot (stream_state file) final_errno ids
      (close_msg * caller_after_close_resources cfg gv phase reply log' dslot wb label fmt R)%logic (m_phi after) /\
    diagnostics (libc (at_state run j)) = Some log'.
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Pointer LogOwner Input CloseLabel Sites ReportSites NulSite EndSites Coherent Heap Own At.
  set (ge := Clight.globalenv program) in *. set (cfg := Vptr b ofs) in *. set (f := stream_pointer opened) in *.
  set (close_msg := cstring Ers (ConfigWords.bytes "close input"%string) (Vptr close_label Ptrofs.zero)) in *.
  destruct (fair_config_read_returns points program call run ep opened log caller_te caller_k jm b ofs gv wb label fmt
    slot dslot base err (close_msg * R)%logic n Linked Exec Fairly Owner Pointer LogOwner Sites ReportSites NulSite EndSites
    Coherent Heap Own At)
    as (ret & Later & result & file & log' & phase & reply & old & parsed & FileOwner & FilePointer & LogPointer &
      DiagOwner & Returned & In & Out & Classified & Cells & Image & AfterHeap & Post).
  pose proof linked_read_parser_sites as Calls. rewrite Linked in Calls. destruct Calls as (_ & _ & Close).
  assert (Flow : ClightStackInit.ordinary_steps ge
    (Clight.Returnstate (Vint result) (Clight.call_cont (parser_cont caller_te caller_k)) (m_dry parsed))
    (close_callstate (stream_pointer file) caller_te caller_k result (m_dry parsed))).
  { rewrite FilePointer. apply read_input_resumes_to_close; [now apply defmap_callable|exact Pointer|exact Input]. }
  set (ids := (base ++ phase_ids phase)%list) in *.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep file log' ids _ _ ret
    Linked Exec Fairly Flow Returned) as (entered & (AtClose & NoOutput & Open & Log & Alloc) & Progress).
  set (keep := caller_config_frame cfg gv phase reply (stderr_pointer log') wb label fmt R).
  set (p := process None ep (Running (close_callstate (stream_pointer file) caller_te caller_k result (m_dry parsed)))).
  assert (Frame : close_input_frame p slot (stream_pointer file) (stream_state file) old ids
      (close_msg * (StdioToken.stdio_at dslot (stderr_pointer log') log' * keep))%logic (m_phi parsed)).
  { eapply WritevMemory.use_derives; [|exact Post]. unfold close_input_frame, parser_return_storage, reader_final_resources, keep,
      caller_config_frame, reader_diag_frame, p. cbn [errno_cell]. fold ids. cancel; try apply VST.msl.seplog.derives_refl. }
  assert (FilePtr : exists b ofs, stream_pointer file = Vptr b ofs).
  { rewrite FilePointer. unfold f in Pointer |- *. destruct (stream_pointer opened); try contradiction. do 2 eexists; reflexivity. }
  assert (LogPtr : exists b ofs, stderr_pointer log' = Vptr b ofs).
  { rewrite LogPointer. destruct ReportSites as (_ & sb & so & Stream & _). eauto. }
  destruct (fair_read_input_closes points program call run ep file log' (parser_result caller_te result) caller_k result
    parsed slot dslot old Ers close_label
    keep entered Linked Exec Fairly AtClose NoOutput Open FileOwner Log FilePtr DiagOwner LogPtr CloseLabel readable_Ers
    (PTree.gss _ _ _)
    ltac:(now rewrite Alloc) ltac:(now rewrite Alloc))
    as (closed_at & close & code & after & j & final_log & final_errno & Bounds & Observed & Tag & CloseImage & FinalHeap & AfterClose & Done
      & Closed & FinalIds & FinalIn & FinalOut & FinalHandle & Diagnostic & SamePointer & _).
  rewrite Alloc in FinalHeap, AfterClose, FinalIds.
  destruct Progress as (Order & MidIn & MidOut & _).
  assert (FinalFrame : closed_input_frame p slot (stream_state file) final_errno ids
    (close_msg * caller_after_close_resources cfg gv phase reply final_log dslot wb label fmt R)%logic (m_phi after)).
  { eapply WritevMemory.use_derives; [|exact AfterClose].
    unfold closed_input_frame, caller_after_close_resources, keep. rewrite SamePointer.
    cancel; try apply VST.msl.seplog.derives_refl. }
  exists j, result, close, phase, reply, file, final_log, final_errno, after. cbn zeta.
  rewrite FinalIn, FinalOut, MidIn, MidOut.
  split; [lia|]. refine (conj FilePointer (conj Done (conj In (conj Out (conj Closed (conj FinalIds
     (conj FinalHandle _))))))).
  destruct close as [changed | close_err].
  - refine (conj Classified (conj Cells (conj _ (conj FinalHeap (conj FinalFrame Diagnostic))))).
    intro Success. eapply reader_effect_join; [exact (Image Success)|].
    exact (reader_image_frame _ _ _ _ (CloseImage changed eq_refl) nil).
  - assert (Fault : failure_seen run).
    { cbn [ProductionInput.reader_reply] in Tag. injection Tag as <-.
      exists closed_at, (ExternalEvent (root_pid call) ExternalFailed). exact (conj Observed I). }
    assert (NotSuccess : Int.mone = Int.zero -> reply = None) by discriminate.
    pose proof (reader_finished_prefix _ _ _ _ Classified) as Prefix.
    refine (conj (or_intror (conj eq_refl (conj (or_intror Fault) Prefix)))
      (conj NotSuccess (conj _ (conj FinalHeap (conj FinalFrame Diagnostic))))).
    intro Eq. discriminate Eq.
Qed.
