From Coq Require Import Lia List Sorting.Permutation.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionConfigImage ProductionReaderImage ConfigClight ConfigHeapCalls ConfigOwned ConfigReadCommit ConfigReadCommitStep
  ConfigReadClose ConfigReadErrorStep ConfigReadReport ConfigReadReportIO ConfigGetline DiagnosticHeap ProcessDiagnostics
  ConfigReadPrefix ConfigReadStart ConfigReadOpen ConfigReadInvariant ConfigReadFieldStep ConfigReadState ConfigReadAssembly ConfigReadFields ConfigReadRecords ConfigReadWordStep ConfigReadTokenControl ConfigRecordDispatchStep MainReadParser ProcessCore ProcessInput ProductionSingleRoot
  ProductionExecution ProductionReaderDelay ProductionReaderEntry ProductionReaderField ProductionReaderRelease ProductionReaderReport ProductionReaderSetupReturn ProductionReaderTaskReturn.
From SemFlow Require ConfigReadEOF ConfigReadStack StdioToken ConfigDispatch ConfigReadCleanup ConfigReadFlow ConfigReadCopyStep ConfigReadFieldReleaseStep ConfigReadReleaseStep ConfigTask ConfigWords ProgramLink ProductionDiagnostics WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition reader_handler_symbols (ge : Clight.genv) gv :=
  return_address_matches ge gv _roles /\ return_address_matches ge gv _types /\
  return_address_matches ge gv ___stringlit_14 /\ return_address_matches ge gv ___stringlit_15 /\
  task_handler_symbols ge gv.

Definition reader_commit_ledger req ids := match req with
  | ConfigDispatch.AddTask _ entries other _ _ _ _ _ => Permutation ids (other ++ ConfigTask.known_allocations entries)
  | _ => True
  end.

Definition record_added_allocations reply := match reply with
  | ConfigDispatch.TaskReply r => task_allocations_added r
  | _ => []
  end.

Definition reader_committed gv reply k ve te m :=
  match record_report gv reply with
  | None => Clight.State linked_reader record_release (reader_token_cont k) ve (committed_success_temps te) m
  | Some _ => Clight.State linked_reader ConfigReadFlow.reader_report (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve
      (committed_reply_temps te (ConfigDispatch.record_result gv reply)) m
  end.

(* One uniform result for all three production handlers. The allocated ID,
   when present, stays after the current record's fields in the concrete ledger. *)
Theorem fair_reader_record_commit points program call run ep opened log jm ids k ve te gv b ofs fb
    accepted phase req err R n :
  let cfg := Vptr b ofs in
  let field_ptr := Vptr fb Ptrofs.zero in
  let entry := Clight.Callstate (Ctypes.Internal (linked_handler req)) [cfg; field_ptr]
    (handler_cont req cfg fb (commit_cont ve te k)) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  reader_handler_symbols (Clight.globalenv program) gv -> prefix_matches accepted phase -> reader_request phase req ->
  ConfigDispatch.ready req -> reader_commit_ledger req ids -> heap_matches ids jm ->
  (fold_right_sepcon (ConfigDispatch.record_state cfg gv req ++ ConfigDispatch.record_resources Tsh field_ptr ep err gv req ++
    caller_heap req ids) * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n entry ->
  exists j reply err' after events,
    let live := ids ++ record_added_allocations reply in
    reader_number_current call run ep opened log live j (reader_committed gv reply k ve te (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches live after /\ ConfigDispatch.record_reply_ok req reply /\
    reply_refines_prefix accepted phase req reply /\
    (reply = ConfigDispatch.TaskReply ConfigTask.NoMemory -> failure_seen run) /\
    (forall next, reply_updates_phase phase reply next ->
       reader_transfer b (phase_tasks phase) (phase_tasks next) (m_dry jm) (m_dry after)) /\
    (fold_right_sepcon (record_after_cell cfg gv req reply ++ ConfigDispatch.record_resources Tsh field_ptr ep err' gv req) *
      (heap_ids live * R))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner (Role & Kind & BadConfig & BadDelay & TaskSymbols) Prefix Request Ready Ledger Heap Own Root.
  set (cfg := Vptr b ofs) in *.
  assert (Refine : forall reply, ConfigDispatch.record_reply_ok req reply -> reply_refines_prefix accepted phase req reply).
  { intros reply Answer. exact (reply_refines_prefix_of_call accepted phase req reply Prefix Request Answer). }
  destruct req as [kw cap pa pb ca cb | actors kw target u v | conf entries other kw id typ prod value].
  - set (req := ConfigDispatch.Setup kw cap pa pb ca cb) in *.
    assert (Framed : (fold_right_sepcon (ConfigDispatch.record_state cfg gv req ++ ConfigDispatch.record_resources Tsh
      (Vptr fb Ptrofs.zero) ep err gv req) * (heap_ids ids * R))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold req. cbn [caller_heap].
      rewrite app_assoc, fold_right_sepcon_app. cbn [fold_right_sepcon]. cancel. }
    destruct (fair_reader_setup_checks_result points program call run ep opened log ids jm k ve te gv b ofs fb kw cap pa pb ca cb err
      (heap_ids ids * R)%logic n Linked Exec Fairly Owner Role Kind BadConfig Heap Ready Framed Root)
      as (j & answer & capacity & counts & err' & after & events & _ & End & Path & Image & FinalHeap & Answer & Post).
    set (reply := ConfigDispatch.SetupReply answer capacity counts).
    exists j, reply, err', after, events. unfold reply. cbn [record_added_allocations record_after_cell]. rewrite app_nil_r.
    split; [now destruct answer |].
    refine (conj Path (conj FinalHeap (conj Answer (conj (Refine _ Answer) (conj _ (conj _ Post)))))); [discriminate|].
    intros next Updated. destruct phase; destruct answer as [result|]; cbn [reply_updates_phase] in Updated; try contradiction;
      try destruct result as [[idx start] work]; cbn [reply_updates_phase] in Updated; subst next; now apply reader_image_frame.
  - set (req := ConfigDispatch.SetDelay actors kw target u v) in *.
    assert (Framed : (fold_right_sepcon (ConfigDispatch.record_state cfg gv req ++ ConfigDispatch.record_resources Tsh
      (Vptr fb Ptrofs.zero) ep err gv req) * (heap_ids ids * R))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold req. cbn [caller_heap].
      rewrite app_assoc, fold_right_sepcon_app. cbn [fold_right_sepcon]. cancel. }
    destruct (fair_reader_delay_checks_result points program call run ep opened log ids jm k ve te gv b ofs fb
      actors kw target u v err (heap_ids ids * R)%logic n Linked Exec Fairly Owner BadDelay Heap Ready Framed Root)
      as (j & answer & err' & after & events & _ & End & Path & Image & FinalHeap & Answer & Post).
    set (reply := ConfigDispatch.DelayReply answer).
    exists j, reply, err', after, events. unfold reply. cbn [record_added_allocations record_after_cell]. rewrite app_nil_r.
    split; [now destruct answer |].
    refine (conj Path (conj FinalHeap (conj Answer (conj (Refine _ Answer) (conj _ (conj _ Post)))))); [discriminate|].
    intros next Updated. destruct phase; destruct answer as [result|]; cbn [reply_updates_phase] in Updated; try contradiction;
      try destruct result as [[idx start] work]; cbn [reply_updates_phase] in Updated; subst next; now apply reader_image_frame.
  - set (req := ConfigDispatch.AddTask conf entries other kw id typ prod value) in *.
    assert (Framed : (fold_right_sepcon (ConfigDispatch.record_state cfg gv req ++ ConfigDispatch.record_resources Tsh
      (Vptr fb Ptrofs.zero) ep err gv req) * R)%logic (m_phi jm)).
    { unfold req in *. cbn [caller_heap] in Own. now rewrite app_nil_r in Own. }
    destruct (fair_reader_task_checks_result points program call run ep opened log jm b ofs fb k ve te conf entries other ids gv kw id typ prod value
      err R n Linked Exec Fairly Owner TaskSymbols Ready Ledger Heap Framed Root)
      as (j & answer & err' & after & events & End & Path & FinalHeap & Answer & Fault & Image & Post).
    set (reply := ConfigDispatch.TaskReply answer).
    exists j, reply, err', after, events. split; [now destruct answer |].
    refine (conj Path (conj FinalHeap (conj Answer (conj (Refine _ Answer) (conj _ (conj _ _)))))).
    { intro Failure. apply Fault. now inversion Failure. }
    { intros next Updated. inversion Request; subst. destruct answer; cbn [reply_updates_phase] in Updated; try contradiction.
      destruct Updated as (spec & ->). exact (Image eq_refl). }
    pose proof (heap_ids_permutation _ _ (task_reply_ledger entries other ids answer Ledger)) as Physical.
    eapply WritevMemory.use_derives; [|exact Post].
    unfold reply, req, record_after_cell, task_without_ledger.
    cbn [record_added_allocations ConfigDispatch.final_record_state ConfigDispatch.task_state app fold_right_sepcon].
    rewrite <- Physical. fold cfg. cancel.
Qed.

Definition physical_record_ids phase base saved := (base ++ phase_ids phase) ++ map storage saved.

Lemma physical_record_ids_match_request phase req base saved :
  reader_request phase req -> task_other_matches req (base ++ map storage saved) ->
  reader_commit_ledger req (physical_record_ids phase base saved).
Proof.
  intros Request Other. destruct Request; try exact I.
  cbn [task_other_matches] in Other. rewrite Other.
  unfold physical_record_ids, phase_ids. cbn [phase_tasks reader_commit_ledger].
  rewrite <- !app_assoc. apply Permutation_app_head, Permutation_app_comm.
Qed.

Lemma record_commit_preserves_phase_ledger phase reply next base :
  reply_updates_phase phase reply next ->
  (base ++ phase_ids phase) ++ record_added_allocations reply = base ++ phase_ids next.
Proof.
  destruct phase; destruct reply as [[conf' |] capacity counts | [[[index start] work] |] | [why | | task]];
    cbn [reply_updates_phase]; intro Next; try contradiction.
  - subst next. reflexivity || apply app_nil_r.
  - subst next. cbn [record_added_allocations phase_ids phase_tasks]. now rewrite app_nil_r.
  - destruct Next as (spec & ->). unfold phase_ids, ConfigTask.known_allocations.
    cbn [phase_tasks record_added_allocations task_allocations_added]. now rewrite map_app, app_assoc.
Qed.

Lemma rejected_record_adds_no_allocations gv reply :
  record_report gv reply <> None -> record_added_allocations reply = [].
Proof.
  destruct reply as [[? |] ? ? | [? |] | [why | | ?]]; cbn [record_report record_added_allocations task_allocations_added];
    intuition congruence.
Qed.

Definition phase_commit_resources cfg gv phase fb saved tail base ep err R :=
  (saved_slots (Vptr fb Ptrofs.zero) saved tail * (saved_texts saved *
    (ConfigNumber.errno_at ep err * (fold_right_sepcon (phase_cells cfg gv phase) *
      (heap_ids (physical_record_ids phase base saved) * R)))))%logic.

Lemma phase_supplies_handler_frame cfg gv phase req fb saved tail base ep err R jm :
  reader_request phase req -> task_other_matches req (base ++ map storage saved) ->
  ConfigDispatch.words req = map saved_word saved -> Zlength tail = 6 - ConfigDispatch.width req ->
  phase_commit_resources cfg gv phase fb saved tail base ep err R (m_phi jm) ->
  (fold_right_sepcon (ConfigDispatch.record_state cfg gv req ++
    ConfigDispatch.record_resources Tsh (Vptr fb Ptrofs.zero) ep err gv req ++ caller_heap req (physical_record_ids phase base saved)) *
    (data_at Tsh (tarray uchar_ptr (6 - ConfigDispatch.width req)) tail
      (field_address0 field_array [ArraySubsc (ConfigDispatch.width req)] (Vptr fb Ptrofs.zero)) *
       (fold_right_sepcon (record_frame cfg gv phase req) * R)))%logic (m_phi jm).
Proof.
  intros Request Other Words Tail Owned. eapply WritevMemory.use_derives; [|exact Owned].
  unfold phase_commit_resources.
  rewrite <- (request_array saved req tail (Vptr fb Ptrofs.zero) Words), <- (request_string_resources saved req Words).
  assert (Fields : full_fields Tsh (Vptr fb Ptrofs.zero) req tail =
    (ConfigDispatch.fields_at Tsh (Vptr fb Ptrofs.zero) req *
     data_at Tsh (tarray uchar_ptr (6 - ConfigDispatch.width req)) tail
       (field_address0 field_array [ArraySubsc (ConfigDispatch.width req)] (Vptr fb Ptrofs.zero)))%logic).
  { exact (ConfigDispatch.fields_prefix_and_tail Tsh (Vptr fb Ptrofs.zero) req tail Tail). }
  rewrite Fields.
  assert (Heap : heap_ids (physical_record_ids phase base saved) = heap_ids (phase_ledger phase base saved)).
  { unfold physical_record_ids, phase_ledger. symmetry. apply before_record_heap. }
  assert (Frame : caller_heap req (physical_record_ids phase base saved) =
    caller_heap req (dispatch_base phase req base ++ map storage saved)).
  { destruct Request; reflexivity. }
  rewrite Heap, <- (VST.msl.seplog.sepcon_assoc (fold_right_sepcon (phase_cells cfg gv phase))
    (heap_ids (phase_ledger phase base saved)) R),
    (record_partition_from_phase cfg gv phase req base saved Request Other), Frame.
  unfold ConfigDispatch.record_resources. rewrite !fold_right_sepcon_app. cbn [fold_right_sepcon].
  cancel.
Qed.

Definition committed_record_resources cfg gv req reply fb saved tail ids ep err R :=
  (saved_slots (Vptr fb Ptrofs.zero) saved tail * (saved_texts saved *
    (ConfigNumber.errno_at ep err * (fold_right_sepcon (record_after_cell cfg gv req reply ++ ConfigDispatch.diagnostic gv req) *
      (heap_ids ids * R)))))%logic.

Lemma reader_rejoins_committed_record cfg gv req reply fb saved tail ids ep err R jm :
  ConfigDispatch.words req = map saved_word saved -> Zlength tail = 6 - ConfigDispatch.width req ->
  (fold_right_sepcon (record_after_cell cfg gv req reply ++ ConfigDispatch.record_resources Tsh (Vptr fb Ptrofs.zero) ep err gv req) *
    (heap_ids ids * (data_at Tsh (tarray uchar_ptr (6 - ConfigDispatch.width req)) tail
      (field_address0 field_array [ArraySubsc (ConfigDispatch.width req)] (Vptr fb Ptrofs.zero)) * R)))%logic (m_phi jm) ->
  committed_record_resources cfg gv req reply fb saved tail ids ep err R (m_phi jm).
Proof.
  intros Words Tail Owned. eapply WritevMemory.use_derives; [|exact Owned].
  unfold committed_record_resources.
  rewrite <- (request_array saved req tail (Vptr fb Ptrofs.zero) Words), <- (request_string_resources saved req Words).
  assert (Fields : full_fields Tsh (Vptr fb Ptrofs.zero) req tail =
    (ConfigDispatch.fields_at Tsh (Vptr fb Ptrofs.zero) req *
     data_at Tsh (tarray uchar_ptr (6 - ConfigDispatch.width req)) tail
       (field_address0 field_array [ArraySubsc (ConfigDispatch.width req)] (Vptr fb Ptrofs.zero)))%logic).
  { exact (ConfigDispatch.fields_prefix_and_tail Tsh (Vptr fb Ptrofs.zero) req tail Tail). }
  rewrite Fields. unfold ConfigDispatch.record_resources. rewrite !fold_right_sepcon_app. cbn [fold_right_sepcon]. cancel.
Qed.

(* The incoming prefix provides the precise handler preconditions. On return,
   the still-live field strings and both slices of the array are reassembled. *)
Theorem fair_reader_commits_saved_record points program call run ep opened log jm k ve te gv b ofs fb
    accepted phase req saved tail base err R n :
  let cfg := Vptr b ofs in
  let field_ptr := Vptr fb Ptrofs.zero in
  let before := physical_record_ids phase base saved in
  let entry := Clight.Callstate (Ctypes.Internal (linked_handler req)) [cfg; field_ptr]
    (handler_cont req cfg fb (commit_cont ve te k)) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  reader_handler_symbols (Clight.globalenv program) gv -> prefix_matches accepted phase -> reader_request phase req ->
  task_other_matches req (base ++ map storage saved) -> ConfigDispatch.words req = map saved_word saved ->
  Forall ConfigDispatch.no_space (map saved_word saved) -> Zlength tail = 6 - ConfigDispatch.width req ->
  heap_matches before jm -> phase_commit_resources cfg gv phase fb saved tail base ep err R (m_phi jm) ->
  reader_number_current call run ep opened log before n entry ->
  exists j reply err' after events,
    let live := before ++ record_added_allocations reply in
    reader_number_current call run ep opened log live j (reader_committed gv reply k ve te (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches live after /\ ConfigDispatch.record_reply_ok req reply /\
    reply_refines_prefix accepted phase req reply /\
    (reply = ConfigDispatch.TaskReply ConfigTask.NoMemory -> failure_seen run) /\
    (forall next, reply_updates_phase phase reply next ->
       reader_transfer b (phase_tasks phase) (phase_tasks next) (m_dry jm) (m_dry after)) /\
    committed_record_resources cfg gv req reply fb saved tail live ep err'
      (fold_right_sepcon (record_frame cfg gv phase req) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Symbols Prefix Request Other Words Spacing Tail Heap Owned Root.
  set (cfg := Vptr b ofs) in *. set (before := physical_record_ids phase base saved) in *.
  pose proof (phase_supplies_handler_frame cfg gv phase req fb saved tail base ep err R jm Request Other Words Tail Owned) as Frame.
  pose proof (physical_record_ids_match_request phase req base saved Request Other) as Ledger.
  assert (Ready : ConfigDispatch.ready req).
  { apply (prefix_supplies_record_preconditions accepted phase req Prefix Request). now rewrite Words. }
  destruct (fair_reader_record_commit points program call run ep opened log jm before k ve te gv b ofs fb accepted phase req
    err _ n Linked Exec Fairly Owner Symbols Prefix Request Ready Ledger Heap Frame Root)
    as (j & reply & err' & after & events & End & Path & FinalHeap & Answer & Refine & Fault & Image & Framed).
  pose proof (reader_rejoins_committed_record cfg gv req reply fb saved tail _ ep err' _ after Words Tail Framed) as Post.
  exists j, reply, err', after, events. exact (conj End (conj Path (conj FinalHeap (conj Answer (conj Refine (conj Fault (conj Image Post))))))).
Qed.

Theorem fair_reader_releases_successful_record points program call run ep opened log jm k ve te gv cfg fb
    accepted phase req reply saved tail base err R n :
  let left := base ++ phase_ids phase in
  let right := record_added_allocations reply in
  let live := physical_record_ids phase base saved ++ right in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  reader_request phase req -> ConfigDispatch.record_reply_ok req reply -> record_report gv reply = None ->
  reply_refines_prefix accepted phase req reply -> PTree.get _fields ve = Some (fb, field_array) -> PTree.get _free ve = None ->
  PTree.get _count te = Some (size_word (Zlength (map storage saved))) -> fields_extent saved tail -> Forall saved_extent saved ->
  heap_matches live jm -> committed_record_resources cfg gv req reply fb saved tail live ep err
    (fold_right_sepcon (record_frame cfg gv phase req) * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log live n (reader_committed gv reply k ve te (m_dry jm)) ->
  exists j next events after temps,
    reply_updates_phase phase reply next /\ prefix_matches (accepted ++ record_words req) next /\
    reader_number_current call run ep opened log (base ++ phase_ids next) j
      (Clight.State linked_reader Sskip (reader_token_cont k) ve temps (m_dry after)) /\
    reader_number_segment run n events j /\ List.length events = List.length saved /\
    PTree.get _count temps = Some (size_word 0) /\ PTree.get _has_config temps = Some (Val.of_bool true) /\
    PTree.get _error temps = Some nullval /\
    (forall id, id <> _count -> id <> _t'12 -> id <> _t'18 ->
      PTree.get id temps = PTree.get id (committed_success_temps te)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches (base ++ phase_ids next) after /\
    (saved_slots (Vptr fb Ptrofs.zero) saved tail * (ConfigNumber.errno_at ep err *
      (fold_right_sepcon (phase_cells cfg gv next) * (heap_ids (base ++ phase_ids next) * R))))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Request Answer Report Refine Fields Shadow Count Slots Extent Heap Owned Current.
  destruct (successful_dispatch_updates_phase gv accepted phase req reply Request Answer Report Refine)
    as (next & Updated & Configured & NextPrefix).
  destruct (record_partition_after_success cfg gv phase req reply next base Request Answer Updated) as (Partition & _).
  pose proof (record_commit_preserves_phase_ledger phase reply next base Updated) as AfterLedger.
  set (left := (base ++ phase_ids phase)%list) in *. set (right := record_added_allocations reply) in *.
  set (live := map storage saved) in *. unfold physical_record_ids in Owned, Current, Heap. fold left live in Owned, Current, Heap.
  set (F := (ConfigNumber.errno_at ep err * (fold_right_sepcon (phase_cells cfg gv next) * R))%logic).
  assert (Release : (ConfigReadCopyStep.copy_slots fb (field_slots live tail) * (saved_texts saved *
    (heap_ids ((left ++ live) ++ right) * F)))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold committed_record_resources, F.
    rewrite <- Partition. rewrite !fold_right_sepcon_app. unfold saved_slots, ConfigReadCopyStep.copy_slots. fold live. cancel. }
  pose proof (committed_fields_release_frame jm fb saved tail left right F Extent Release) as Ready.
  pose proof ConfigReadReleaseStep.linked_reader_cleanup as CleanupSites. rewrite Linked in CleanupSites.
  destruct CleanupSites as (_ & Free). destruct (defmap_callable _ _ _ Free) as (fn & Symbol & Found).
  assert (TempCount : PTree.get _count (committed_success_temps te) = Some (size_word (Zlength live))).
  { unfold committed_success_temps, committed_reply_temps. now rewrite !PTree.gso by discriminate. }
  unfold reader_committed in Current. rewrite Report in Current. destruct Current as (Root & Frame).
  destruct (fair_reader_fields_release points program call run ep opened log linked_reader ve (reader_token_cont k)
    _t'12 _t'18 fb fn live [] tail left right F (committed_success_temps te) jm n Linked Exec Fairly Owner
    ltac:(discriminate) ltac:(discriminate) Fields Shadow Symbol Found ltac:(now rewrite app_nil_r) (saved_field_sizes _ Extent)
    TempCount Heap Ready Root Frame)
    as (j & events & after & temps & Later & End & FinalFrame & In & Out & Seen & EventCount & Zero & Kept & ReleaseImage & AfterHeap & Post).
  rewrite AfterLedger in FinalFrame, AfterHeap.
  exists j, next, events, after, temps.
  refine (conj Updated (conj NextPrefix (conj (conj End FinalFrame) (conj (conj Later (conj In (conj Out Seen)))
    (conj _ (conj Zero (conj _ (conj _ (conj Kept (conj ReleaseImage (conj AfterHeap _))))))))))).
  - rewrite EventCount. unfold live. apply length_map.
  - rewrite Kept by discriminate. apply PTree.gss.
  - rewrite Kept by discriminate. unfold committed_success_temps, committed_reply_temps.
    rewrite PTree.gso by discriminate. apply PTree.gss.
  - eapply WritevMemory.use_derives; [|exact Post]. unfold ConfigReadFieldReleaseStep.field_release_frame, F, saved_slots. fold live.
    rewrite !app_nil_r, AfterLedger. cancel.
Qed.

Definition rejected_record_frame cfg gv phase req lb cb xb buffer capv ctxv log slot fmt R :=
  (data_at Tsh uchar_ptr (buffer_pointer buffer) (Vptr lb Ptrofs.zero) * buffer_at buffer *
   data_at Tsh tulong capv (Vptr cb Ptrofs.zero) * data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) *
   ConfigReadEOF.stderr_cell gv (stderr_pointer log) * StdioToken.stdio_at slot (stderr_pointer log) log *
   cstring Ers (ConfigWords.bytes report_format) (Vptr fmt Ptrofs.zero) *
   (fold_right_sepcon (record_frame cfg gv phase req) * R))%logic.

Theorem fair_reader_cleans_rejected_record points program call run ep opened log jm k te gv cfg lb fb cb xb
    phase req reply saved tail buffer base capv ctxv err stream_cell sb so fmt number slot R n :
  let ge := Clight.globalenv program in
  let ve := ConfigReadStack.reader_stack_env lb fb cb xb in
  let live := physical_record_ids phase (buffer_members buffer ++ base) saved ++ record_added_allocations reply in
  let before := reader_committed gv reply k ve te (m_dry jm) in
  let preserved := rejected_record_frame cfg gv phase req lb cb xb buffer capv ctxv log slot fmt R in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  stderr_owner log = root_pid call -> stderr_pointer log = Vptr sb so ->
  Genv.find_symbol ge _stderr = Some stream_cell -> gv _stderr = Vptr stream_cell Ptrofs.zero ->
  Genv.find_symbol ge linked_report_fmt = Some fmt -> PTree.get _start_line te = Some (Vlong number) ->
  PTree.get _count te = Some (size_word (Zlength (map storage saved))) -> PTree.get _result te = Some (Vint Int.mone) ->
  reader_request phase req -> ConfigDispatch.record_reply_ok req reply -> record_report gv reply <> None ->
  fields_extent saved tail -> Forall saved_extent saved -> buffer_extent buffer ->
  heap_matches live jm -> committed_record_resources cfg gv req reply fb saved tail live ep err preserved (m_phi jm) ->
  reader_number_current call run ep opened log live n before ->
  exists j ret error emitted releases after msg text,
    let log' := after_line_report log number emitted in
    let final_err := match error with None => err | Some e => Int.repr e end in
    record_report gv reply = Some (msg, text) /\ rejects_record reply /\
    reader_number_current call run ep opened log' (base ++ phase_ids phase) j
      (Clight.Returnstate (Vint Int.mone) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n (InputDiagnostic (ProcessDiagnostics.DiagnosticLine (root_pid call)
      (ProcessDiagnostics.line_attempt number emitted)) :: releases) j /\
    List.length releases = S (List.length saved) /\ report_effect (report_bytes number text) ret error emitted /\
    heap_matches (base ++ phase_ids phase) after /\
    (ConfigReadEOF.stderr_cell gv (stderr_pointer log) * StdioToken.stdio_at slot (stderr_pointer log') log' *
     cstring Ers (ConfigWords.bytes report_format) (Vptr fmt Ptrofs.zero) * ConfigNumber.errno_at ep final_err *
     fold_right_sepcon (setup_rejected_cells cfg phase reply ++ parser_literals gv) *
     heap_ids (base ++ phase_ids phase) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner StderrOwner Stream Stderr Cell Format Line Count Result
    Request Answer Reject Extent Sizes Buffer Heap Own Root.
  assert (NoAdded : record_added_allocations reply = []) by (apply (rejected_record_adds_no_allocations gv); exact Reject).
  rewrite NoAdded, app_nil_r in Heap, Own, Root.
  destruct (record_partition_after_rejection cfg gv phase req reply (buffer_members buffer ++ base) saved Request Answer Reject)
    as (Rejected & Partition & _).
  destruct (report_partition cfg gv req reply Answer) as (remainder & Separate).
  destruct (record_report gv reply) as [[msg text]|] eqn:Report; [|contradiction Reject; reflexivity].
  assert (ReadableMessage : (cstring Ers text msg * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold committed_record_resources. rewrite Separate.
    cbn [report_string]. cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (cstring_pointer_test jm Ers text msg VST.msl.seplog.TT readable_Ers ReadableMessage)
    as [(_ & Contra) | (eb & eo & -> & _ & _)]; [discriminate Contra|].
  set (msg := Vptr eb eo) in *. set (fmtp := Vptr fmt Ptrofs.zero) in *.
  assert (Address : ConfigDispatch.record_result gv reply = msg).
  { rewrite <- record_report_pointer, Report. reflexivity. }
  set (ve := ConfigReadStack.reader_stack_env lb fb cb xb) in *.
  set (temps := committed_reply_temps te msg) in *.
  unfold reader_committed in Root. rewrite Report, Address in Root. fold temps in Root.
  destruct Root as (At & Open).
  assert (Error : PTree.get _error temps = Some msg) by apply PTree.gss.
  assert (Line' : PTree.get _start_line temps = Some (Vlong number)) by
    (unfold temps, committed_reply_temps; now rewrite !PTree.gso by discriminate).
  assert (Count' : PTree.get _count temps = Some (size_word (Zlength (map storage saved)))) by
    (unfold temps, committed_reply_temps; now rewrite !PTree.gso by discriminate).
  assert (Result' : PTree.get _result temps = Some (Vint Int.mone)) by
    (unfold temps, committed_reply_temps; now rewrite !PTree.gso by discriminate).
  set (ids := physical_record_ids phase (buffer_members buffer ++ base) saved) in *.
  set (pr := process None ep (Running (Clight.State linked_reader ConfigReadFlow.reader_report
    (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve temps (m_dry jm)))).
  set (rest := (remainder * (fold_right_sepcon (record_frame cfg gv phase req) * R))%logic).
  set (all := map storage saved) in *.
  set (stack := (data_at Tsh field_array (field_slots all tail) (Vptr fb Ptrofs.zero) * owned all *
    data_at Tsh uchar_ptr (buffer_pointer buffer) (Vptr lb Ptrofs.zero) * buffer_at buffer *
    data_at Tsh tulong capv (Vptr cb Ptrofs.zero) * data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero))%logic).
  assert (ReportFrame : line_report_heap_frame Ers pr slot log fmtp msg text err ids
    (ConfigReadEOF.stderr_cell gv (stderr_pointer log) * (stack * rest))%logic (m_phi jm)).
  { assert (Stored : (committed_record_resources cfg gv req reply fb saved tail ids ep err
      (rejected_record_frame cfg gv phase req lb cb xb buffer capv ctxv log slot fmt R)) (m_phi jm)) by exact Own.
    eapply WritevMemory.use_derives; [|exact Stored]. unfold committed_record_resources, rejected_record_frame,
      line_report_heap_frame, report_strings, stack, rest, saved_slots, pr.
    cbn [errno_cell]. rewrite Separate. cbn [report_string].
    fold all fmtp. sep_apply (saved_texts_can_be_released saved Sizes). fold all. cancel; apply VST.msl.seplog.derives_refl. }
  assert (Actual : ids = (((buffer_members buffer ++ (base ++ phase_ids phase)) ++ all) ++ [])%list).
  { unfold ids, physical_record_ids, all. now rewrite app_nil_r, app_assoc. }
  rewrite Actual in Heap, Open, ReportFrame.
  destruct (fair_reader_returns_reported_error points program call run ep opened log jm k temps lb fb cb xb
    gv stream_cell sb so fmt number eb eo Ers text slot err all tail buffer (base ++ phase_ids phase) [] capv ctxv rest n
    Linked Exec Fairly Owner StderrOwner Stream Stderr Cell Format Error Line' Heap readable_Ers Count' Result'
    Extent (saved_field_sizes saved Sizes) Buffer ReportFrame At Open)
    as (j & ret & error & emitted & releases & after & Later & End & FinalFrame & FinalHeap & In & Out & Seen & Freed & Effect & Post).
  rewrite app_nil_r in FinalFrame, FinalHeap, Post.
  exists j, ret, error, emitted, releases, after, msg, text. refine (conj eq_refl (conj Rejected
    (conj (conj End FinalFrame) (conj (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Seen)))
      (conj _ (conj Effect (conj FinalHeap _))))))).
  - rewrite Freed. unfold all. now rewrite length_map.
  - eapply WritevMemory.use_derives; [|exact Post]. unfold line_report_heap_frame, report_strings, pr, rest.
    cbn [errno_cell]. rewrite <- Partition, app_assoc, fold_right_sepcon_app, Separate. cbn [report_string].
    fold fmtp msg. cancel.
Qed.

(* The final copied word takes the actual dispatch branch. The resulting
   request and its heap frame come from the same words the C code loaded. *)
Theorem fair_reader_commits_full_field_array points program call run ep opened log jm k ve te gv b ofs fb
    accepted phase saved fresh expected label tail base err R n :
  let cfg := Vptr b ofs in
  let width := choose_new (Zlength saved) expected (grammar_width phase (saved_word fresh)) in
  let fields := saved ++ [fresh] in
  let temps := advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved) in
  let before := physical_record_ids phase base fields in
  let source := after_reader_field k ve te (Zlength saved) width label (Some (storage fresh)) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  reader_handler_symbols (Clight.globalenv program) gv -> prefix_matches accepted phase -> pending_fields phase saved expected ->
  0 < width -> Zlength fields = width -> Zlength tail = 6 - width -> Forall ConfigDispatch.no_space (map saved_word fields) ->
  PTree.get commit_site ve = None -> PTree.get _fields ve = Some (fb, field_array) -> PTree.get _config te = Some cfg ->
  heap_matches before jm -> phase_commit_resources cfg gv phase fb fields tail base ep err R (m_phi jm) ->
  reader_number_current call run ep opened log before n source ->
  exists j req reply err' after events,
    let live := before ++ record_added_allocations reply in
    reader_request phase req /\ ConfigDispatch.words req = map saved_word fields /\
    PTree.get _count temps = Some (size_word (Zlength (map storage fields))) /\
    reader_number_current call run ep opened log live j (reader_committed gv reply k ve temps (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches live after /\ ConfigDispatch.record_reply_ok req reply /\
    reply_refines_prefix accepted phase req reply /\
    (reply = ConfigDispatch.TaskReply ConfigTask.NoMemory -> failure_seen run) /\
    (forall next, reply_updates_phase phase reply next ->
       reader_transfer b (phase_tasks phase) (phase_tasks next) (m_dry jm) (m_dry after)) /\
    committed_record_resources cfg gv req reply fb fields tail live ep err'
      (fold_right_sepcon (record_frame cfg gv phase req) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Symbols Prefix Pending Positive Full Tail Spacing Local Fields Config Heap Own (Root & Frame).
  set (cfg := Vptr b ofs) in *.
  set (fields := (saved ++ [fresh])%list) in *. set (before := physical_record_ids phase base fields) in *.
  set (temps := advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved)) in *.
  destruct (fair_reader_dispatches_record points program call run ep k ve te (m_dry jm) cfg fb phase saved fresh expected label
    (base ++ map storage fields) n Linked Exec Fairly Root Local Fields Config I Pending Positive Full)
    as (entered & req & Later & Request & Words & Width & Other & At & (In & Out & Libc & _ & Handle & _)).
  assert (Open : reader_open_frame (at_state run entered) opened log before).
  { unfold reader_open_frame. now rewrite Libc, Handle. }
  assert (ArrayTail : Zlength tail = 6 - ConfigDispatch.width req) by lia.
  destruct (fair_reader_commits_saved_record points program call run ep opened log jm k ve temps gv b ofs fb
    accepted phase req fields tail base err R entered Linked Exec Fairly Owner Symbols Prefix Request Other Words Spacing ArrayTail Heap Own
    (conj At Open)) as (j & reply & err' & after & events & End & Path & FinalHeap & Answer & Refine & Fault & Image & Post).
  assert (Start : reader_number_segment run n [] entered) by
    exact (conj Later (conj In (conj Out (ReaderEventsEmpty run n entered)))).
  pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Start Path) as Total.
  exists j, req, reply, err', after, events. refine (conj Request (conj Words (conj _
    (conj End (conj Total (conj FinalHeap (conj Answer (conj Refine (conj Fault (conj Image Post)))))))))).
  unfold temps, advanced_count_temps. rewrite Zlength_map. unfold fields. rewrite Zlength_app, Zlength_cons, Zlength_nil.
  apply PTree.gss.
Qed.
