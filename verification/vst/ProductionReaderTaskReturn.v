From SemFlow Require ProductionInput ProcessInputClose.
From Coq Require Import Lia List Sorting.Permutation Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ConfigClight ConfigHeapCalls ConfigNumber ConfigNumberCall ConfigOwned ConfigReadEndStep ConfigReadStart
  ConfigReadTokenControl ConfigReadCommitStep ConfigRecordDispatchStep MainReadParser ProcessCore ProcessInput ProductionExecution
  ProductionReaderDelay ProductionReaderEntry ProductionReaderField ProductionReaderTaskControl ProductionReaderTaskNumbers
  ProductionConfigImage ProductionReaderImage ProductionReaderTaskId ProductionReaderTaskSearch ProductionReaderTaskCopy ProductionReaderTaskAppend.
From SemFlow Require ConfigDispatch ConfigId ConfigReadCleanup ConfigReadFlow ConfigTask ConfigWords DecimalPrefix
  ProgramLink ProductionDiagnostics Protocol WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition task_failed (r : ConfigTask.Reply) := match r with ConfigTask.Added _ => false | _ => true end.
Definition task_allocations_added (r : ConfigTask.Reply) :=
  match r with ConfigTask.Added t => [ConfigTask.entry_location t] | _ => [] end.

Lemma task_reply_ledger entries other physical reply :
  Permutation physical (other ++ ConfigTask.known_allocations entries) ->
  Permutation (physical ++ task_allocations_added reply)
    (other ++ ConfigTask.known_allocations (ConfigTask.reply_tasks entries reply)).
Proof.
  intro Order. destruct reply as [why | | t]; cbn [task_allocations_added ConfigTask.reply_tasks].
  - now rewrite app_nil_r.
  - now rewrite app_nil_r.
  - unfold ConfigTask.known_allocations. rewrite map_app, app_assoc.
    apply Permutation_app_tail. exact Order.
Qed.
Definition task_failure_expr label len := Evar (config_global label) (tarray tuchar len).
Definition task_failure_site label len k producer value_slot te m :=
  Clight.State linked_task (Sreturn (Some (task_failure_expr label len))) k (task_env producer value_slot) te m.

(* The six diagnostic sites use the same return rule and private frame. *)
Theorem fair_reader_task_returns_literal points program call run ep opened log ids jm gv label len k producer value_slot te pv vv R n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  return_address_matches (Clight.globalenv program) gv label -> PTree.get (config_global label) (task_env producer value_slot) = None ->
  heap_matches ids jm -> (task_cells producer value_slot pv vv * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (task_failure_site label len k producer value_slot te (m_dry jm)) ->
  exists j after,
    reader_number_current call run ep opened log ids j (Clight.Returnstate (gv label) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n [] j /\ heap_matches ids after /\ R (m_phi after).
Proof.
  intros Linked Exec Fairly (b & Found & Ptr) Shadow Heap Own Root.
  assert (Eval : Clight.eval_expr (Clight.globalenv program) (task_env producer value_slot) te (m_dry jm)
    (task_failure_expr label len) (gv label)).
  { unfold task_failure_expr. rewrite Ptr. eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full).
    - now apply eval_Evar_global.
    - apply deref_loc_reference. reflexivity. }
  assert (Cast : Cop.sem_cast (gv label) (typeof (task_failure_expr label len)) (fn_return linked_task) (m_dry jm) = Some (gv label))
    by (rewrite Ptr; reflexivity).
  destruct (task_return_drops_stack _ producer value_slot te k jm ids _ _ pv vv R Eval Cast Heap Own)
    as (after & Steps & Drop & FinalHeap & Post).
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n Linked Exec Fairly Steps Root)
    as (j & End & Segment). exists j, after. exact (conj End (conj Segment (conj FinalHeap Post))).
Qed.

Definition task_id_copy_frame cfg conf entries other gv fb keyword id typ p v ep err R :=
  (fold_right_sepcon (ConfigDispatch.task_state cfg conf entries other gv ++
    ConfigDispatch.record_resources Tsh (Vptr fb Ptrofs.zero) ep err gv
      (ConfigDispatch.AddTask conf entries other keyword id typ p v)) * R)%logic.

Definition task_id_contents id := ConfigTask.canonical_bytes id.
Definition task_id_source id := canonical_pointer (ConfigTask.chars id) (ConfigTask.address id).
Definition task_id_prefix id := ConfigId.raw_prefix Tsh
  (firstn (ConfigId.prefix_length (ConfigTask.chars id)) (ConfigTask.chars id)) (ConfigTask.address id).

Local Lemma task_rejected_duplicate conf entries id typ p v :
  In (task_id_contents id) (map ConfigTask.key entries) ->
  ConfigTask.reply_ok (ConfigDispatch.pa conf) (ConfigDispatch.pb conf) entries id typ p v (ConfigTask.Reject ConfigTask.Duplicate).
Proof. unfold task_id_contents, ConfigTask.reply_ok, ConfigTask.candidate. intros Hit (lane & ord & val & _ & _ & _ & _ & _ & Missing). contradiction. Qed.

Local Lemma appended_reply_ok conf entries id typ p v lane ordinal value a :
  ConfigTask.candidate (ConfigDispatch.pa conf) (ConfigDispatch.pb conf) entries id typ p v lane ordinal value ->
  id_size a = Zlength (task_id_contents id) + 1 ->
  ConfigTask.reply_ok (ConfigDispatch.pa conf) (ConfigDispatch.pb conf) entries id typ p v
    (ConfigTask.Added (appended_task a (task_id_contents id) lane (ConfigDispatch.pa conf) ordinal value)).
Proof. intros Good Size. exists lane, ordinal, value. split; [exact Good |]. repeat split; assumption || reflexivity. Qed.

(* Follow the selected allocation reply and recover the original field text
   after using its canonical suffix as the strdup source. *)
(* A failed duplicate is an actual production fault, not merely a
   choice of the abstract parser reply. *)
Lemma observed_reader_failure run n j es event pid :
  reader_events_between run n j es -> In event es ->
  ProductionInput.reader_reply (ProcessInputClose.ReaderInput event) = Some (pid, ExternalFailed) ->
  failure_seen run.
Proof.
  intros Evidence. induction Evidence as [|lo at_reply hi ev rest who code Bounds Class InRun Tail IH].
  - contradiction.
  - intros [<- | Inside] Failed.
    + rewrite Failed in Class. inversion Class; subst.
      exists at_reply. eexists. exact (conj InRun I).
    + now apply IH.
Qed.

Theorem fair_reader_task_completes_copy points program call run ep opened log jm k producer value_slot te b ofs fb
    conf entries other ids gv keyword id typ p v lane ordinal value old R n :
  let cfg := Vptr b ofs in
  let pa := ConfigDispatch.pa conf in
  let pb := ConfigDispatch.pb conf in
  let cells := task_cells producer value_slot (ConfigTask.vord ordinal) (ConfigTask.vord value) in
  let frame := task_id_copy_frame cfg conf in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_10 -> 1 <= pa <= 8 -> 1 <= pb <= 8 ->
  ConfigTask.candidate pa pb entries id typ p v lane ordinal value ->
  Permutation ids (other ++ ConfigTask.known_allocations entries) ->
  heap_matches ids jm -> PTree.get _config te = Some cfg -> PTree.get _id te = Some (task_id_source id) ->
  PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  (cells * frame entries other gv fb keyword id typ p v ep old R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n
    (Clight.State linked_task task_copy_tail k (task_env producer value_slot) te (m_dry jm)) ->
  exists j answer err after events,
    let final_entries := ConfigTask.reply_tasks entries answer in
    let final_ids := ids ++ task_allocations_added answer in
    reader_number_current call run ep opened log final_ids j
      (Clight.Returnstate (ConfigTask.reply_pointer gv answer) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches final_ids after /\ ConfigTask.reply_ok pa pb entries id typ p v answer /\
    (task_failed answer = false -> reader_transfer b entries final_entries (m_dry jm) (m_dry after)) /\
    (answer = ConfigTask.NoMemory -> failure_seen run) /\
    frame final_entries other gv fb keyword id typ p v ep err R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Address Pa Pb Candidate Order Heap Config Target Lane Owned Root.
  set (cfg := Vptr b ofs) in *. set (pa := ConfigDispatch.pa conf) in *. set (pb := ConfigDispatch.pb conf) in *.
  set (cells := task_cells producer value_slot (ConfigTask.vord ordinal) (ConfigTask.vord value)) in *.
  pose proof (heap_ids_permutation _ _ Order) as LedgerFrame.
  set (ve := task_env producer value_slot) in *. set (src := task_id_source id) in *.
  set (bytes := task_id_contents id) in *.
  set (pr := process None ep (Running (task_copy_request ve te k src (m_dry jm)))).
  assert (Range : 1 <= ordinal <= 8).
  { destruct Candidate as (_ & _ & (_ & L & H) & _). destruct lane; cbn [ConfigTask.producer_count] in H; lia. }
  assert (Room : Zlength entries < 100) by exact (proj1 Candidate).
  assert (Split : ConfigTask.word_at Tsh id = (task_id_prefix id * cstring Tsh bytes src)%logic).
  { apply (normalized_id_exposes_suffix jm _ _ VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Owned]. unfold task_id_copy_frame, ConfigDispatch.task_state, ConfigDispatch.record_resources.
    cbn [ConfigDispatch.words ConfigDispatch.diagnostic map app fold_right_sepcon].
    change (ConfigId.text_at Tsh (ConfigTask.chars id) (ConfigTask.address id)) with (ConfigTask.word_at Tsh id).
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  set (groups := ConfigTask.group_counts pa pb (ConfigDispatch.ca conf) (ConfigDispatch.cb conf) cfg).
  set (keep := (ConfigTask.type_literals gv * ConfigId.id_literals gv * ConfigTask.task_diagnostics gv *
    (ConfigTask.task_fields_at Tsh (Vptr fb Ptrofs.zero) keyword id typ p v *
    (ConfigTask.word_at Tsh keyword * ConfigTask.word_at Tsh typ * ConfigTask.word_at Tsh p * ConfigTask.word_at Tsh v * R)))%logic).
  set (F := (cells * (groups * (ConfigTask.task_table entries cfg *
    (ConfigTask.task_texts entries * (task_id_prefix id * keep)))))%logic).
  assert (CopyFrame : dup_resources Tsh src bytes pr old ids F (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold task_id_copy_frame, ConfigDispatch.task_state,
      ConfigDispatch.record_resources, ConfigDispatch.fields_at, ConfigHeapCalls.dup_resources, F, keep.
    cbn [ConfigDispatch.words ConfigDispatch.diagnostic ConfigDispatch.width map app fold_right_sepcon].
    unfold pr; cbn [errno_cell]. rewrite Split, <- LedgerFrame. fold cfg pa pb groups. unfold ConfigTask.task_fields_at. cancel. }
  destruct (fair_reader_task_copy points program call run ep opened log ids jm k ve te src bytes old F n
    Linked Exec Fairly Owner Target eq_refl Heap CopyFrame Root)
    as (copied & selected & copied_mem & err & AtCopy & CopyPath & Text & Copied & CopyHeap & CopyPost).
  set (e := InputMemory (root_pid call) (DuplicateReaderAllocation ids selected)) in *.
  destruct selected as [a|].
  - set (added := appended_task a bytes lane pa ordinal value) in *.
    set (ids' := (ids ++ [a])%list).
    assert (Ledger : ConfigTask.duplicate_allocations ids (Some a) = ids') by reflexivity.
    pose proof (heap_ids_permutation _ _ (task_reply_ledger entries other ids (ConfigTask.Added added) Order)) as NextLedger.
    rewrite Ledger in AtCopy, CopyHeap, CopyPost.
    set (AfterCopy := (cstring Tsh bytes (id_pointer a) * (ConfigTask.task_texts entries *
      (heap_ids ids' * (ConfigNumber.errno_at ep err * (ConfigTask.word_at Tsh id * keep)))))%logic).
    assert (Frame : (cells * (groups * (ConfigTask.task_table entries cfg * AfterCopy)))%logic (m_phi copied_mem)).
    { eapply WritevMemory.use_derives; [|exact CopyPost]. unfold AfterCopy, dup_resources, F.
      cbn [ConfigTask.duplicate_content]. unfold pr; cbn [errno_cell]. rewrite Split. cancel. }
    set (temps := task_copy_temps te (Some a)) in *.
    assert (Cfg' : PTree.get _config temps = Some cfg) by (unfold temps, task_copy_temps; now rewrite !PTree.gso by discriminate).
    assert (Lane' : PTree.get _type temps = Some (ConfigTask.vord (ConfigTask.lane_index lane))) by
      (unfold temps, task_copy_temps; now rewrite !PTree.gso by discriminate).
    assert (Copy' : PTree.get _copy temps = Some (id_pointer a)) by apply PTree.gss.
    destruct (task_append_returns program copied_mem ids' producer value_slot temps k b ofs entries a bytes lane pa pb
      (ConfigDispatch.ca conf) (ConfigDispatch.cb conf) ordinal value AfterCopy Linked Pa Range Room Cfg' Lane' Copy' CopyHeap Frame)
      as (after & Steps & Publish & FinalHeap & Post).
    destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids' _ _ copied
      Linked Exec Fairly Steps AtCopy) as (j & End & Suffix).
    exists j, (ConfigTask.Added added), err, after, ([e] ++ []). cbn [ConfigTask.reply_tasks ConfigTask.reply_pointer task_allocations_added].
    assert (NotFailure : ConfigTask.Added added = ConfigTask.NoMemory -> failure_seen run) by discriminate.
    refine (conj End (conj (ProductionReaderDelay.reader_number_append run n copied j [e] [] CopyPath Suffix)
      (conj FinalHeap (conj (appended_reply_ok conf entries id typ p v lane ordinal value a Candidate (proj1 Copied))
        (conj (fun _ => reader_image_append b entries added _ _ _ (Text a eq_refl) Publish) (conj NotFailure _)))))).
    eapply WritevMemory.use_derives; [|exact Post]. unfold task_id_copy_frame, ConfigDispatch.task_state,
      ConfigDispatch.record_resources, ConfigDispatch.fields_at, keep, AfterCopy.
    cbn [ConfigDispatch.words ConfigDispatch.diagnostic ConfigDispatch.width map app fold_right_sepcon].
    rewrite ConfigTask.task_texts_app. cbn [ConfigTask.task_texts fold_right_sepcon map].
    change (ConfigTask.entry_text added) with (cstring Tsh bytes (id_pointer a)).
    fold added. cbn [ConfigTask.reply_tasks task_allocations_added] in NextLedger.
    rewrite <- NextLedger. change (ConfigTask.entry_location added) with a.
    fold cfg pa pb groups ids'. unfold keep, ConfigTask.task_fields_at. cancel.
  - cbn [ConfigTask.duplicate_allocations ConfigTask.duplicate_content] in CopyPost.
    assert (Frame : (cells * task_id_copy_frame cfg conf entries other gv fb keyword id typ p v ep err R)%logic (m_phi copied_mem)).
    { eapply WritevMemory.use_derives; [|exact CopyPost]. unfold task_id_copy_frame, ConfigDispatch.task_state,
        ConfigDispatch.record_resources, ConfigDispatch.fields_at, dup_resources, F, keep.
      cbn [ConfigDispatch.words ConfigDispatch.diagnostic ConfigDispatch.width map app fold_right_sepcon].
      unfold pr; cbn [errno_cell]. rewrite Split, <- LedgerFrame. fold cfg pa pb groups. unfold ConfigTask.task_fields_at. cancel. }
    destruct (fair_reader_task_returns_literal points program call run ep opened log ids copied_mem gv ___stringlit_10 24
      (Clight.Kseq task_append_tail k) producer value_slot (task_copy_temps te None) _ _ _ copied
      Linked Exec Fairly Address eq_refl CopyHeap Frame AtCopy) as (j & after & End & Suffix & FinalHeap & Post).
    exists j, ConfigTask.NoMemory, err, after, ([e] ++ []).
    cbn [ConfigTask.reply_tasks task_allocations_added]. rewrite app_nil_r.
    refine (conj End (conj (ProductionReaderDelay.reader_number_append run n copied j [e] [] CopyPath Suffix)
      (conj FinalHeap (conj _ (conj _ (conj _ Post)))))).
    + now exists lane, ordinal, value.
    + intro Eq. discriminate Eq.
    + intros _. eapply observed_reader_failure; [exact (proj2 (proj2 (proj2 CopyPath))) | now left | reflexivity].
Qed.

Definition task_handler_return_post call run ep opened log k cfg conf entries other ids gv fb keyword id typ p v R n b m :=
  exists j answer err after events,
    let final_entries := ConfigTask.reply_tasks entries answer in
    let final_ids := ids ++ task_allocations_added answer in
    reader_number_current call run ep opened log final_ids j
      (Clight.Returnstate (ConfigTask.reply_pointer gv answer) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ heap_matches final_ids after /\
    ConfigTask.reply_ok (ConfigDispatch.pa conf) (ConfigDispatch.pb conf) entries id typ p v answer /\
    (answer = ConfigTask.NoMemory -> failure_seen run) /\
    (task_failed answer = false -> reader_transfer b entries final_entries m (m_dry after)) /\
    task_id_copy_frame cfg conf final_entries other gv fb keyword id typ p v ep err R (m_phi after).

Definition task_handler_symbols ge gv :=
  (forall why, return_address_matches ge gv (ConfigTask.rejection_literal why)) /\
  return_address_matches ge gv ___stringlit_10 /\ return_address_matches ge gv ___stringlit_4 /\
  return_address_matches ge gv ___stringlit_5 /\ return_address_matches ge gv ___stringlit_1 /\
  return_address_matches ge gv ___stringlit_2.

Theorem fair_reader_task_returns points program call run ep opened log jm k b ofs fb
    conf entries other ids gv keyword id typ p v old R n :
  let cfg := Vptr b ofs in
  let req := ConfigDispatch.AddTask conf entries other keyword id typ p v in
  let frame := task_id_copy_frame cfg conf entries other gv fb keyword id typ p v ep in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  task_handler_symbols (Clight.globalenv program) gv -> ConfigDispatch.ready req ->
  Permutation ids (other ++ ConfigTask.known_allocations entries) -> heap_matches ids jm -> frame old R (m_phi jm) ->
  reader_number_current call run ep opened log ids n
    (Clight.Callstate (Ctypes.Internal linked_task) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm)) ->
  task_handler_return_post call run ep opened log k cfg conf entries other ids gv fb keyword id typ p v R n b (m_dry jm).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner (Diagnostic & NoMem & LitA & LitB & LitZero & LitDigit)
    (Pa & Pb & Ca & Cb & Bounds & EntryExtent & PSpace & VSpace) Order Heap Owned Root.
  set (cfg := Vptr b ofs) in *.
  pose proof (heap_ids_permutation _ _ Order) as LedgerFrame.
  set (frame := fun e => task_id_copy_frame cfg conf entries other gv fb keyword id typ p v ep e R) in *.
  set (pa := ConfigDispatch.pa conf) in *. set (pb := ConfigDispatch.pb conf) in *.
  set (groups := ConfigTask.group_counts pa pb (ConfigDispatch.ca conf) (ConfigDispatch.cb conf) cfg).
  set (table := ConfigTask.task_table entries cfg).
  set (literals := (ConfigTask.type_literals gv * ConfigId.id_literals gv * ConfigTask.task_diagnostics gv)%logic).
  set (typed := (ConfigTask.task_texts entries * heap_ids ids * literals * R)%logic).
  Local Ltac task_frame :=
    unfold task_id_copy_frame, ConfigDispatch.task_state, ConfigDispatch.record_resources, ConfigDispatch.fields_at,
      task_type_owned, task_numeric_frame, ConfigTask.task_fields_at;
    cbn [ConfigDispatch.words ConfigDispatch.diagnostic ConfigDispatch.width map app fold_right_sepcon].
  assert (finish_rejected : forall stage km t producer value_slot (pv vv : val) pos why size err events,
    Clight.call_cont km = Clight.call_cont k ->
    ConfigTask.reply_ok pa pb entries id typ p v (ConfigTask.Reject why) ->
    reader_number_segment run n events pos -> heap_matches ids stage ->
    (task_cells producer value_slot pv vv * frame err)%logic (m_phi stage) ->
    reader_number_current call run ep opened log ids pos
      (task_failure_site (ConfigTask.rejection_literal why) size km producer value_slot t (m_dry stage)) ->
    task_handler_return_post call run ep opened log k cfg conf entries other ids gv fb keyword id typ p v R n b (m_dry jm)).
  { intros stage km t producer value_slot pv vv pos why size err events Kont Invalid Trace Ledger Own At.
    assert (NoShadow : PTree.get (config_global (ConfigTask.rejection_literal why)) (task_env producer value_slot) = None)
      by (destruct why; reflexivity).
    destruct (fair_reader_task_returns_literal points program call run ep opened log ids stage gv _ size km producer value_slot t pv vv
      (frame err) pos Linked Exec Fairly (Diagnostic why) NoShadow Ledger Own At)
      as (j & after & End & Suffix & FinalHeap & Post).
    unfold task_handler_return_post. rewrite Kont in End. exists j, (ConfigTask.Reject why), err, after, (events ++ []).
    cbn [ConfigTask.reply_tasks task_allocations_added]. rewrite app_nil_r.
    assert (NotFailure : ConfigTask.Reject why = ConfigTask.NoMemory -> failure_seen run) by discriminate.
    refine (conj End (conj (ProductionReaderDelay.reader_number_append run n pos j events [] Trace Suffix)
      (conj FinalHeap (conj Invalid (conj NotFailure (conj _ Post)))))). intro Eq. discriminate Eq. }
  set (header_keep := (ConfigTask.table_used entries cfg * ConfigTask.table_unused entries cfg * groups *
    (ConfigTask.task_texts entries * heap_ids ids * ConfigId.id_literals gv * ConfigTask.task_diagnostics gv *
       (ConfigNumber.errno_at ep old * ConfigTask.word_at Tsh keyword * ConfigTask.word_at Tsh id *
        ConfigTask.word_at Tsh p * ConfigTask.word_at Tsh v * R)))%logic).
  assert (Header : task_type_owned fb keyword id typ p v gv (task_count Tsh (Zlength entries) cfg * header_keep)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold frame, header_keep.
    task_frame. unfold ConfigTask.task_table. rewrite <- LedgerFrame. fold cfg pa pb groups. cancel. }
  destruct (fair_reader_task_header points program call run ep opened log ids jm k b ofs fb keyword id typ p v gv (Zlength entries)
    header_keep n Linked Exec Fairly Owner LitA LitB Bounds Heap Header Root)
    as (header_pos & producer & value_slot & header_mem & te & header & AtHeader & HeaderPath & HeaderAnswer & HeaderImage & HeaderHeap & HeaderPost & Cfg & Fields).
  assert (HeaderFrame : (task_cells producer value_slot Vundef Vundef * frame old)%logic (m_phi header_mem)).
  { eapply WritevMemory.use_derives; [|exact HeaderPost]. unfold frame, header_keep.
    task_frame. unfold ConfigTask.task_table. rewrite <- LedgerFrame. fold cfg pa pb groups. cancel. }
  destruct header as [| |lane].
  - eapply (finish_rejected header_mem (Clight.Kseq (Ssequence task_type_a task_number_tail) k) te producer value_slot Vundef Vundef header_pos ConfigTask.TooMany 15 old);
      try solve [reflexivity | eassumption].
    cbn [task_header_evidence] in HeaderAnswer. intros (? & ? & ? & Bad & _). lia.
  - eapply (finish_rejected header_mem (task_type_k k) te producer value_slot Vundef Vundef header_pos ConfigTask.BadType 18 old);
      try solve [reflexivity | eassumption].
    cbn [task_header_evidence] in HeaderAnswer. intros (l & ? & ? & _ & Typ & _). destruct l; tauto.
  - cbn [task_header_evidence] in HeaderAnswer. destruct HeaderAnswer as (Room & Typ & Lane).
    set (number_keep := (table * (typed * (ConfigTask.word_at Tsh keyword * ConfigTask.word_at Tsh id * ConfigTask.word_at Tsh typ)))%logic).
    assert (NumFrame : (task_cells producer value_slot Vundef Vundef *
      task_numeric_frame fb keyword id typ p v ep old (groups * number_keep)%logic)%logic (m_phi header_mem)).
    { eapply WritevMemory.use_derives; [|exact HeaderFrame]. unfold frame, number_keep, typed, literals.
      task_frame. rewrite <- LedgerFrame. fold cfg pa pb groups table. cancel. }
    destruct (fair_reader_task_numbers points program call run ep opened log ids header_mem k te producer value_slot b ofs fb
      keyword id typ p v pa pb (ConfigDispatch.ca conf) (ConfigDispatch.cb conf) lane old number_keep header_pos
      Linked Exec Fairly Owner Pa Pb HeaderHeap PSpace VSpace Cfg Fields Lane NumFrame AtHeader)
      as (num_pos & ord & val & nte & num_mem & err & AtNumbers & NumPath & Ord & Val & NumImage & NumHeap & NumPost & NCfg & NFields & NLane).
    pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ HeaderPath NumPath) as PathToNumbers.
    assert (NumOwned : (task_cells producer value_slot (number_written Vundef ord) (number_written Vundef val) * frame err)%logic (m_phi num_mem)).
    { eapply WritevMemory.use_derives; [|exact NumPost]. unfold frame, number_keep, typed, literals.
      task_frame. rewrite <- LedgerFrame. fold cfg pa pb groups table. cancel. }
    assert (SameLane : forall other_lane, ConfigTask.word_bytes typ = ConfigTask.lane_token other_lane -> other_lane = lane).
    { intros other_lane H. apply ConfigTask.token_lane_unique. now rewrite <- H, Typ. }
    destruct ord as [ordinal|], val as [value|]; cbn [number_outcome number_written] in *.
    2: { eapply (finish_rejected num_mem (Clight.Kseq task_id_tail k) nte producer value_slot (ConfigTask.vord ordinal) Vundef num_pos ConfigTask.BadNumbers 26 err);
        try solve [reflexivity | eassumption].
      intros (l & o & bad & _ & _ & _ & Found & _). exact (Val bad Found). }
    2: discriminate Val.
    2: { eapply (finish_rejected num_mem (Clight.Kseq task_value_tail k) nte producer value_slot Vundef Vundef num_pos ConfigTask.BadNumbers 26 err);
        try solve [reflexivity | eassumption].
      intros (l & o & bad & _ & T & Found & _). rewrite (SameLane l T) in Found. exact (Ord o Found). }
    cbn [task_numbers_exit] in AtNumbers.
    set (ve := task_env producer value_slot) in *.
    set (cells := task_cells producer value_slot (ConfigTask.vord ordinal) (ConfigTask.vord value)) in *.
    set (id_keep := (cells * table * groups * ConfigTask.task_texts entries * heap_ids ids *
      ConfigTask.type_literals gv * ConfigTask.task_diagnostics gv * ConfigNumber.errno_at ep err *
      ConfigTask.word_at Tsh keyword * ConfigTask.word_at Tsh typ * ConfigTask.word_at Tsh p * ConfigTask.word_at Tsh v * R)%logic).
    assert (IdFrame : (ConfigId.text_at Tsh (ConfigTask.chars id) (ConfigTask.address id) *
      (ConfigTask.task_fields_at Tsh (Vptr fb Ptrofs.zero) keyword id typ p v * (ConfigId.id_literals gv * id_keep)))%logic (m_phi num_mem)).
    { eapply WritevMemory.use_derives; [|exact NumOwned]. unfold frame, id_keep.
      task_frame. rewrite <- LedgerFrame. fold cfg pa pb groups table cells. unfold ConfigId.text_at. unfold ConfigTask.word_at, ConfigTask.word_bytes. unfold cells, ConfigTask.vord. cancel. }
    destruct (fair_reader_task_id points program call run ep opened log ids num_mem k ve nte fb keyword id typ p v gv id_keep num_pos
      Linked Exec Fairly Owner LitZero LitDigit eq_refl NFields IdFrame AtNumbers) as (id_pos & AtId & IdPath & IdOk).
    pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ PathToNumbers IdPath) as PathToId.
    set (valid := ConfigId.accepted (ConfigId.canonical (ConfigTask.chars id))) in *.
    set (ite := task_id_temps nte (ConfigTask.address id) (ConfigId.answer (ConfigTask.chars id) (ConfigTask.address id))) in *.
    destruct valid eqn:Valid.
    2: { eapply (finish_rejected num_mem (Clight.Kseq task_search k) ite producer value_slot _ _ id_pos ConfigTask.BadId 43 err);
        try solve [reflexivity | eassumption].
      intros (l & o & x & _ & _ & _ & _ & Pos & _). apply IdOk in Pos. discriminate. }
    assert (Positive : ConfigTask.positive id) by (apply IdOk; reflexivity).
    set (src := task_id_source id). set (bytes := task_id_contents id).
    assert (AtSource : PTree.get _id ite = Some src).
    { unfold ite, task_id_temps, src, task_id_source, ConfigId.answer. rewrite PTree.gss. unfold valid in Valid. now rewrite Valid. }
    assert (IdCfg : PTree.get _config ite = Some cfg) by (unfold ite, task_id_temps; now rewrite !PTree.gso by discriminate).
    assert (IdLane : PTree.get _type ite = Some (ConfigTask.vord (ConfigTask.lane_index lane))) by
      (unfold ite, task_id_temps; now rewrite !PTree.gso by discriminate).
    assert (Split : ConfigTask.word_at Tsh id = (task_id_prefix id * cstring Tsh bytes src)%logic).
    { eapply (normalized_id_exposes_suffix num_mem _ _ _). exact IdFrame. }
    assert (SearchFrame : task_search_resources cfg entries src bytes VST.msl.seplog.TT (m_phi num_mem)).
    { eapply WritevMemory.use_derives; [|exact IdFrame]. unfold task_search_resources, id_keep.
      change (ConfigId.text_at Tsh (ConfigTask.chars id) (ConfigTask.address id)) with (ConfigTask.word_at Tsh id).
      rewrite Split. fold table. cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    destruct (fair_reader_task_search points program call run ep opened log ids num_mem k ve ite b ofs entries src bytes _ id_pos
      Linked Exec Fairly Owner eq_refl IdCfg AtSource (proj2 Bounds) SearchFrame AtId)
      as (search_pos & ste & found & AtSearch & SearchPath & SCfg & SId & SLane & Found).
    pose proof (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ PathToId SearchPath) as PathToSearch.
    destruct found as [hit|].
    { eapply (finish_rejected num_mem (task_search_body_k k) ste producer value_slot _ _ search_pos ConfigTask.Duplicate 18 err);
        try solve [reflexivity | eassumption]. apply task_rejected_duplicate.
      destruct Found as (Index & _ & Key). fold bytes. rewrite <- Key. apply in_map. apply Znth_In. exact Index. }
    assert (Candidate : ConfigTask.candidate pa pb entries id typ p v lane ordinal value).
    { unfold ConfigTask.candidate. repeat (split; [assumption |]). exact Found. }
    destruct (fair_reader_task_completes_copy points program call run ep opened log num_mem k producer value_slot ste b ofs fb
      conf entries other ids gv keyword id typ p v lane ordinal value err R search_pos Linked Exec Fairly Owner NoMem Pa Pb Candidate Order
      NumHeap SCfg SId ltac:(now rewrite SLane, IdLane) NumOwned AtSearch)
      as (j & answer & final_err & after & events & End & CopyPath & FinalHeap & Answer & Images & Fault & Post).
    unfold task_handler_return_post. exists j, answer, final_err, after.
    eexists. refine (conj End (conj (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ PathToSearch CopyPath)
      (conj FinalHeap (conj Answer (conj Fault (conj _ Post)))))).
    intro Success. eapply reader_transfer_join; [|exact (Images Success)].
    apply reader_image_frame. exact (image_join _ _ _ HeaderImage NumImage).
Qed.

Definition task_rejection_message why := match why with
  | ConfigTask.TooMany => "too many tasks"%string
  | ConfigTask.BadType => "invalid task type"%string
  | ConfigTask.BadNumbers => "invalid producer or value"%string
  | ConfigTask.BadId => "task ID must be a positive decimal integer"%string
  | ConfigTask.Duplicate => "duplicate task ID"%string
  end.

Local Lemma task_retains_diagnostic cfg conf entries other gv fb keyword id typ p v ep err R after why :
  task_id_copy_frame cfg conf entries other gv fb keyword id typ p v ep err R (m_phi after) ->
  (ConfigTask.literal_text gv (ConfigTask.rejection_literal why) (task_rejection_message why) * VST.msl.seplog.TT)%logic (m_phi after).
Proof.
  intro Owned. eapply WritevMemory.use_derives; [|exact Owned].
  unfold task_id_copy_frame, ConfigDispatch.task_state, ConfigTask.task_diagnostics.
  destruct why; cbn [app fold_right_sepcon ConfigTask.rejection_literal task_rejection_message];
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
Qed.

(* Completes the dispatch continuation in the same execution. The caller
   receives the actual live allocation list and the entire field array. *)
Theorem fair_reader_task_checks_result points program call run ep opened log jm b ofs fb k ve te
    conf entries other ids gv keyword id typ p v old R n :
  let cfg := Vptr b ofs in
  let req := ConfigDispatch.AddTask conf entries other keyword id typ p v in
  let entry := Clight.Callstate (Ctypes.Internal linked_task) [cfg; Vptr fb Ptrofs.zero]
    (handler_cont req cfg fb (commit_cont ve te k)) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  task_handler_symbols (Clight.globalenv program) gv -> ConfigDispatch.ready req ->
  Permutation ids (other ++ ConfigTask.known_allocations entries) -> heap_matches ids jm ->
  (fold_right_sepcon (ConfigDispatch.record_state cfg gv req ++ ConfigDispatch.record_resources Tsh (Vptr fb Ptrofs.zero) ep old gv req) * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n entry ->
  exists j answer err after events,
    let reply := ConfigDispatch.TaskReply answer in
    let final_ids := ids ++ task_allocations_added answer in
    let final := if task_failed answer then Clight.State MainReadParser.linked_reader ConfigReadFlow.reader_report
      (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve (committed_reply_temps te (ConfigDispatch.record_result gv reply)) (m_dry after)
    else Clight.State MainReadParser.linked_reader record_release (reader_token_cont k) ve
      (committed_success_temps te) (m_dry after) in
    reader_number_current call run ep opened log final_ids j final /\
    reader_number_segment run n events j /\ heap_matches final_ids after /\ ConfigDispatch.record_reply_ok req reply /\
    (answer = ConfigTask.NoMemory -> failure_seen run) /\
    (task_failed answer = false -> reader_transfer b entries (ConfigTask.reply_tasks entries answer) (m_dry jm) (m_dry after)) /\
    (fold_right_sepcon (ConfigDispatch.final_record_state cfg gv req reply ++
      ConfigDispatch.record_resources Tsh (Vptr fb Ptrofs.zero) ep err gv req) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Symbols Ready Order Heap Owned Root.
  set (cfg := Vptr b ofs) in *. set (req := ConfigDispatch.AddTask conf entries other keyword id typ p v) in *.
  set (kont := handler_cont req cfg fb (commit_cont ve te k)) in *.
  destruct (fair_reader_task_returns points program call run ep opened log jm kont b ofs fb conf entries other ids gv keyword id typ p v
    old R n Linked Exec Fairly Owner Symbols Ready Order Heap Owned Root)
    as (returned & answer & err & after & events & (AtReturn & Open) & Segment & FinalHeap & Answer & Fault & Image & Post).
  set (reply := ConfigDispatch.TaskReply answer).
  assert (Reply : ConfigDispatch.record_reply_ok req reply) by exact Answer.
  assert (Addresses : handler_reply_addresses (Clight.globalenv program) gv reply).
  { destruct Symbols as (Reject & NoMem & _). unfold reply. destruct answer as [why | | task];
      cbn [handler_reply_addresses ConfigTask.reply_pointer].
    - destruct (Reject why) as (b' & _ & ->). now left.
    - destruct NoMem as (b' & _ & ->). now left.
    - now right. }
  assert (Pointer : pointer_test (m_dry after) (ConfigDispatch.record_result gv reply) (task_failed answer)).
  { unfold reply. destruct answer as [why | | task]; cbn [ConfigDispatch.record_result ConfigTask.reply_pointer task_failed].
    - eapply (cstring_pointer_test after Ers (ConfigWords.bytes (task_rejection_message why)) _ VST.msl.seplog.TT).
      + apply readable_Ers.
      + eapply (task_retains_diagnostic _ _ _ _ _ _ _ _ _ _ _ _ _ _ after why Post).
    - eapply (cstring_pointer_test after Ers (ConfigWords.bytes "cannot allocate task ID"%string) _ VST.msl.seplog.TT).
      + apply readable_Ers.
      + eapply WritevMemory.use_derives; [|exact Post].
        unfold task_id_copy_frame, ConfigDispatch.task_state, ConfigTask.task_diagnostics, ConfigTask.literal_text.
        cbn [app fold_right_sepcon]. cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _).
    - left. exact (conj eq_refl eq_refl). }
  destruct (fair_reader_checks_handler_reply points program call run ep gv req reply cfg fb k ve te (m_dry after)
    (task_failed answer) returned Linked Exec Fairly Reply Addresses Pointer AtReturn)
    as (j & End & Final & In & Out & Libc & _ & Handle & _).
  exists j, answer, err, after, (events ++ []). fold reply. split.
  - split; [exact Final |]. unfold reader_open_frame. now rewrite Libc, Handle.
  - split.
    + eapply ProductionReaderDelay.reader_number_append; [exact Segment |].
      exact (conj End (conj In (conj Out (ReaderEventsEmpty run returned j)))).
    + exact (conj FinalHeap (conj Reply (conj Fault (conj Image Post)))).
Qed.
