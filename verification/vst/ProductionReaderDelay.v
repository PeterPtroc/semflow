From Coq Require Import Lia List Strings.String.
From VST.floyd Require Import proofauto unfold_data_at.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigActors ConfigOwned ConfigDelay ConfigDelayNumbers ConfigDelaySearch ConfigCompareMemory ConfigHeapCalls ConfigNumber ConfigNumberCall
  ConfigReadCommitStep ConfigReadStart ConfigReadTokenControl ConfigRecordDispatchStep
  ProcessCore ProductionExecution ProductionReaderEntry ProductionReaderCompare ProductionReaderField ProductionReaderNumber ProductionSingleRoot.
From SemFlow Require ClightStackInit ConfigDispatch ConfigReadCleanup ConfigReadFlow ConfigTask ConfigWords DecimalPrefix
  MainReadParser ProgramLink ProcessInput ProductionDiagnostics ConfigLibc ConfigReadStack Input ScalarArray ScalarStore
  ScalarFieldStore WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Definition reader_number_current call run ep opened log ids n st :=
  single_root call ep st (at_state run n) /\ reader_open_frame (at_state run n) opened log ids.

Definition reader_number_segment run n events j :=
  (n <= j)%nat /\ disk_input (at_state run j) = disk_input (at_state run n) /\
  disk_output (at_state run j) = disk_output (at_state run n) /\ reader_events_between run n j events.

Local Lemma reader_number_ordinary program ext call run ep opened log ids s t n :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ClightStackInit.ordinary_steps (Clight.globalenv program) s t ->
  reader_number_current call run ep opened log ids n s ->
  exists j, reader_number_current call run ep opened log ids j t /\ reader_number_segment run n [] j.
Proof.
  intros Linked Exec Fairly Steps [Root Framed].
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Steps n Root)
    as (j & End & Final & In & Out & Libc & _ & Handle & _).
  exists j. split; [split; [exact Final |] |].
  - unfold reader_open_frame. now rewrite Libc, Handle.
  - exact (conj End (conj In (conj Out (ReaderEventsEmpty run n j)))).
Qed.

Local Lemma reader_number_append run n middle j es fs :
  reader_number_segment run n es middle -> reader_number_segment run middle fs j ->
  reader_number_segment run n (es ++ fs) j.
Proof.
  intros (Later & In & Out & FirstEvents) (End & FinalIn & FinalOut & FinalEvents).
  split; [lia |]. split; [exact (eq_trans FinalIn In) |]. split; [exact (eq_trans FinalOut Out) |].
  eapply reader_events_append with (middle := middle); [lia | exact FirstEvents | exact FinalEvents].
Qed.

Theorem fair_reader_delay_numbers points program call run ep opened log ids jm k cfg fb fields width sh start work old R :
  let entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> 4 <= width <= 6 -> Zlength fields = width ->
  Znth 2 fields = ConfigTask.address start -> Znth 3 fields = ConfigTask.address work -> readable_share sh ->
  DecimalPrefix.token_has_no_space (ConfigTask.chars start) -> DecimalPrefix.token_has_no_space (ConfigTask.chars work) ->
  delay_number_frame sh fb width fields start work ep old R (m_phi jm) ->
  forall n, single_root call ep entry (at_state run n) -> reader_open_frame (at_state run n) opened log ids ->
  exists j sr wr err sb wb te after,
    (n < j)%nat /\ single_root call ep
      (delay_number_site (delay_results_bad sr wr) k (delay_env sb wb) te (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log ids /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j (delay_number_events (root_pid call) sr) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome (ConfigTask.chars start) 0 3000 sr /\ after_start work sr wr /\
    (delay_cells sb wb sr wr * delay_number_frame sh fb width fields start work ep err R)%logic (m_phi after) /\
    PTree.get _config te = Some cfg /\ PTree.get _fields te = Some (Vptr fb Ptrofs.zero).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Width Len Start Work Read StartSpace WorkSpace Own n Root Framed.
  assert (Limits : int_range 0 /\ int_range 3000) by (unfold int_range; split; rep_lia).
  destruct Limits as [Low High].
  unshelve epose proof (delay_number_fields_compose program (root_pid call) ep ids jm k cfg fb fields width sh start work old R
    image_frame nat (reader_number_current call run ep opened log ids) (reader_number_segment run) (fun _ _ H => H) image_join
    (fun s t pos => reader_number_ordinary program _ call run ep opened log ids s t pos Linked Exec Fairly)
    (reader_number_append run) _ Heap Width Len Start Work Read StartSpace WorkSpace Own n (conj Root Framed)) as Reaches.
  { intros memory ve te cont i temp result slot out token src err frame pos MemHeap Index AtMost Size Field
      Fields NoShadow Slot CanRead Spacing Owned (At & Handle & Open & Log & Alloc).
    destruct (fair_reader_record_number_at_field points program call run ep opened log memory ids linked_delay ve te cont
      fb fields width i temp result slot out 0 3000 sh token src err Vundef frame pos Linked Exec Fairly
      At Handle Open Owner Log Alloc MemHeap Index AtMost Size Field Fields NoShadow Slot CanRead Spacing Low High Owned)
      as (reply & j & answer & err' & after & Bounds & Seen & Final & FinalOpen & FinalLog & FinalAlloc & In & Out
        & FinalHandle & Image & FinalHeap & Answer & Resources).
    exists j, answer, err', after. split.
    - split; [lia |]. split; [exact In |]. split; [exact Out |].
      eapply ReaderEventsCons with (at_reply := reply); [exact Bounds | reflexivity | exact Seen | constructor].
    - split; [split; [exact Final | exact (conj FinalHandle (conj FinalOpen (conj FinalLog FinalAlloc)))] |].
      exact (conj Image (conj FinalHeap (conj Answer Resources))). }
  destruct Reaches as (j & sr & wr & err & sb & wb & te & after & (Later & In & Out & Seen) & (At & FinalFrame) & Resources).
  assert (Strict : (n < j)%nat).
  { unfold delay_number_events in Seen. inversion Seen; lia. }
  exists j, sr, wr, err, sb, wb, te, after.
  exact (conj Strict (conj At (conj FinalFrame (conj In (conj Out (conj Seen Resources)))))).
Qed.

Theorem fair_reader_delay_rejects_bad_numbers points program call run ep opened log ids jm k cfg fb fields width sh actors
    target start work old R :
  let entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> 4 <= width <= 6 -> Zlength fields = width ->
  Znth 2 fields = ConfigTask.address start -> Znth 3 fields = ConfigTask.address work -> readable_share sh ->
  DecimalPrefix.token_has_no_space (ConfigTask.chars start) -> DecimalPrefix.token_has_no_space (ConfigTask.chars work) ->
  delay_number_frame sh fb width fields start work ep old R (m_phi jm) ->
  (~ exists u v, ConfigTask.bounded start 0 3000 u /\ ConfigTask.bounded work 0 3000 v) ->
  forall n, single_root call ep entry (at_state run n) -> reader_open_frame (at_state run n) opened log ids ->
  exists j sr err after,
    (n < j)%nat /\ single_root call ep (Clight.Returnstate Vfalse (Clight.call_cont k) (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log ids /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j (delay_number_events (root_pid call) sr) /\
    heap_matches ids after /\ delay_ok actors target start work None /\
    delay_number_frame sh fb width fields start work ep err R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Width Len Start Work Read StartSpace WorkSpace Own Bad n Root Framed.
  destruct (fair_reader_delay_numbers points program call run ep opened log ids jm k cfg fb fields width sh start work old R
    Linked Exec Fairly Owner Heap Width Len Start Work Read StartSpace WorkSpace Own n Root Framed)
    as (parsed_at & sr & wr & err & sb & wb & te & parsed & Later & At & Frame & In & Out & Events & ParseImage & ParsedHeap
        & StartValue & WorkValue & Cells & _).
  assert (Rejects : delay_results_bad sr wr = true).
  { destruct sr as [u|], wr as [v|]; try reflexivity. exfalso. apply Bad. exists u, v. exact (conj StartValue WorkValue). }
  rewrite Rejects in At. cbn [delay_number_site] in At.
  destruct (delay_returns_releasing_slots (Clight.globalenv program) sb wb te (Clight.Kseq delay_search k) parsed ids sr wr _ false
    ParsedHeap Cells) as (after & Returns & _ & AfterHeap & Owned).
  destruct (reader_number_ordinary program _ call run ep opened log ids _ _ parsed_at Linked Exec Fairly Returns (conj At Frame))
    as (j & (Final & FinalFrame) & (End & FinalIn & FinalOut & Silent)).
  exists j, sr, err, after. split; [lia |]. split; [exact Final |]. split; [exact FinalFrame |].
  split; [exact (eq_trans FinalIn In) |]. split; [exact (eq_trans FinalOut Out) |]. split.
  - rewrite <- (app_nil_r (delay_number_events (root_pid call) sr)).
    eapply reader_events_append with (middle := parsed_at); [lia | exact Events | exact Silent].
  - refine (conj AfterHeap (conj _ Owned)).
    cbn [delay_ok]. intros (i & u & v & _ & _ & StartBound & WorkBound).
    apply Bad. exists u, v. exact (conj StartBound WorkBound).
Qed.

(* The error literal remains a frame across the actual numeric calls and
   their stack release. The reader can therefore test and report its pointer. *)
Theorem fair_reader_delay_bad_numbers_reaches_report points program call run ep opened log ids jm k ve te gv cfg fb fields
    width sh actors start work keyword target old R :
  let req := ConfigDispatch.SetDelay actors keyword target start work in
  let commit := commit_cont ve te k in
  let entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero]
    (handler_cont req cfg fb commit) (m_dry jm) in
  let error := gv ___stringlit_15 in
  let frame := (cstring Ers (ConfigWords.bytes "invalid DELAY"%string) error * R)%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_15 ->
  heap_matches ids jm -> 4 <= width <= 6 -> Zlength fields = width ->
  Znth 2 fields = ConfigTask.address start -> Znth 3 fields = ConfigTask.address work -> readable_share sh ->
  DecimalPrefix.token_has_no_space (ConfigTask.chars start) -> DecimalPrefix.token_has_no_space (ConfigTask.chars work) ->
  delay_number_frame sh fb width fields start work ep old frame (m_phi jm) ->
  (~ exists u v, ConfigTask.bounded start 0 3000 u /\ ConfigTask.bounded work 0 3000 v) ->
  forall n, single_root call ep entry (at_state run n) -> reader_open_frame (at_state run n) opened log ids ->
  exists j sr err after,
    (n < j)%nat /\ single_root call ep (Clight.State MainReadParser.linked_reader ConfigReadFlow.reader_report
      (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve (committed_reply_temps te error) (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log ids /\
    disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j (delay_number_events (root_pid call) sr) /\ heap_matches ids after /\
    delay_number_frame sh fb width fields start work ep err frame (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Address Heap Width Len Start Work Read StartSpace WorkSpace Own Bad n Root Framed.
  set (req := ConfigDispatch.SetDelay actors keyword target start work) in *.
  set (frame := (cstring Ers (ConfigWords.bytes "invalid DELAY"%string) (gv ___stringlit_15) * R)%logic) in *.
  destruct (fair_reader_delay_rejects_bad_numbers points program call run ep opened log ids jm
    (handler_cont req cfg fb (commit_cont ve te k)) cfg fb fields width sh actors target start work old frame
    Linked Exec Fairly Owner Heap Width Len Start Work Read StartSpace WorkSpace Own Bad n Root Framed)
    as (returned & sr & err & after & Later & At & Frame & In & Out & Events & AfterHeap & Reply & Post).
  assert (Pointer : pointer_test (m_dry after) (gv ___stringlit_15) true).
  { eapply (cstring_pointer_test after Ers (ConfigWords.bytes "invalid DELAY"%string) (gv ___stringlit_15) VST.msl.seplog.TT).
    - apply readable_Ers.
    - eapply WritevMemory.use_derives; [|exact Post]. unfold delay_number_frame, frame. cancel. }
  destruct (fair_reader_checks_handler_reply points program call run ep gv req (ConfigDispatch.DelayReply None)
    cfg fb k ve te (m_dry after) true returned Linked Exec Fairly Reply Address Pointer At)
    as (j & End & Final & FinalIn & FinalOut & FinalLibc & _ & FinalHandle & _).
  exists j, sr, err, after. split; [lia |]. split; [exact Final |]. split.
  - unfold reader_open_frame. now rewrite FinalLibc, FinalHandle.
  - rewrite FinalIn, FinalOut. split; [exact In |]. split; [exact Out |]. split; [|exact (conj AfterHeap Post)].
    rewrite <- (app_nil_r (delay_number_events (root_pid call) sr)).
    apply (reader_events_append run n returned j (delay_number_events (root_pid call) sr) []).
    + lia.
    + exact Events.
    + constructor.
Qed.

Definition delay_search_frame sh cfg fb width fields actors target R :=
  (actor_table actors cfg * data_at Tsh (tarray uchar_ptr width) fields (Vptr fb Ptrofs.zero) *
   ConfigTask.word_at sh target * R)%logic.

Local Lemma load_owned_actor_count jm b ofs (actors : list ActorCell) R :
  (actor_count (Zlength actors) (Vptr b ofs) * R)%logic (m_phi jm) ->
  Mem.load Mint64 (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) = Some (size_word (Zlength actors)).
Proof.
  intro Owned. unfold actor_count in Owned.
  pose proof (WritevMemory.from_frame jm _ _ R (field_at_local_facts Tsh t_config [StructField _actor_count] _ _) Owned)
    as (part & rest & _ & [Compatible _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Owned by exact Compatible.
  change (nested_field_type t_config [StructField _actor_count]) with tulong in Owned.
  change (nested_field_offset t_config [StructField _actor_count]) with 24 in Owned.
  change (Mem.loadv Mint64 (m_dry jm) (Vptr b (Ptrofs.add ofs (Ptrofs.repr 24))) = Some (size_word (Zlength actors))).
  exact (ScalarStore.load_owned_scalar jm tulong Mint64 _ _ R (size_word (Zlength actors))
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Owned).
Qed.

Local Lemma delay_compare_frame jm sh b ofs fb width fields actors target R i :
  0 <= i < Zlength actors -> valid_actor (Znth i actors) ->
  delay_search_frame sh (Vptr b ofs) fb width fields actors target R (m_phi jm) ->
  compare_resources Tsh sh (Vptr b (delay_actor_offset ofs i)) (ConfigTask.address target)
    (actor_name_bytes (Znth i actors)) (ConfigTask.word_bytes target) VST.msl.seplog.TT (m_phi jm).
Proof.
  intros Range Valid Own.
  set (cfg := Vptr b ofs) in *. set (current := Znth i actors) in *.
  unfold delay_search_frame, actor_table in Own. rewrite (expose_actor actors cfg i Range) in Own.
  set (ap := actor_address cfg i) in Own.
  assert (Field : (field_at Tsh t_config (one_actor i) (actor_rep current) cfg * VST.msl.seplog.TT)%logic (m_phi jm)).
  { rewrite field_at_data_at. fold ap. eapply WritevMemory.use_derives; [|exact Own]. cancel. }
  pose proof (WritevMemory.from_frame jm _ _ VST.msl.seplog.TT (field_at_local_facts Tsh t_config (one_actor i) _ _) Field)
    as (part & rest & _ & [Compatible _] & _).
  assert (Actor : ap = Vptr b (delay_actor_offset ofs i)).
  { unfold ap, actor_address. rewrite field_compatible_field_address by exact Compatible.
    unfold cfg, delay_actor_offset. change (nested_field_offset t_config (one_actor i)) with (40 + 20 * i).
    reflexivity. }
  assert (NameField : data_at Tsh t_actor (actor_rep current) ap |--
      (field_at Tsh t_actor name_path (map Vubyte (actor_name_bytes current ++ [Byte.zero])) ap * VST.msl.seplog.TT)%logic).
  { unfold_data_at (data_at Tsh t_actor (actor_rep current) ap).
    unfold name_path. cbn [actor_rep fst snd].
    rewrite SeparationLogic.derives_eq. intros phi (left & right & Joined & Name & Rest).
    exists left, right. exact (conj Joined (conj Name I)). }
  assert (Names : (field_at Tsh t_actor name_path (map Vubyte (actor_name_bytes current ++ [Byte.zero])) ap *
      (ConfigTask.word_at sh target * VST.msl.seplog.TT))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. fold current. sep_apply NameField. cancel. }
  pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh t_actor name_path _ _) Names)
    as (name_part & name_rest & _ & [NameFit _] & _).
  rewrite actor_name_as_cstring in Names by exact Valid.
  unfold name_pointer in Names. rewrite field_compatible_field_address in Names by exact NameFit.
  change (nested_field_offset t_actor name_path) with 0 in Names.
  rewrite Actor, offset_val_zero_Vptr in Names.
  exact Names.
Qed.

Local Lemma delay_target_load jm sh b ofs fb width fields actors target R :
  4 <= width -> Zlength fields = width -> Znth 1 fields = ConfigTask.address target -> readable_share sh ->
  delay_search_frame sh (Vptr b ofs) fb width fields actors target R (m_phi jm) ->
  isptr (ConfigTask.address target) /\
  Mem.load Mptr (m_dry jm) fb 8 = Some (ConfigTask.address target).
Proof.
  intros Width Len Slot Read Owned.
  unfold delay_search_frame, ConfigTask.word_at in Owned.
  assert (Dry : ConfigLibc.dry_cstring (m_dry jm) (ConfigTask.address target) (ConfigTask.word_bytes target)).
  { eapply (ConfigLibc.owned_cstring_load jm sh _ _ VST.msl.seplog.TT); [exact Read |].
    eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  assert (Pointer : isptr (ConfigTask.address target)) by (destruct (ConfigTask.address target); exact I || exact Dry).
  split; [exact Pointer |].
  change 8 with (Ptrofs.unsigned Ptrofs.zero + sizeof uchar_ptr * 1).
  eapply (ScalarArray.load_owned_array_cell jm uchar_ptr Mptr width fields fb Ptrofs.zero 1
    (ConfigTask.address target) VST.msl.seplog.TT); try reflexivity; try assumption.
  - split; [reflexivity | exact I].
  - lia.
  - change (JMeq (ConfigTask.address target) (Znth 1 fields)). now rewrite Slot.
  - destruct (ConfigTask.address target); try contradiction; discriminate.
  - eapply WritevMemory.use_derives; [|exact Owned]. cancel.
Qed.

Definition delay_search_exit k ve te m (found : option Z) :=
  match found with
  | Some _ => Clight.State linked_delay delay_assign_durations (delay_actor_k k) ve te m
  | None => Clight.State linked_delay return_bad_delay k ve te m
  end.

(* The dry memory is unchanged until the first matching actor. Each
   mismatch advances the source loop and decreases the remaining count. *)
Theorem fair_reader_delay_search_loop points program call run ep opened log ids jm k ve b ofs fb
    width fields sh actors target R :
  let ge := Clight.globalenv program in
  let cfg := Vptr b ofs in
  let cmp := ProcessInput.InputMemory (root_pid call) ProcessInput.CompareReaderStrings in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  PTree.get _strcmp ve = None -> 4 <= width -> Zlength fields = width -> Znth 1 fields = ConfigTask.address target ->
  readable_share sh -> Zlength actors <= 32 -> Forall valid_actor actors ->
  delay_search_frame sh cfg fb width fields actors target R (m_phi jm) ->
  forall i te n, 0 <= i <= Zlength actors -> scanned_names actors target i ->
    PTree.get _config te = Some cfg -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
    PTree.get _i te = Some (size_word i) ->
    reader_number_current call run ep opened log ids n (Clight.State linked_delay delay_loop (delay_loop_exit k) ve te (m_dry jm)) ->
    exists j te' found events,
      reader_number_current call run ep opened log ids j (delay_search_exit k ve te' (m_dry jm) found) /\
      reader_number_segment run n events j /\
      (match found with
       | Some idx => i <= idx < Zlength actors /\ scanned_names actors target idx /\
           ConfigTask.word_bytes target = actor_name_bytes (Znth idx actors) /\
           PTree.get _actor te' = Some (Vptr b (delay_actor_offset ofs idx)) /\
           events = List.repeat cmp (Z.to_nat (idx - i + 1))
       | None => scanned_names actors target (Zlength actors) /\ events = List.repeat cmp (Z.to_nat (Zlength actors - i))
       end).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Shadow Width Len Slot Read Count Valid Owned.
  set (cfg := Vptr b ofs) in *.
  set (cmp := ProcessInput.InputMemory (root_pid call) ProcessInput.CompareReaderStrings).
  destruct (delay_target_load jm sh b ofs fb width fields actors target R Width Len Slot Read Owned) as (Pointer & FieldLoad).
  assert (CountLoad : Mem.load Mint64 (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr 24))) =
    Some (size_word (Zlength actors))).
  { apply (load_owned_actor_count jm b ofs actors VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Owned]. unfold delay_search_frame, actor_table, cfg. cancel. }
  assert (CountRange : 0 <= Zlength actors <= 32) by (split; [apply Zlength_nonneg | exact Count]).
  set (move := reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids) in *.
  assert (Drain : forall fuel i te n, (Z.to_nat (Zlength actors - i) <= fuel)%nat ->
    0 <= i <= Zlength actors -> scanned_names actors target i ->
    PTree.get _config te = Some cfg -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
    PTree.get _i te = Some (size_word i) ->
    reader_number_current call run ep opened log ids n (Clight.State linked_delay delay_loop (delay_loop_exit k) ve te (m_dry jm)) ->
    exists j te' found events,
      reader_number_current call run ep opened log ids j (delay_search_exit k ve te' (m_dry jm) found) /\
      reader_number_segment run n events j /\
      (match found with
       | Some idx => i <= idx < Zlength actors /\ scanned_names actors target idx /\
           ConfigTask.word_bytes target = actor_name_bytes (Znth idx actors) /\
           PTree.get _actor te' = Some (Vptr b (delay_actor_offset ofs idx)) /\
           events = List.repeat cmp (Z.to_nat (idx - i + 1))
       | None => scanned_names actors target (Zlength actors) /\ events = List.repeat cmp (Z.to_nat (Zlength actors - i))
       end)).
  { intro fuel. induction fuel as [fuel IH] using (well_founded_induction lt_wf).
    intros i te n Budget Bounds Scanned Config Fields Index Root.
    pose proof (delay_search_tests_index program ve te k (m_dry jm) b ofs i (Zlength actors)
      Linked Config Index CountLoad Bounds CountRange) as Guard.
    set (checked_te := PTree.set _t'8 (size_word (Zlength actors)) te) in *.
    destruct (Z.ltb i (Zlength actors)) eqn:Test.
    2: { apply Z.ltb_ge in Test. assert (i = Zlength actors) as -> by lia.
         destruct (move _ _ _ Linked Exec Fairly Guard Root) as (j & Final & Path).
         exists j, checked_te, None, []. split; [exact Final |]. split; [exact Path |].
         split; [exact Scanned | now rewrite Z.sub_diag]. }
    apply Z.ltb_lt in Test.
    assert (Range : 0 <= i < Zlength actors) by lia.
    assert (Physical : 0 <= i < 32) by lia.
    destruct (move _ _ _ Linked Exec Fairly Guard Root) as (checked & Checked & First).
    assert (OwnCompare := delay_compare_frame jm sh b ofs fb width fields actors target R i
      Range (proj1 (Forall_Znth actors valid_actor) Valid i Range) Owned).
    set (target_ptr := ConfigTask.address target) in *.
    pose proof (delay_selected_actor_requests_compare program ve checked_te k (m_dry jm) b ofs fb i target_ptr
      Linked Physical Pointer ltac:(unfold checked_te; now rewrite PTree.gso by discriminate)
      ltac:(unfold checked_te; now rewrite PTree.gso by discriminate)
      ltac:(unfold checked_te; now rewrite PTree.gso by discriminate) FieldLoad Shadow) as Request.
    destruct (move _ _ _ Linked Exec Fairly Request Checked) as (pending & (At & Open) & ToCompare).
    set (temps := delay_scan_temps b ofs i target_ptr checked_te) in *.
    set (kont := delay_comparison_k ve temps k) in *.
    destruct (fair_reader_strcmp_reply points program call run ep opened log ids jm _ _ kont Tsh sh _ _ _ pending
      Linked Exec Fairly Owner readable_share_top Read OwnCompare At Open)
      as (replied & r & ReplyTime & Reply & ReplyOpen & ReplyIn & ReplyOut & Seen & Equal).
    assert (Compare : reader_number_segment run pending [cmp] replied).
    { split; [lia | exact (conj ReplyIn (conj ReplyOut Seen))]. }
    pose proof (reader_number_append run n checked pending [] [] First ToCompare) as Prefix.
    pose proof (reader_number_append run n pending replied [] [cmp] Prefix Compare) as PrefixReply.
    assert (Index' : PTree.get _i temps = Some (size_word i)).
    { unfold temps, delay_scan_temps, checked_te. now rewrite !PTree.gso by discriminate. }
    pose proof (delay_compare_selects_branch (Clight.globalenv program) ve temps k (m_dry jm) r i Index' Physical) as Branch.
    set (result := PTree.set _t'4 (Vint r) temps) in *.
    destruct (Int.eq r Int.zero) eqn:Match.
    - assert (Same : actor_name_bytes (Znth i actors) = ConfigTask.word_bytes target).
      { apply Equal. now apply Int.same_if_eq. }
      destruct (move _ _ _ Linked Exec Fairly Branch (conj Reply ReplyOpen)) as (j & Final & Last).
      exists j, result, (Some i), [cmp]. split; [exact Final |]. split.
      + exact (reader_number_append run n replied j [cmp] [] PrefixReply Last).
      + cbn beta iota zeta. split; [lia |]. split; [exact Scanned |]. split; [symmetry; exact Same |]. split.
        * unfold result. rewrite (@PTree.gso val _actor _t'4 (Vint r) temps) by discriminate.
          unfold temps, delay_scan_temps.
          rewrite (@PTree.gso val _actor _t'7 target_ptr) by discriminate. apply PTree.gss.
        * replace (i - i + 1) with 1 by lia. reflexivity.
    - set (more := PTree.set _i (size_word (i + 1)) result) in *.
      destruct (move _ _ _ Linked Exec Fairly Branch (conj Reply ReplyOpen)) as (repeated & Rest & Back).
      assert (Scanned' : scanned_names actors target (i + 1)).
      { intros idx Range' Eq. destruct (zeq idx i) as [-> | Different].
        - apply Equal in Eq. now rewrite Eq, Int.eq_true in Match.
        - apply (Scanned idx); [lia | exact Eq]. }
      assert (Config' : PTree.get _config more = Some cfg).
      { unfold more, result, temps, delay_scan_temps, checked_te. now rewrite !PTree.gso by discriminate. }
      assert (Fields' : PTree.get _fields more = Some (Vptr fb Ptrofs.zero)).
      { unfold more, result, temps, delay_scan_temps, checked_te. now rewrite !PTree.gso by discriminate. }
      assert (NextFuel : (Z.to_nat (Zlength actors - (i + 1)) < fuel)%nat) by lia.
      destruct (IH (Z.to_nat (Zlength actors - (i + 1))) NextFuel (i + 1) more repeated (Nat.le_refl _)
        ltac:(lia) Scanned' Config' Fields' (PTree.gss _ _ _) Rest)
        as (j & te' & found & events & Final & After & Answer).
      exists j, te', found, (cmp :: events). split; [exact Final |]. split.
      + exact (reader_number_append run n repeated j [cmp] events
          (reader_number_append run n replied repeated [cmp] [] PrefixReply Back) After).
      + destruct found as [idx |]; cbn beta iota zeta in Answer |- *.
        * destruct Answer as (Within & NoEarlier & Name & Actor & Events). split; [lia |].
          refine (conj NoEarlier (conj Name (conj Actor _))). rewrite Events.
          replace (Z.to_nat (idx - i + 1)) with (S (Z.to_nat (idx - (i + 1) + 1))) by lia. reflexivity.
        * destruct Answer as (Missing & Events). split; [exact Missing |]. rewrite Events.
          replace (Z.to_nat (Zlength actors - i)) with (S (Z.to_nat (Zlength actors - (i + 1)))) by lia. reflexivity. }
  intros i te n Bounds Scanned Config Fields Index Root.
  eapply Drain; [apply Nat.le_refl | exact Bounds | exact Scanned | exact Config | exact Fields | exact Index | exact Root].
Qed.

Local Definition delay_start_field := [StructField _start_ms].
Local Definition delay_work_field := [StructField _work_ms].

(* Focus one Actor, reuse the scalar field store bridge twice, and reassemble
   the array with exactly that actor's two duration fields updated. *)
Theorem fair_reader_delay_updates_actor points program call run ep opened log ids jm k te b ofs fb sb wb
    width fields sh actors target idx u v R n :
  let cfg := Vptr b ofs in
  let ve := delay_env sb wb in
  let aofs := delay_actor_offset ofs idx in
  let temps := PTree.set _t'5 (ConfigTask.vord v) (PTree.set _t'6 (ConfigTask.vord u) te) in
  let updated := delay_actors actors (Some (idx, u, v)) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  0 <= idx < Zlength actors -> PTree.get _actor te = Some (Vptr b aofs) -> heap_matches ids jm ->
  (delay_cells sb wb (Some u) (Some v) * delay_search_frame sh cfg fb width fields actors target R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_delay delay_assign_durations k ve te (m_dry jm)) ->
  exists j after,
    reader_number_current call run ep opened log ids j
      (Clight.State linked_delay (delay_return_statement true) k ve temps (m_dry after)) /\
    reader_number_segment run n [] j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\
    (delay_cells sb wb (Some u) (Some v) * delay_search_frame sh cfg fb width fields updated target R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Index Actor Heap Owned Root.
  set (cfg := Vptr b ofs) in *.
  set (ap := actor_address cfg idx).
  set (aofs := delay_actor_offset ofs idx) in *.
  set (current := Znth idx actors).
  set (interim := update_delay current u (Input.work_ms (actor_delay current))).
  set (updated := update_delay current u v).
  assert (Field : (field_at Tsh t_config (one_actor idx) (actor_rep current) cfg * VST.msl.seplog.TT)%logic (m_phi jm)).
  { rewrite field_at_data_at. fold ap. eapply WritevMemory.use_derives; [|exact Owned].
    unfold delay_search_frame, actor_table. rewrite (expose_actor actors cfg idx Index). fold current ap. cancel. }
  pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh t_config (one_actor idx) _ _) Field)
    as (part & rest & _ & [Compatible _] & _).
  assert (Address : ap = Vptr b aofs).
  { unfold ap, actor_address. rewrite field_compatible_field_address by exact Compatible.
    unfold cfg, aofs, delay_actor_offset. change (nested_field_offset t_config (one_actor idx)) with (40 + 20 * idx).
    reflexivity. }
  set (F := (delay_cells sb wb (Some u) (Some v) * actor_count (Zlength actors) cfg *
     array_at Tsh t_config actors_path 0 idx (sublist.sublist 0 idx (map actor_rep actors)) cfg *
     array_at Tsh t_config actors_path (idx + 1) (Zlength actors) (sublist.sublist (idx + 1) (Zlength actors) (map actor_rep actors)) cfg *
     data_at Tsh (tarray uchar_ptr width) fields (Vptr fb Ptrofs.zero) * ConfigTask.word_at sh target * R)%logic).
  assert (OwnActor : (data_at Tsh t_actor (actor_rep current) ap * F)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned].
    unfold delay_search_frame, actor_table, F. rewrite (expose_actor actors cfg idx Index). fold current ap. cancel. }
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ OwnActor) as Fit.
  assert (StartFit : field_compatible t_actor delay_start_field ap).
  { unfold delay_start_field. apply (proj2 (field_compatible_cons _ _ [] _)).
    split; [vm_compute; intuition congruence | exact Fit]. }
  assert (WorkFit : field_compatible t_actor delay_work_field ap).
  { unfold delay_work_field. apply (proj2 (field_compatible_cons _ _ [] _)).
    split; [vm_compute; intuition congruence | exact Fit]. }
  destruct (ScalarFieldStore.store_owned_scalar_field jm t_actor delay_start_field Mint32 (actor_rep current)
    (ConfigTask.vord u) (ConfigTask.vord u) ap F StartFit eq_refl eq_refl (JMeq_refl _) I
    (decode_encode_val_general (ConfigTask.vord u) Mint32 Mint32) OwnActor)
    as (middle & StoreStart & StepGhost & Actor1).
  change ((data_at Tsh t_actor (actor_rep interim) ap * F)%logic (m_phi middle)) in Actor1.
  destruct (ScalarFieldStore.store_owned_scalar_field middle t_actor delay_work_field Mint32 (actor_rep interim)
    (ConfigTask.vord v) (ConfigTask.vord v) ap F WorkFit eq_refl eq_refl (JMeq_refl _) I
    (decode_encode_val_general (ConfigTask.vord v) Mint32 Mint32) Actor1)
    as (after & StoreWork & LastGhost & Actor2).
  change ((data_at Tsh t_actor (actor_rep updated) ap * F)%logic (m_phi after)) in Actor2.
  rewrite field_compatible_field_address in StoreStart, StoreWork by assumption.
  change (nested_field_offset t_actor delay_start_field) with 12 in StoreStart.
  change (nested_field_offset t_actor delay_work_field) with 16 in StoreWork.
  rewrite Address in StoreStart, StoreWork. cbn [offset_val Mem.storev] in StoreStart, StoreWork.
  assert (LoadStart : Mem.load Mint32 (m_dry jm) sb 0 = Some (ConfigTask.vord u)).
  { change (Mem.loadv Mint32 (m_dry jm) (Vptr sb Ptrofs.zero) = Some (ConfigTask.vord u)).
    refine (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr sb Ptrofs.zero) (ConfigTask.vord u)
      VST.msl.seplog.TT (ConfigTask.vord u) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) _).
    eapply WritevMemory.use_derives; [|exact OwnActor]. unfold F, delay_cells, scratch_value. cancel. }
  assert (LoadWork : Mem.load Mint32 (m_dry middle) wb 0 = Some (ConfigTask.vord v)).
  { change (Mem.loadv Mint32 (m_dry middle) (Vptr wb Ptrofs.zero) = Some (ConfigTask.vord v)).
    refine (ScalarStore.load_owned_scalar middle tint Mint32 (Vptr wb Ptrofs.zero) (ConfigTask.vord v)
      VST.msl.seplog.TT (ConfigTask.vord v) eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) _).
    eapply WritevMemory.use_derives; [|exact Actor1]. unfold F, delay_cells, scratch_value. cancel. }
  pose proof (delay_selected_actor_updates program sb wb te k (m_dry jm) (m_dry middle) (m_dry after)
    b aofs (Int.repr u) (Int.repr v) Linked Actor LoadStart LoadWork StoreStart StoreWork) as Steps.
  destruct (reader_number_ordinary program _ call run ep opened log ids _ _ _ Linked Exec Fairly Steps Root)
    as (j & Final & Path).
  exists j, after. split; [exact Final |]. split; [exact Path |]. split.
  { eapply image_join; eapply image_scalar_store; [exact StoreStart|constructor|exact StoreWork|constructor]. }
  split.
  - eapply ConfigReadStack.heap_matches_after_stack_free; [exact Heap | congruence |].
    erewrite (Mem.nextblock_store _ _ _ _ _ _ StoreWork), (Mem.nextblock_store _ _ _ _ _ _ StoreStart). reflexivity.
  - eapply WritevMemory.use_derives; [|exact Actor2].
    unfold delay_search_frame, actor_table, F. cbn [delay_actors]. fold updated.
    rewrite Zlength_upd_Znth by lia. fold cfg. rewrite (replace_actor_cell actors cfg idx (update_delay (Znth idx actors) u v) Index).
    fold current updated ap. cancel.
Qed.

Definition delay_handler_frame sh cfg fb width fields actors target start work ep err R :=
  delay_search_frame sh cfg fb width fields actors target
    (ConfigTask.word_at sh start * ConfigTask.word_at sh work * (errno_at ep err * R))%logic.

(* The outcome is obtained from the concrete number and comparison replies
   of the given execution. The caller retains the whole field array. *)
Theorem fair_reader_delay_returns points program call run ep opened log ids jm k b ofs fb
    width fields sh actors target start work old R n :
  let cfg := Vptr b ofs in
  let entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> 4 <= width <= 6 -> Zlength fields = width ->
  Znth 1 fields = ConfigTask.address target -> Znth 2 fields = ConfigTask.address start ->
  Znth 3 fields = ConfigTask.address work -> readable_share sh ->
  DecimalPrefix.token_has_no_space (ConfigTask.chars start) -> DecimalPrefix.token_has_no_space (ConfigTask.chars work) ->
  Zlength actors <= 32 -> Forall valid_actor actors ->
  delay_handler_frame sh cfg fb width fields actors target start work ep old R (m_phi jm) ->
  reader_number_current call run ep opened log ids n entry ->
  exists j reply err after events,
    (n < j)%nat /\ reader_number_current call run ep opened log ids j
      (Clight.Returnstate (delay_return reply) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ delay_ok actors target start work reply /\
    delay_handler_frame sh cfg fb width fields (delay_actors actors reply) target start work ep err R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Width Len Target Start Work Read StartSpace WorkSpace Count Valid Own [Root Open].
  set (cfg := Vptr b ofs) in *.
  set (F := (actor_table actors cfg * ConfigTask.word_at sh target * R)%logic).
  assert (NumFrame : delay_number_frame sh fb width fields start work ep old F (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold delay_handler_frame, delay_search_frame, F, delay_number_frame. cancel. }
  destruct (fair_reader_delay_numbers points program call run ep opened log ids jm k cfg fb fields width sh start work old F
    Linked Exec Fairly Owner Heap Width Len Start Work Read StartSpace WorkSpace NumFrame n Root Open)
    as (parsed_at & sr & wr & err & sb & wb & te & parsed & Later & At & Frame & In & Out & Events & ParseImage & ParsedHeap
        & StartValue & WorkValue & Cells & Config & Fields).
  assert (Numbers : reader_number_segment run n (delay_number_events (root_pid call) sr) parsed_at)
    by exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Events))).
  assert (Finish : forall (reply : option (Z * Z * Z)) pos mem temps kont seen,
      Clight.call_cont kont = Clight.call_cont k -> (parsed_at <= pos)%nat ->
      reader_number_segment run n seen pos -> image_frame (m_dry jm) (m_dry mem) -> heap_matches ids mem -> delay_ok actors target start work reply ->
      (delay_cells sb wb sr wr * delay_handler_frame sh cfg fb width fields (delay_actors actors reply) target start work ep err R)%logic (m_phi mem) ->
      reader_number_current call run ep opened log ids pos
        (Clight.State linked_delay (delay_return_statement (if reply then true else false)) kont (delay_env sb wb) temps (m_dry mem)) ->
      exists j, exists answer : option (Z * Z * Z), exists e after events,
        (n < j)%nat /\ reader_number_current call run ep opened log ids j
          (Clight.Returnstate (delay_return answer) (Clight.call_cont k) (m_dry after)) /\
        reader_number_segment run n events j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ delay_ok actors target start work answer /\
        delay_handler_frame sh cfg fb width fields (delay_actors actors answer) target start work ep e R (m_phi after)).
  { intros reply pos mem temps kont seen Kont Position Prefix Image HeapAt Accepted Owned Current.
    destruct (delay_returns_releasing_slots (Clight.globalenv program) sb wb temps kont mem ids sr wr _
      (if reply then true else false) HeapAt Owned) as (after & Steps & Drop & FinalHeap & Post).
    rewrite Kont in Steps. fold (delay_return reply) in Steps.
    destruct (reader_number_ordinary program _ call run ep opened log ids _ _ pos Linked Exec Fairly Steps Current)
      as (j & Final & Exit).
    pose proof (proj1 Exit). exists j, reply, err, after, (seen ++ []).
    split; [lia |]. refine (conj Final (conj _ (conj (image_join _ _ _ Image Drop) (conj FinalHeap (conj Accepted Post))))).
    exact (reader_number_append run n pos j seen [] Prefix Exit). }
  assert (HandlerFrame : (delay_cells sb wb sr wr *
    delay_handler_frame sh cfg fb width fields actors target start work ep err R)%logic (m_phi parsed)).
  { eapply WritevMemory.use_derives; [|exact Cells].
    unfold delay_handler_frame, delay_search_frame, F, delay_number_frame. cancel. }
  destruct (delay_results_bad sr wr) eqn:Bad.
  - eapply (Finish None parsed_at parsed te (Clight.Kseq delay_search k));
      [reflexivity | lia | exact Numbers | exact ParseImage | exact ParsedHeap | | exact HandlerFrame | exact (conj At Frame)].
    cbn [delay_ok]. intros (idx & u & v & _ & _ & U & V).
    change (Input.bounded (string_of_list_ascii (ConfigTask.chars start)) 0 3000 u) in U.
    apply (proj2 (number_contract_exact _ _ _ _ _ StartValue)) in U. subst sr.
    cbn [after_start] in WorkValue.
    change (Input.bounded (string_of_list_ascii (ConfigTask.chars work)) 0 3000 v) in V.
    apply (proj2 (number_contract_exact _ _ _ _ _ WorkValue)) in V. subst wr. discriminate.
  - destruct sr as [u|], wr as [v|]; try discriminate Bad.
    set (ve := delay_env sb wb) in *.
    pose proof (delay_search_enters_loop (Clight.globalenv program) ve te k (m_dry parsed)) as Enter.
    destruct (reader_number_ordinary program _ call run ep opened log ids _ _ parsed_at Linked Exec Fairly Enter (conj At Frame))
      as (entered & Loop & EntrySegment).
    set (loop_te := PTree.set _i (size_word 0) te) in *.
    set (R' := (ConfigTask.word_at sh start * ConfigTask.word_at sh work * (errno_at ep err * R))%logic).
    assert (SearchFrame : delay_search_frame sh cfg fb width fields actors target (R' * VST.msl.seplog.TT)%logic (m_phi parsed)).
    { eapply WritevMemory.use_derives; [|exact HandlerFrame]. unfold delay_handler_frame, delay_search_frame, R'. cancel. }
    destruct (fair_reader_delay_search_loop points program call run ep opened log ids parsed k ve b ofs fb width fields sh actors target
      (R' * VST.msl.seplog.TT)%logic Linked Exec Fairly Owner eq_refl (proj1 Width) Len Target Read Count Valid SearchFrame
      0 loop_te entered ltac:(pose proof (Zlength_nonneg actors); lia) ltac:(unfold scanned_names; intros; lia)
      ltac:(unfold loop_te; now rewrite PTree.gso by discriminate)
      ltac:(unfold loop_te; now rewrite PTree.gso by discriminate) (PTree.gss _ _ _) Loop)
      as (selected & selected_te & found & comparisons & Selected & Segment & Result).
    pose proof (reader_number_append run parsed_at entered selected [] comparisons EntrySegment Segment) as SearchSegment.
    pose proof (reader_number_append run n parsed_at selected _ comparisons Numbers SearchSegment) as Prefix.
    assert (Reached : (parsed_at <= selected)%nat) by exact (proj1 SearchSegment).
    destruct found as [idx |].
    + cbn beta iota zeta in Result. destruct Result as (Index & First & Name & Actor & _).
      destruct (fair_reader_delay_updates_actor points program call run ep opened log ids parsed (delay_actor_k k) selected_te
        b ofs fb sb wb width fields sh actors target idx u v R' selected Linked Exec Fairly Index Actor ParsedHeap HandlerFrame Selected)
        as (stored & after & Stored & Stores & UpdateImage & StoredHeap & Post).
      refine (Finish (Some (idx, u, v)) stored after _ (delay_actor_k k) _ _ _ _ (image_join _ _ _ ParseImage UpdateImage) StoredHeap _ Post Stored).
      * reflexivity.
      * pose proof (proj1 Stores). lia.
      * exact (reader_number_append run n selected stored _ [] Prefix Stores).
      * exact (conj (conj Index (conj Name (conj StartValue WorkValue))) First).
    + eapply (Finish None selected parsed selected_te k); try eassumption; [reflexivity |].
      cbn beta iota zeta in Result. destruct Result as (Missing & _).
      cbn [delay_ok]. intros (idx & x & y & Index & Name & _). apply (Missing idx Index). symmetry. exact Name.
Qed.

Theorem fair_reader_delay_checks_result points program call run ep opened log ids jm k ve te gv b ofs fb
    actors keyword target start work old R n :
  let cfg := Vptr b ofs in
  let req := ConfigDispatch.SetDelay actors keyword target start work in
  let field_ptr := Vptr fb Ptrofs.zero in
  let entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; field_ptr]
    (handler_cont req cfg fb (commit_cont ve te k)) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_15 ->
  heap_matches ids jm -> ConfigDispatch.ready req ->
  (fold_right_sepcon (ConfigDispatch.record_state cfg gv req ++ ConfigDispatch.record_resources Tsh field_ptr ep old gv req) * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n entry ->
  exists j answer err after events,
    let reply := ConfigDispatch.DelayReply answer in
    let final := match answer with
      | Some _ => Clight.State MainReadParser.linked_reader record_release (reader_token_cont k) ve
          (committed_success_temps te) (m_dry after)
      | None => Clight.State MainReadParser.linked_reader ConfigReadFlow.reader_report
          (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve (committed_reply_temps te (gv ___stringlit_15)) (m_dry after)
      end in
    (n < j)%nat /\ reader_number_current call run ep opened log ids j final /\
    reader_number_segment run n events j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ ConfigDispatch.record_reply_ok req reply /\
    (fold_right_sepcon (ConfigDispatch.final_record_state cfg gv req reply ++
         ConfigDispatch.record_resources Tsh field_ptr ep err gv req) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Address Heap ((Nonempty & Bound) & Valid & Start & Work) Own Current.
  set (cfg := Vptr b ofs) in *.
  set (req := ConfigDispatch.SetDelay actors keyword target start work) in *.
  set (fields := map ConfigTask.address (ConfigDispatch.words req)).
  set (F := (ConfigTask.word_at Tsh keyword * ConfigTask.literal_text gv ___stringlit_15 "invalid DELAY"%string * R)%logic).
  assert (HandlerFrame : delay_handler_frame Tsh cfg fb 4 fields actors target start work ep old F (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    unfold fields, req, F, delay_handler_frame, delay_search_frame, ConfigDispatch.record_resources, ConfigDispatch.fields_at.
    cbn [ConfigDispatch.record_state ConfigDispatch.width ConfigDispatch.words ConfigDispatch.diagnostic map app fold_right_sepcon]. cancel. }
  assert (Len : Zlength fields = 4) by (unfold fields; rewrite Zlength_map; reflexivity).
  destruct (fair_reader_delay_returns points program call run ep opened log ids jm (handler_cont req cfg fb (commit_cont ve te k))
    b ofs fb 4 fields Tsh actors target start work old F n Linked Exec Fairly Owner Heap ltac:(lia) Len
    eq_refl eq_refl eq_refl readable_share_top Start Work Bound Valid HandlerFrame Current)
    as (returned & answer & err & after & events & Later & (At & Open) & Segment & Image & FinalHeap & Answer & Post).
  set (reply := ConfigDispatch.DelayReply answer).
  assert (Reply : ConfigDispatch.record_reply_ok req reply) by exact Answer.
  assert (Addresses : handler_reply_addresses (Clight.globalenv program) gv reply).
  { unfold reply. destruct answer; [exact I | exact Address]. }
  assert (Pointer : pointer_test (m_dry after) (ConfigDispatch.record_result gv reply) (if answer then false else true)).
  { unfold reply. destruct answer as [update |].
    - left. exact (conj eq_refl eq_refl).
    - change (pointer_test (m_dry after) (gv ___stringlit_15) true).
      eapply (cstring_pointer_test after Ers (ConfigWords.bytes "invalid DELAY"%string) (gv ___stringlit_15) VST.msl.seplog.TT).
      + apply readable_Ers.
      + eapply WritevMemory.use_derives; [|exact Post].
        unfold delay_handler_frame, delay_search_frame, F, ConfigTask.literal_text. cancel. }
  destruct (fair_reader_checks_handler_reply points program call run ep gv req reply cfg fb k ve te (m_dry after)
    (if answer then false else true) returned Linked Exec Fairly Reply Addresses Pointer At)
    as (j & End & Final & In & Out & Libc & _ & Handle & _).
  exists j, answer, err, after, (events ++ []). fold reply. split; [lia |]. split.
  - split.
    + unfold reply in Final. now destruct answer.
    + unfold reader_open_frame. now rewrite Libc, Handle.
  - split.
    + eapply reader_number_append; [exact Segment |]. exact (conj End (conj In (conj Out (ReaderEventsEmpty run returned j)))).
    + refine (conj Image (conj FinalHeap (conj Reply _))). eapply WritevMemory.use_derives; [|exact Post].
      unfold reply, fields, req, F, delay_handler_frame, delay_search_frame, ConfigDispatch.record_resources, ConfigDispatch.fields_at.
      cbn [ConfigDispatch.final_record_state ConfigDispatch.width ConfigDispatch.words ConfigDispatch.diagnostic map app fold_right_sepcon]. fold cfg. cancel.
Qed.
