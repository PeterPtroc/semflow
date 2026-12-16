From Coq Require Import Lia List Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigDelayNumbers ConfigDispatch ConfigHeapCalls ConfigInit ConfigNumber
  ConfigNumberCall ConfigOwned ConfigReadStart ConfigReadCommitStep ConfigReadTokenControl ConfigRecordDispatchStep
  MainReadParser ProcessCore ProductionExecution ProductionReaderEntry ProductionReaderField ProductionSingleRoot
  ProductionReaderDelay ProductionReaderSetup ProductionReaderSetupActors.
From SemFlow Require ConfigReadCleanup ConfigReadFlow ConfigTask ConfigWords Input ProcessInput ProgramLink ProductionDiagnostics WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Instance setup_word_default : Inhabitant ConfigTask.Word := ConfigTask.word Vundef [].
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Definition setup_reply_frame ws cfg fb gv ep e capacity counts R :=
  setup_number_frame ws fb ep e (building cfg capacity counts (init_actors 0 counts) * setup_literals gv * R)%logic.

Definition setup_reply (ws : list ConfigTask.Word) reply capacity counts :=
  init_reply_ok ws reply /\
  match reply with
  | Some conf => capacity = ConfigTask.vord (Input.capacity conf) /\ counts = configuration_counts conf
  | None => True
  end.

Theorem fair_reader_setup_groups_return points program call run ep opened log ids jm k te cap cnt b ofs fb
    ws gv capacity prior previous e R n :
  let cfg := Vptr b ofs in
  let ve := setup_env cap cnt in
  let cval := ConfigTask.vord capacity in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv _roles -> return_address_matches (Clight.globalenv program) gv _types ->
  heap_matches ids jm -> Zlength ws = 6 -> Forall no_space ws -> ConfigTask.bounded (Znth 1 ws) 2 32 capacity ->
  0 <= Zlength prior <= 4 -> parsed_counts ws prior ->
  PTree.get _group te = Some (size_word (Zlength prior)) -> PTree.get _config te = Some cfg ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  (setup_cells cap cnt cval previous * setup_reply_frame ws cfg fb gv ep e cval prior R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_setup setup_groups (setup_groups_k k) ve te (m_dry jm)) ->
  exists j (reply : option Input.Configuration) counts err after events,
    reader_number_current call run ep opened log ids j
      (Clight.Returnstate (Val.of_bool (if reply then true else false)) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ setup_reply ws reply cval counts /\
    setup_reply_frame ws cfg fb gv ep err cval counts R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Role Kind Heap Width Space Capacity.
  set (cfg := Vptr b ofs) in *.
  set (ve := setup_env cap cnt) in *.
  set (cv := ConfigTask.vord capacity) in *.
  set (move := fun s t pos => ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids s t pos Linked Exec Fairly).
  assert (Drain : forall fuel counts prev err memory temps pos,
    (Z.to_nat (4 - Zlength counts) <= fuel)%nat -> heap_matches ids memory ->
    0 <= Zlength counts <= 4 -> parsed_counts ws counts ->
    PTree.get _group temps = Some (size_word (Zlength counts)) -> PTree.get _config temps = Some cfg ->
    PTree.get _fields temps = Some (Vptr fb Ptrofs.zero) ->
    (setup_cells cap cnt cv prev * setup_reply_frame ws cfg fb gv ep err cv counts R)%logic (m_phi memory) ->
    reader_number_current call run ep opened log ids pos (Clight.State linked_setup setup_groups (setup_groups_k k) ve temps (m_dry memory)) ->
    exists j (reply : option Input.Configuration) completed err' after events,
      reader_number_current call run ep opened log ids j
        (Clight.Returnstate (Val.of_bool (if reply then true else false)) (Clight.call_cont k) (m_dry after)) /\
      reader_number_segment run pos events j /\ image_frame (m_dry memory) (m_dry after) /\ heap_matches ids after /\ setup_reply ws reply cv completed /\
      setup_reply_frame ws cfg fb gv ep err' cv completed R (m_phi after)).
  { intro fuel. induction fuel as [fuel IH] using (well_founded_induction lt_wf).
    intros counts prev err memory temps pos Rank HeapAt Bounds Prefix Group Config Fields Frame At.
    set (g := Zlength counts) in *.
    destruct (Z_lt_ge_dec g 4) as [More | Complete].
    - assert (Index : 0 <= g < 4) by lia.
      destruct (fair_reader_setup_group_number points program call run ep opened log ids memory k cfg fb cap cnt temps ws g
        cv prev err (building cfg cv counts (init_actors 0 counts) * setup_literals gv * R)%logic pos
        Linked Exec Fairly Owner HeapAt Width Space Index Group Fields Config Frame At)
        as (tested & answer & err' & tested_te & parsed & Later & Tested & Number & ParseImage & ParsedHeap & Answer & ParsedFrame
            & CurrentGroup & CurrentFields & CurrentConfig).
      destruct answer as [count |].
      + assert (WriteFrame : (setup_cells cap cnt cv (ConfigTask.vord count) * building cfg cv counts (init_actors 0 counts) *
           (setup_number_frame ws fb ep err' (setup_literals gv * R)))%logic (m_phi parsed)).
        { eapply WritevMemory.use_derives; [|exact ParsedFrame]. unfold setup_number_frame. cancel; apply VST.msl.seplog.derives_refl. }
        destruct (fair_reader_setup_writes_group_count points program call run ep opened log ids parsed k cap cnt b ofs tested_te count
          cv counts (init_actors 0 counts) (setup_number_frame ws fb ep err' (setup_literals gv * R)%logic) tested
          Linked Exec Fairly ParsedHeap Index CurrentConfig CurrentGroup WriteFrame Tested)
          as (stored & stored_mem & Stored & StoreSegment & StoreImage & StoredHeap & StoredFrame).
        set (stored_te := PTree.set _t'8 (ConfigTask.vord count) tested_te) in *.
        assert (CountBound : 1 <= count <= 8) by exact (proj2 Answer).
        assert (Room : Zlength (init_actors 0 counts) + count <= 32).
        { pose proof (init_actors_bound 0 counts (parsed_counts_bound ws counts Prefix)). unfold g in More. lia. }
        set (Remaining := setup_number_frame ws fb ep err' R).
        assert (ActorFrame : (building cfg cv (counts ++ [count]) (init_actors 0 counts) * setup_literals gv *
          (setup_cells cap cnt cv (ConfigTask.vord count) * Remaining))%logic (m_phi stored_mem)).
        { eapply WritevMemory.use_derives; [|exact StoredFrame]. unfold Remaining, setup_number_frame, cfg. cancel. }
        destruct (fair_reader_setup_completes_group_actors points program call run ep opened log ids stored_mem k stored_te
          cap cnt b ofs fb cv (counts ++ [count]) (init_actors 0 counts) gv g count Remaining stored
          Linked Exec Fairly StoredHeap Index CountBound Room Role Kind
          ltac:(unfold stored_te; now rewrite (@PTree.gso val _group _t'8) by discriminate)
          ltac:(unfold stored_te; now rewrite (@PTree.gso val _config _t'8) by discriminate)
          ltac:(unfold stored_te; now rewrite (@PTree.gso val _fields _t'8) by discriminate) ActorFrame Stored)
          as (advanced & next_te & advanced_mem & Advanced & Actors & ActorsImage & AdvancedHeap & AdvancedFrame & Group' & Config' & Fields').
        set (next_counts := counts ++ [count]).
        assert (NextLen : Zlength next_counts = g + 1).
        { unfold next_counts, g. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
        assert (NextFrame : (setup_cells cap cnt cv (ConfigTask.vord count) *
          setup_reply_frame ws cfg fb gv ep err' cv next_counts R)%logic (m_phi advanced_mem)).
        { eapply WritevMemory.use_derives; [|exact AdvancedFrame]. unfold Remaining, setup_reply_frame, setup_number_frame.
          unfold next_counts. rewrite (init_actors_next 0 counts count), Z.add_0_l. unfold g, cfg. cancel. }
        assert (NextPrefix : parsed_counts ws next_counts) by (apply parsed_counts_append; assumption).
        assert (NextFuel : (Z.to_nat (4 - Zlength next_counts) < fuel)%nat) by (rewrite NextLen; lia).
        destruct (IH _ NextFuel next_counts (ConfigTask.vord count) err' advanced_mem next_te advanced (Nat.le_refl _) AdvancedHeap
          ltac:(lia) NextPrefix ltac:(now rewrite NextLen) Config' Fields' NextFrame Advanced)
          as (j & reply & completed & final_err & after & events & Final & After & NextImage & Rest).
        exists j, reply, completed, final_err, after, (ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal :: events).
        refine (conj Final (conj _ (conj _ Rest))); [|exact (image_join _ _ _ ParseImage
          (image_join _ _ _ StoreImage (image_join _ _ _ ActorsImage NextImage)))].
        eapply (ProductionReaderDelay.reader_number_append run pos advanced j [_] events); [|exact After].
        exact (ProductionReaderDelay.reader_number_append run pos stored advanced [_] []
          (ProductionReaderDelay.reader_number_append run pos tested stored [_] [] Number StoreSegment) Actors).
      + destruct (ProductionReaderSetup.setup_returns (Clight.globalenv program) cap cnt tested_te
          (Clight.Kseq setup_group_update (setup_group_k k)) parsed ids cv prev _ false ParsedHeap ParsedFrame)
          as (after & Return & Drop & AfterHeap & Post).
        destruct (move _ _ tested Return Tested) as (j & Final & Exit).
        exists j, None, counts, err', after, [ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal].
        refine (conj Final (conj _ (conj (image_join _ _ _ ParseImage Drop) (conj AfterHeap (conj _ Post))))).
        * exact (ProductionReaderDelay.reader_number_append run pos tested j [_] [] Number Exit).
        * split; [|exact I]. intros (conf & _ & Legal).
          exact (Answer (Znth g (configuration_counts conf)) (Legal g Index)).
    - assert (End : g = 4) by lia.
      pose proof (setup_group_tests_index (Clight.globalenv program) ve temps k (m_dry memory) g Bounds Group) as ExitLoop.
      rewrite End, Z.ltb_irrefl in ExitLoop.
      destruct (move _ _ pos ExitLoop At) as (finishing & AtReturn & Leaving).
      destruct (ProductionReaderSetup.setup_returns (Clight.globalenv program) cap cnt temps k memory ids cv prev _ true HeapAt Frame)
        as (after & Return & Drop & AfterHeap & Post).
      destruct (move _ _ finishing Return AtReturn) as (j & Final & Exit).
      set (conf := completed_config capacity counts).
      assert (Counts : configuration_counts conf = counts) by (apply configuration_count_list; exact End).
      exists j, (Some conf), counts, err, after, []. refine (conj Final (conj _ (conj Drop (conj AfterHeap (conj _ Post))))).
      + exact (ProductionReaderDelay.reader_number_append run pos finishing j [] [] Leaving Exit).
      + split.
        * split; [exact Capacity |]. intros i Index. rewrite Counts. apply Prefix. lia.
        * exact (conj eq_refl (eq_sym Counts)). }
  intros Bounds Prefix Group Config Fields Frame At.
  exact (Drain (Z.to_nat (4 - Zlength prior)) prior previous e jm te n (Nat.le_refl _) Heap Bounds Prefix Group Config Fields Frame At).
Qed.

Theorem fair_reader_setup_returns points program call run ep opened log ids jm k b ofs fb ws gv old R n :
  let cfg := Vptr b ofs in
  let entry := Clight.Callstate (Ctypes.Internal linked_setup) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv _roles -> return_address_matches (Clight.globalenv program) gv _types ->
  heap_matches ids jm -> Zlength ws = 6 -> Forall no_space ws ->
  setup_reply_frame ws cfg fb gv ep old (ConfigTask.vord 0) [] R (m_phi jm) ->
  reader_number_current call run ep opened log ids n entry ->
  exists j (reply : option Input.Configuration) capacity counts err after events,
    (n < j)%nat /\ reader_number_current call run ep opened log ids j
      (Clight.Returnstate (Val.of_bool (if reply then true else false)) (Clight.call_cont k) (m_dry after)) /\
    reader_number_segment run n events j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ setup_reply ws reply capacity counts /\
    setup_reply_frame ws cfg fb gv ep err capacity counts R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Role Kind Heap Width Space Owned Root.
  set (cfg := Vptr b ofs) in *.
  destruct (fair_reader_setup_capacity points program call run ep opened log ids jm k cfg fb ws old
    (building cfg (ConfigTask.vord 0) [] [] * setup_literals gv * R)%logic n Linked Exec Fairly Owner Heap Width Space Owned Root)
    as (tested & answer & err & cap & cnt & te & parsed & Later & Tested & CapacitySegment & ParseImage & ParsedHeap & Answer & ParsedFrame & Config & Fields).
  destruct answer as [c |].
  - set (cv := ConfigTask.vord c) in *.
    assert (WriteFrame : (setup_cells cap cnt cv Vundef * building cfg (ConfigTask.vord 0) [] [] *
      setup_number_frame ws fb ep err (setup_literals gv * R))%logic (m_phi parsed)).
    { eapply WritevMemory.use_derives; [|exact ParsedFrame]. unfold setup_number_frame. cancel; apply VST.msl.seplog.derives_refl. }
    destruct (fair_reader_setup_enters_groups points program call run ep opened log ids parsed k cap cnt b ofs te c
      (setup_number_frame ws fb ep err (setup_literals gv * R)%logic) tested Linked Exec Fairly ParsedHeap Config WriteFrame Tested)
      as (entered & entered_mem & Entered & ToGroups & EnterImage & EnteredHeap & EnteredFrame).
    assert (LoopFrame : (setup_cells cap cnt cv Vundef * setup_reply_frame ws cfg fb gv ep err cv [] R)%logic (m_phi entered_mem)).
    { eapply WritevMemory.use_derives; [|exact EnteredFrame]. unfold setup_reply_frame, setup_number_frame, cfg, cv.
      cbn [init_actors]. cancel. }
    destruct (fair_reader_setup_groups_return points program call run ep opened log ids entered_mem k (setup_group_temps c te)
      cap cnt b ofs fb ws gv c [] Vundef err R entered Linked Exec Fairly Owner Role Kind EnteredHeap Width Space Answer
      ltac:(rewrite Zlength_nil; lia) ltac:(unfold parsed_counts; rewrite Zlength_nil; intros; lia) (PTree.gss _ _ _)
      ltac:(unfold setup_group_temps; now rewrite (@PTree.gso val _config _group), (@PTree.gso val _config _t'10) by discriminate)
      ltac:(unfold setup_group_temps; now rewrite (@PTree.gso val _fields _group), (@PTree.gso val _fields _t'10) by discriminate)
      LoopFrame Entered) as (j & reply & counts & final_err & after & events & Final & Exit & LoopImage & Rest).
    exists j, reply, cv, counts, final_err, after, (ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal :: events).
    split; [pose proof (proj1 ToGroups); pose proof (proj1 Exit); lia |]. refine (conj Final (conj _ (conj (image_join _ _ _ ParseImage (image_join _ _ _ EnterImage LoopImage)) Rest))).
    eapply (ProductionReaderDelay.reader_number_append run n entered j [_] events); [|exact Exit].
    exact (ProductionReaderDelay.reader_number_append run n tested entered [_] [] CapacitySegment ToGroups).
  - destruct (ProductionReaderSetup.setup_returns (Clight.globalenv program) cap cnt te (Clight.Kseq setup_after_capacity k) parsed ids
      Vundef Vundef _ false ParsedHeap ParsedFrame) as (after & Return & Drop & AfterHeap & Post).
    destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ tested
      Linked Exec Fairly Return Tested) as (j & Final & Exit).
    exists j, None, (ConfigTask.vord 0), [], err, after, [ProcessInput.InputMemory (root_pid call) ProcessInput.ParseDecimal].
    split; [pose proof (proj1 Exit); lia |]. refine (conj Final (conj _ (conj (image_join _ _ _ ParseImage Drop) (conj AfterHeap (conj _ Post))))).
    + exact (ProductionReaderDelay.reader_number_append run n tested j [_] [] CapacitySegment Exit).
    + split; [|exact I]. intros (conf & Cap & _). exact (Answer (Input.capacity conf) Cap).
Qed.

Theorem fair_reader_setup_checks_result points program call run ep opened log ids jm k ve te gv b ofs fb
    keyword cap pa pb ca cb old R n :
  let cfg := Vptr b ofs in
  let req := Setup keyword cap pa pb ca cb in
  let field_ptr := Vptr fb Ptrofs.zero in
  let entry := Clight.Callstate (Ctypes.Internal linked_setup) [cfg; field_ptr]
    (handler_cont req cfg fb (commit_cont ve te k)) (m_dry jm) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv _roles -> return_address_matches (Clight.globalenv program) gv _types ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_14 ->
  heap_matches ids jm -> ready req ->
  (fold_right_sepcon (record_state cfg gv req ++ record_resources Tsh field_ptr ep old gv req) * R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n entry ->
  exists j (answer : option Input.Configuration) capacity counts err after events,
    let reply := SetupReply answer capacity counts in
    let final := match answer with
      | Some _ => Clight.State linked_reader record_release (reader_token_cont k) ve
          (committed_success_temps te) (m_dry after)
      | None => Clight.State linked_reader ConfigReadFlow.reader_report
          (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve (committed_reply_temps te (gv ___stringlit_14)) (m_dry after)
      end in
    (n < j)%nat /\ reader_number_current call run ep opened log ids j final /\
    reader_number_segment run n events j /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ record_reply_ok req reply /\
    (fold_right_sepcon (final_record_state cfg gv req reply ++ record_resources Tsh field_ptr ep err gv req) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Role Kind Address Heap Ready Own Current.
  set (cfg := Vptr b ofs) in *.
  set (req := Setup keyword cap pa pb ca cb) in *.
  set (ws := words req).
  set (F := (ConfigTask.literal_text gv ___stringlit_14 "invalid CONFIG"%string * R)%logic).
  assert (HandlerFrame : setup_reply_frame ws cfg fb gv ep old (ConfigTask.vord 0) [] F (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    unfold ws, req, F, setup_reply_frame, setup_number_frame, setup_fields_at, field_texts, record_resources, fields_at.
    cbn [record_state width words diagnostic init_actors map app fold_right_sepcon]. cancel. }
  destruct (fair_reader_setup_returns points program call run ep opened log ids jm (handler_cont req cfg fb (commit_cont ve te k))
    b ofs fb ws gv old F n Linked Exec Fairly Owner Role Kind Heap eq_refl Ready HandlerFrame Current)
    as (returned & answer & capacity & counts & err & after & events & Later & (At & Open) & Segment & Image & FinalHeap & Answer & Post).
  set (reply := SetupReply answer capacity counts).
  assert (Reply : record_reply_ok req reply) by exact Answer.
  assert (Addresses : handler_reply_addresses (Clight.globalenv program) gv reply).
  { unfold reply. destruct answer; [exact I | exact Address]. }
  assert (Pointer : pointer_test (m_dry after) (record_result gv reply) (if answer then false else true)).
  { unfold reply. destruct answer as [conf |].
    - left. exact (conj eq_refl eq_refl).
    - change (pointer_test (m_dry after) (gv ___stringlit_14) true).
      eapply (cstring_pointer_test after Ers (ConfigWords.bytes "invalid CONFIG"%string) (gv ___stringlit_14) VST.msl.seplog.TT).
      + apply readable_Ers.
      + eapply WritevMemory.use_derives; [|exact Post].
        unfold setup_reply_frame, setup_number_frame, F, ConfigTask.literal_text. cancel. }
  destruct (fair_reader_checks_handler_reply points program call run ep gv req reply cfg fb k ve te (m_dry after)
    (if answer then false else true) returned Linked Exec Fairly Reply Addresses Pointer At)
    as (j & End & Final & In & Out & Libc & _ & Handle & _).
  exists j, answer, capacity, counts, err, after, (events ++ []). fold reply. split; [lia |]. split.
  - split.
    + unfold reply in Final. now destruct answer.
    + unfold reader_open_frame. now rewrite Libc, Handle.
  - split.
    + eapply ProductionReaderDelay.reader_number_append; [exact Segment |]. exact (conj End (conj In (conj Out (ReaderEventsEmpty run returned j)))).
    + refine (conj Image (conj FinalHeap (conj Reply _))). eapply WritevMemory.use_derives; [|exact Post].
      unfold reply, ws, req, F, setup_reply_frame, setup_number_frame, setup_fields_at, field_texts, record_resources, fields_at, cfg.
      cbn [final_record_state width words diagnostic map app fold_right_sepcon]. cancel.
Qed.
