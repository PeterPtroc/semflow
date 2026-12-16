From Coq Require Import Lia List Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionConfigImage ProductionReaderImage ConfigClight ConfigHeapCalls ConfigOwned ConfigReadAssembly
  ConfigReadCopyStep ConfigReadEndStep ConfigReadFieldStep ConfigReadFlow ConfigReadInvariant
  ConfigReadOpen ConfigReadOpenStep ConfigReadPrefix ConfigReadStart ConfigReadTokenControl
  ConfigRecordSizeStep MainReadParser ProcessCore ProcessInput ProductionExecution ProductionReaderDelay
  ProductionReaderEntry ProductionReaderField ProductionReaderWidth.
From SemFlow Require ConfigReadCleanup ConfigTask ConfigWords ProductionDiagnostics ProgramLink WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition word_open_temps count te current width :=
  if Z.eq_dec count 0 then width_reply_temps te current width else te.

Definition word_width_events pid count phase bytes :=
  if Z.eq_dec count 0 then arity_comparisons pid (configured phase) bytes else [].

Definition token_report_head k ve te m :=
  Clight.State linked_reader reader_report (Clight.Kseq ConfigReadCleanup.reader_cleanup k) ve te m.

(* One live token always reaches the actual copy result, except when the
   first token of a record is rejected by the actual record_size call. *)
Theorem fair_reader_opens_and_copies_token points program call run ep opened log k ve te jm
    fb slots phase count expected current word sh raw label gv bad err ids R n :
  let ge := Clight.globalenv program in
  let kw := ConfigTask.word word raw in let bytes := ConfigTask.word_bytes kw in
  let width := choose_new count expected (grammar_width phase kw) in
  let temps := word_open_temps count te current width in
  let prefix := word_width_events (root_pid call) count phase bytes in
  let head := reader_token_head k ve te (m_dry jm) in
  let p := process None ep (Running head) in
  let has := configured phase in
  let keep := (field_error_string label * (reader_width_resources gv * R))%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  stream_owner opened = root_pid call -> width_literal_symbols ge gv ->
  PTree.get width_site ve = None -> PTree.get (keyword_error_label has) ve = None ->
  Genv.find_symbol ge (keyword_error_label has) = Some bad -> gv (bad_keyword_symbol has) = Vptr bad Ptrofs.zero ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _strdup ve = None ->
  PTree.get linked_copy_label ve = None -> Genv.find_symbol ge linked_copy_label = Some label ->
  PTree.get _word te = Some word -> PTree.get _count te = Some (size_word count) ->
  PTree.get _expected te = Some (size_word expected) -> PTree.get _line_no te = Some (size_word current) ->
  PTree.get _has_config te = Some (Val.of_bool has) ->
  0 <= count < 6 -> (count <> 0 -> count < expected <= 6) -> Zlength slots = 6 ->
  readable_share sh -> heap_matches ids jm -> copy_frame p fb slots sh word bytes err ids keep (m_phi jm) ->
  reader_number_current call run ep opened log ids n head ->
  (count = 0 /\ grammar_width phase kw = 0 /\
   exists j, reader_number_segment run n prefix j /\
     reader_number_current call run ep opened log ids j
       (token_report_head k ve (width_error_te te current (Vptr bad Ptrofs.zero)) (m_dry jm))) \/
  (0 < width /\ exists j reply after e,
     reader_number_segment run n (prefix ++ [InputMemory (root_pid call) (DuplicateReaderAllocation ids reply)]) j /\
     reader_number_current call run ep opened log (ConfigTask.duplicate_allocations ids reply) j
       (after_reader_field k ve temps count width label reply (m_dry after)) /\
     ConfigTask.duplicate_result ids bytes reply /\ slot_image fb (m_dry jm) (m_dry after) /\ heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
     copied_frame p fb slots count sh word bytes e ids reply keep (m_phi after)).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner WidthSymbols Local BadLocal BadSymbol BadAddr Fields Shadow ErrorLocal ErrorSymbol
    Word Count Expected Line Has Bounds OldWidth Slots Read Heap Owned Root.
  set (kw := ConfigTask.word word raw) in *. set (bytes := ConfigTask.word_bytes kw) in *.
  set (width := choose_new count expected (grammar_width phase kw)) in *.
  set (temps := word_open_temps count te current width) in *.
  set (head := reader_token_head k ve te (m_dry jm)) in *.
  set (prefix := word_width_events (root_pid call) count phase bytes) in *.
  set (keep := (field_error_string label * (reader_width_resources gv * R))%logic) in *.
  assert (WordFrame : (cstring sh bytes word * (reader_width_resources gv *
    (copy_slots fb slots * ConfigNumber.errno_at ep err * heap_ids ids * (field_error_string label * R))))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold copy_frame, dup_resources, keep.
    cbn [errno_cell]. cancel. }
  assert (AfterOpen : (count = 0 /\ grammar_width phase kw = 0 /\
      exists j, reader_number_segment run n prefix j /\
        reader_number_current call run ep opened log ids j
           (token_report_head k ve (width_error_te te current (Vptr bad Ptrofs.zero)) (m_dry jm))) \/
    (count < width <= 6 /\ exists j, reader_number_segment run n prefix j /\
        reader_number_current call run ep opened log ids j (word_copy_entry k ve temps (m_dry jm)))).
  { unfold width, choose_new, temps, word_open_temps, prefix, word_width_events.
    destruct (Z.eq_dec count 0) as [Zero | Nonzero].
    - pose proof (grammar_width_fits phase kw) as Limit.
      destruct (fair_reader_opens_record points program call run ep opened log ids jm k ve te current phase word sh raw gv bad
        _ n Linked Exec Fairly Owner WidthSymbols Local BadLocal BadSymbol BadAddr Word ltac:(now rewrite Zero in Count)
        Line Has Read WordFrame Root) as (j & Events & End).
      fold kw bytes in End, Events.
      destruct (Z.eqb (grammar_width phase kw) 0) eqn:Width.
      + left. apply Z.eqb_eq in Width. exact (conj Zero (conj Width (ex_intro _ j (conj Events End)))).
      + right. apply Z.eqb_neq in Width. split; [lia|]. exists j. split; [exact Events|].
        assert (WidthIs : width = grammar_width phase kw) by (unfold width, choose_new; now rewrite Zero).
        now rewrite WidthIs.
    - right. split; [exact (OldWidth Nonzero)|].
      exact (fair_reader_continues_pending_record points program call run ep opened log ids jm k ve te
        word bytes sh count _ n Linked Exec Fairly ltac:(lia) Count Word Read WordFrame Root). }
  destruct AfterOpen as [Reject | (Range & j & Prefix & At & Handle & Open & Log & Alloc)]; [now left|].
  assert (CopyCount : PTree.get _count temps = Some (size_word count)).
  { unfold temps, word_open_temps. destruct (Z.eq_dec count 0); [|exact Count].
    unfold width_reply_temps, opening_line_temps. now rewrite !PTree.gso by discriminate. }
  assert (CopyWidth : PTree.get _expected temps = Some (size_word width)).
  { unfold temps, word_open_temps, width, choose_new. destruct (Z.eq_dec count 0);
      [apply PTree.gss | exact Expected]. }
  assert (CopyWord : PTree.get _word temps = Some word).
  { unfold temps, word_open_temps. destruct (Z.eq_dec count 0); [|exact Word].
    unfold width_reply_temps, opening_line_temps. now rewrite !PTree.gso by discriminate. }
  right. split; [lia|].
  set (p := process None ep (Running (word_copy_entry k ve temps (m_dry jm)))).
  assert (Copy : copy_frame p fb slots sh word bytes err (allocations (libc (at_state run j))) keep (m_phi jm)).
  { rewrite Alloc. exact Owned. }
  destruct (fair_reader_copies_field points program call run ep opened log k ve temps jm fb slots count width
    label sh word bytes err (reader_width_resources gv * R)%logic j Linked Exec Fairly At Handle Open Owner Log
    ltac:(lia) (proj2 Range) Slots CopyCount CopyWidth CopyWord Fields Shadow ErrorLocal ErrorSymbol Read
    ltac:(now rewrite Alloc) Copy) as (done_at & reply & after & e & Later & Events & Final & Reply & Image & Kept & Post
      & FinalOpen & FinalLog & FinalAlloc & In & Out & FinalHandle).
  rewrite Alloc in Events, Reply, Kept, Post, FinalAlloc.
  exists done_at, reply, after, e.
  assert (Suffix : reader_number_segment run j [InputMemory (root_pid call) (DuplicateReaderAllocation ids reply)] done_at)
    by exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Events))).
  exact (conj (ProductionReaderDelay.reader_number_append _ _ _ _ _ _ Prefix Suffix)
    (conj (conj Final (conj FinalHandle (conj FinalOpen (conj FinalLog FinalAlloc)))) (conj Reply (conj Image (conj Kept Post))))).
Qed.
