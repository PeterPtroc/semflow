From Coq Require Import Lia List Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Globalenvs.
From SemFlow Require Import ProductionConfigImage ProductionReaderImage ConfigClight ConfigHeap ConfigHeapCalls ConfigOwned ConfigGetline ConfigReadStart ConfigReadFields ConfigReadCleanup
  ConfigReadAssembly ConfigReadCommit ConfigReadCommitStep ConfigReadCopyStep ConfigReadEndStep ConfigReadFieldReleaseStep
  ConfigReadTokenControl MainReadParser ProcessCore ProcessInput ProcessInputRelease
  ProductionExecution ProductionReaderEntry ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigReadStack ConfigReadReleaseStep ConfigWords ProgramLink ProductionDiagnostics ProductionInput
  WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Local Lemma memory_reply_at_free p kind ptr k m returned :
  input_memory_call p kind (free_request ptr k m) returned ->
  exists before after, kind = ReleaseReaderAllocation before after /\
    free_call before (free_request ptr k m) after returned.
Proof.
  destruct kind; cbn [input_memory_call]; try solve [inversion 1].
  intro Call. repeat eexists. exact Call.
Qed.

(* The verified dry free supplies one enabled reply. The actual reply is
   forced to use the current heap table and to agree by block uniqueness. *)
Theorem fair_reader_free_reply points program call run ep opened log ptr k jm before after returned n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (free_request ptr k (m_dry jm)) (at_state run n) ->
  output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
  stream_owner opened = root_pid call -> diagnostics (libc (at_state run n)) = Some log ->
  allocations (libc (at_state run n)) = before -> heap_matches before jm ->
  free_call before (free_request ptr k (m_dry jm)) after returned ->
  exists j, (n <= j)%nat /\ action_at run j = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root call ep returned (at_state run (S j)) /\
    input_stream (libc (at_state run (S j))) = Some opened /\ diagnostics (libc (at_state run (S j))) = Some log /\
    allocations (libc (at_state run (S j))) = after /\ disk_input (at_state run (S j)) = disk_input (at_state run n) /\
    disk_output (at_state run (S j)) = disk_output (at_state run n) /\ output_handle (at_state run (S j)) = None.
Proof.
  intros Linked Exec Fairly At Handle Open Owner Log Alloc Heap Call.
  destruct (fair_reader_memory_call_reply points program call run ep opened log EF_free _ _ _ _ k (m_dry jm) n
    Linked Exec Fairly eq_refl At Handle Open Owner Log)
    as (j & kind & ids & result & code & Later & Seen & Class & Called & Heaps & Returned
      & StillOpen & StillLog & StillLedger & In & Out & StillHandle).
  { exists (ReleaseReaderAllocation before after), after, returned. exact (conj Call (conj Alloc eq_refl)). }
  destruct (memory_reply_at_free _ _ _ _ _ _ Called) as (actual_before & actual_after & -> & Actual).
  cbn [input_memory_heaps] in Heaps. destruct Heaps as (Current & ->).
  rewrite Alloc in Current. subst actual_before.
  destruct (free_call_functional _ _ _ _ _ _ (proj2 (proj2 Heap)) Actual Call) as (-> & ->).
  cbn [ProductionInput.reader_reply] in Class. injection Class as <-.
  exists j. exact (conj Later (conj Seen (conj Returned (conj StillOpen (conj StillLog (conj StillLedger
    (conj In (conj Out StillHandle)))))))).
Qed.

Local Lemma reader_free_image ids rest ptr k m after :
  free_call ids (free_request ptr k m) rest (Clight.Returnstate Vundef k after) -> image_frame m after.
Proof.
  intro Call. inversion Call; subst. match goal with H : libc_free _ _ _ _ _ |- _ => inversion H; subst end.
  - now intros d b Before.
  - eapply image_free; eassumption.
Qed.

Theorem fair_reader_field_release points program call run ep opened log code ve te k jm index dst b fn
    pending a released slots left right R n :
  let before := (left ++ (pending ++ [a])) ++ right in
  let rest := (left ++ pending) ++ right in
  let event := InputMemory (root_pid call) (ReleaseReaderAllocation before rest) in
  let i := Zlength pending in
  let loop := field_cleanup index dst in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  single_root call ep (Clight.State code loop k ve te (m_dry jm)) (at_state run n) ->
  reader_open_frame (at_state run n) opened log before -> index <> _count ->
  PTree.get _count te = Some (size_word (i + 1)) ->
  PTree.get _fields ve = Some (b, field_array) -> PTree.get _free ve = None ->
  Genv.find_symbol (Clight.globalenv program) _free = Some fn ->
  Genv.find_funct_ptr (Clight.globalenv program) fn = Some free_external ->
  0 < id_size a -> Zlength (field_slots (pending ++ a :: released) slots) = 6 ->
  heap_matches before jm ->
  field_release_frame b (pending ++ a :: released) slots (pending ++ [a]) left right R (m_phi jm) ->
  exists j after,
    (n < j)%nat /\ single_root call ep (Clight.State code loop k ve
      (field_release_temps index dst (id_pointer a) i te) (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log rest /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j [event] /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches rest after /\
    field_release_frame b (pending ++ a :: released) slots pending left right R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Root Frame Index Count Fields Shadow Symbol Found Size Extent Heap Own.
  destruct Frame as (Handle & Open & Log & Ledger).
  set (kont := field_release_cont code ve te index dst (id_pointer a) (Zlength pending) k).
  pose proof (reader_field_owned_prefix (Clight.globalenv program) code ve te k jm index dst b fn pending a released slots
    left right R Index Count Fields Shadow Symbol Found Extent Own) as Enter.
  destruct (release_tail_field jm b pending a released slots left right R kont Size Heap Own)
    as (after & Free & AfterHeap & Owned).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Enter n Root)
    as (entered & Later & At & In & Out & Libc & _ & Handle' & _).
  destruct (fair_reader_free_reply points program call run ep opened log (id_pointer a) kont jm
      ((left ++ (pending ++ [a])) ++ right) ((left ++ pending) ++ right) _ entered
      Linked Exec Fairly At (eq_trans Handle' Handle) ltac:(now rewrite Libc) Owner ltac:(now rewrite Libc)
      ltac:(now rewrite Libc) Heap Free)
    as (replied & Replies & Seen & Returned & StillOpen & StillLog & StillLedger & StillIn & StillOut & StillHandle).
  pose proof (reader_field_resumes_after_free (Clight.globalenv program) code ve te k (m_dry after)
    index dst (id_pointer a) (Zlength pending)) as Resume.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Resume (S replied) Returned)
    as (j & End & Final & FinalIn & FinalOut & FinalLibc & _ & FinalHandle & _).
  exists j, after. split; [lia |]. split; [exact Final |]. split.
  - unfold reader_open_frame. rewrite FinalLibc, FinalHandle. tauto.
  - rewrite FinalIn, FinalOut. split; [exact (eq_trans StillIn In) |]. split; [exact (eq_trans StillOut Out) |].
    split; [|split; [eapply reader_free_image; exact Free|exact (conj AfterHeap Owned)]].
    eapply ReaderEventsCons with (at_reply := replied); [lia | reflexivity | exact Seen | constructor].
Qed.

Theorem fair_reader_fields_release points program call run ep opened log code ve k index dst b fn
    pending released slots left right R te jm n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  index <> _count -> dst <> _count -> PTree.get _fields ve = Some (b, field_array) -> PTree.get _free ve = None ->
  Genv.find_symbol (Clight.globalenv program) _free = Some fn ->
  Genv.find_funct_ptr (Clight.globalenv program) fn = Some free_external ->
  Zlength (field_slots (pending ++ released) slots) = 6 -> Forall (fun a => 0 < id_size a) pending ->
  PTree.get _count te = Some (size_word (Zlength pending)) -> heap_matches ((left ++ pending) ++ right) jm ->
  field_release_frame b (pending ++ released) slots pending left right R (m_phi jm) ->
  single_root call ep (Clight.State code (field_cleanup index dst) k ve te (m_dry jm)) (at_state run n) ->
  reader_open_frame (at_state run n) opened log ((left ++ pending) ++ right) ->
  exists j events after te',
    (n <= j)%nat /\ single_root call ep (Clight.State code Sskip k ve te' (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log (left ++ right) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j events /\ List.length events = List.length pending /\
    PTree.get _count te' = Some (size_word 0) /\
    (forall id, id <> _count -> id <> index -> id <> dst -> PTree.get id te' = PTree.get id te) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches (left ++ right) after /\ field_release_frame b (pending ++ released) slots [] left right R (m_phi after).
Proof.
  intros Linked Exec Fairly Owner Index Dst Fields Shadow Symbol Found. revert released te jm n.
  induction pending as [|a pending IH] using rev_ind; intros released te jm n Extent Sizes Count Heap Own Root Frame.
  - simpl in Count. rewrite app_nil_r in Heap, Frame.
    pose proof (reader_field_loop_exits (Clight.globalenv program) code ve te k (m_dry jm) index dst Count) as Exits.
    destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Exits n Root)
      as (j & End & Final & In & Out & Libc & _ & Handle & _).
    exists j, [], jm, te. split; [exact End |]. split; [exact Final |]. split.
    + unfold reader_open_frame. now rewrite Libc, Handle.
    + split; [exact In |]. split; [exact Out |]. split; [constructor |].
      exact (conj eq_refl (conj Count (conj (fun _ _ _ _ => eq_refl) (conj (fun _ _ H => H) (conj Heap Own))))).
  - replace ((pending ++ [a]) ++ released) with (pending ++ a :: released) in Extent, Own |- *
      by (rewrite <- app_assoc; reflexivity).
    rewrite Zlength_app in Count. change (Zlength [a]) with 1 in Count.
    apply Forall_app in Sizes as [Smaller Tail]. inversion Tail as [|a' rest Size Empty]; subst.
    destruct (fair_reader_field_release points program call run ep opened log code ve te k jm index dst b fn
      pending a released slots left right R n Linked Exec Fairly Owner Root Frame Index Count Fields Shadow
      Symbol Found Size Extent Heap Own)
      as (middle & interim & Later & At & Frame' & In & Out & FirstEvents & StepImage & InterimHeap & Interim).
    set (next_te := field_release_temps index dst (id_pointer a) (Zlength pending) te) in *.
    assert (NextCount : PTree.get _count next_te = Some (size_word (Zlength pending))).
    { unfold next_te, field_release_temps. rewrite PTree.gso by congruence. apply PTree.gss. }
    destruct (IH (a :: released) next_te interim middle Extent Smaller NextCount InterimHeap Interim At Frame')
      as (j & events & after & te' & End & Final & FinalFrame & FinalIn & FinalOut
          & MoreEvents & CountEvents & EndCount & Kept & TailImage & AfterHeap & Owned).
    eexists j, (_ :: events), after, te'. split; [lia |]. split; [exact Final |]. split; [exact FinalFrame |].
    split; [exact (eq_trans FinalIn In) |]. split; [exact (eq_trans FinalOut Out) |]. split.
    + eapply (reader_events_append run n middle j [_] events); [lia | exact FirstEvents | exact MoreEvents].
    + split; [rewrite app_length; simpl; lia |]. split; [exact EndCount |]. split.
      * intros id DifferentCount DifferentIndex DifferentDst.
        rewrite Kept by assumption. unfold next_te, field_release_temps. now rewrite !PTree.gso by assumption.
      * exact (conj (image_join _ _ _ StepImage TailImage) (conj AfterHeap Owned)).
Qed.

Theorem fair_reader_releases_committed_fields points program call run ep opened log k ve te jm fb saved tail left right R n :
  let live := map storage saved in
  let before := (left ++ live) ++ right in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  single_root call ep (Clight.Returnstate nullval (commit_cont ve te k) (m_dry jm)) (at_state run n) ->
  reader_open_frame (at_state run n) opened log before ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _free ve = None ->
  PTree.get _count te = Some (size_word (Zlength live)) -> Zlength (field_slots live tail) = 6 ->
  Forall saved_extent saved -> heap_matches before jm ->
  (copy_slots fb (field_slots live tail) * (saved_texts saved * (heap_ids before * R)))%logic (m_phi jm) ->
  exists j events after temps,
    (n <= j)%nat /\ single_root call ep (Clight.State linked_reader Sskip (reader_token_cont k) ve temps (m_dry after))
      (at_state run j) /\ reader_open_frame (at_state run j) opened log (left ++ right) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j events /\ List.length events = List.length live /\
    PTree.get _count temps = Some (size_word 0) /\ PTree.get _has_config temps = Some (Val.of_bool true) /\
    PTree.get _error temps = Some nullval /\ heap_matches (left ++ right) after /\
    (copy_slots fb (field_slots live tail) * (heap_ids (left ++ right) * R))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Root Frame Fields FreeVar Count Slots Extent Heap Own.
  pose proof ConfigReadReleaseStep.linked_reader_cleanup as CleanupSites. rewrite Linked in CleanupSites.
  destruct CleanupSites as (_ & Free).
  destruct (defmap_callable _ _ _ Free) as (fn & Symbol & Found).
  set (live := map storage saved) in *.
  pose proof (committed_fields_release_frame jm fb saved tail left right R Extent Own) as Ready.
  assert (TempCount : PTree.get _count (committed_success_temps te) = Some (size_word (Zlength live))).
  { unfold committed_success_temps, committed_reply_temps. now rewrite !PTree.gso by discriminate. }
  pose proof (reader_checks_record_reply (Clight.globalenv program) k ve te (m_dry jm) nullval false
    (or_introl (conj eq_refl eq_refl))) as Checks.
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Checks n Root)
    as (entered & Later & At & In & Out & Libc & _ & Handle & _).
  assert (Framed : reader_open_frame (at_state run entered) opened log ((left ++ live) ++ right)).
  { unfold reader_open_frame. now rewrite Libc, Handle. }
  destruct (fair_reader_fields_release points program call run ep opened log linked_reader ve (reader_token_cont k)
      _t'12 _t'18 fb fn live [] tail left right R (committed_success_temps te) jm entered
      Linked Exec Fairly Owner ltac:(discriminate) ltac:(discriminate) Fields FreeVar Symbol Found
      ltac:(now rewrite app_nil_r) (saved_field_sizes _ Extent) TempCount Heap Ready At Framed)
    as (j & events & after & temps & End & Final & FinalFrame & FinalIn & FinalOut & Seen & CountEvents & Zero & Kept & TailImage & AfterHeap & Owned).
  exists j, events, after, temps. split; [lia |]. split; [exact Final |]. split; [exact FinalFrame |].
  split; [exact (eq_trans FinalIn In) |]. split; [exact (eq_trans FinalOut Out) |]. split.
  - eapply reader_events_prepend_silent; eassumption.
  - refine (conj CountEvents (conj Zero (conj _ (conj _ (conj AfterHeap _))))).
    + rewrite Kept by discriminate. apply PTree.gss.
    + rewrite Kept by discriminate. unfold committed_success_temps, committed_reply_temps.
      rewrite PTree.gso by discriminate. apply PTree.gss.
    + eapply WritevMemory.use_derives; [|exact Owned]. unfold field_release_frame, copy_slots.
      rewrite !app_nil_r. cancel.
Qed.

Local Lemma fair_reader_ordinary_open points program call run ep opened log ids source target n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  ProcessInput.ordinary_steps (globalenv program) source target ->
  single_root call ep source (at_state run n) -> reader_open_frame (at_state run n) opened log ids ->
  exists j, (n <= j)%nat /\ single_root call ep target (at_state run j) /\
    reader_open_frame (at_state run j) opened log ids /\ single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly Steps Root Frame.
  destruct (fair_single_root_follows_ordinary_steps program _ call run ep _ _ Linked Exec Fairly Steps n Root)
    as (j & End & Final & Same).
  exists j. split; [exact End |]. split; [exact Final |]. split; [|exact Same].
  destruct Same as (_ & _ & Libc & _ & Handle & _). unfold reader_open_frame. now rewrite Libc, Handle.
Qed.

Theorem fair_reader_line_release points program call run ep opened log code ve te k jm lb fn buffer other R n :
  let line := Vptr lb Ptrofs.zero in
  let event := InputMemory (root_pid call) (ReleaseReaderAllocation (buffer_members buffer ++ other) other) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  PTree.get _line ve = Some (lb, uchar_ptr) -> PTree.get _free ve = None ->
  Genv.find_symbol (globalenv program) _free = Some fn -> Genv.find_funct_ptr (globalenv program) fn = Some free_external ->
  buffer_extent buffer -> heap_matches (buffer_members buffer ++ other) jm ->
  ConfigReadReleaseStep.line_free_input line buffer other R (m_phi jm) ->
  single_root call ep (State code line_cleanup k ve te (m_dry jm)) (at_state run n) ->
  reader_open_frame (at_state run n) opened log (buffer_members buffer ++ other) ->
  exists j after,
    (n < j)%nat /\ single_root call ep (State code Sskip k ve
      (ConfigReadReleaseStep.line_release_temps (buffer_pointer buffer) te) (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log other /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j [event] /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches other after /\
    ConfigReadReleaseStep.line_free_output line buffer other R (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Line Shadow Symbol Function Size Heap Own Root Frame.
  set (kont := ConfigReadReleaseStep.line_release_cont code ve te (buffer_pointer buffer) k).
  pose proof (ConfigReadReleaseStep.line_free_owned_pointer _ _ _ _ _ Own) as Load.
  pose proof (ConfigReadReleaseStep.reader_line_reaches_free (globalenv program) code ve te k (m_dry jm) lb fn buffer
    Line Load Shadow Symbol Function) as Enter.
  destruct (ConfigReadReleaseStep.free_line_cell _ _ _ _ _ kont Size Heap Own) as (after & Free & AfterHeap & Owned).
  destruct (fair_reader_ordinary_open points program call run ep opened log _ _ _ n Linked Exec Fairly Enter Root Frame)
    as (at_call & Later & At & (Handle & Open & Log & Ledger) & (In & Out & _)).
  destruct (fair_reader_free_reply points program call run ep opened log (buffer_pointer buffer) kont jm _ _ _ at_call
    Linked Exec Fairly At Handle Open Owner Log Ledger Heap Free)
    as (reply & Wait & Seen & Returned & ReplyOpen & ReplyLog & ReplyLedger & ReplyIn & ReplyOut & ReplyHandle).
  assert (Resume : ProcessInput.ordinary_steps (globalenv program) (Returnstate Vundef kont (m_dry after))
    (State code Sskip k ve (ConfigReadReleaseStep.line_release_temps (buffer_pointer buffer) te) (m_dry after))).
  { unfold kont, ConfigReadReleaseStep.line_release_cont.
    eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_returnstate | constructor]. }
  destruct (fair_reader_ordinary_open points program call run ep opened log other _ _ (S reply)
    Linked Exec Fairly Resume Returned (conj ReplyHandle (conj ReplyOpen (conj ReplyLog ReplyLedger))))
    as (j & End & Final & FinalFrame & (FinalIn & FinalOut & _)).
  exists j, after. split; [lia |]. split; [exact Final |]. split; [exact FinalFrame |].
  rewrite FinalIn, FinalOut, ReplyIn, ReplyOut. split; [exact In |]. split; [exact Out |]. split; [|split; [eapply reader_free_image; exact Free|tauto]].
  eapply ReaderEventsCons with (at_reply := reply); [lia | reflexivity | exact Seen | constructor].
Qed.

(* Shared success and rejection epilogue. Its external steps are the frees
   of the pending field strings and the final line-buffer free. The local
   stack release belongs to the actual Clight return. *)
Theorem fair_reader_cleanup_returns points program call run ep opened log code te k jm fb lb cb xb fn
    all slots buffer base keep capv ctxv R result n :
  let ve := ConfigReadStack.reader_stack_env lb fb cb xb in
  let cell := fun t v b => data_at Tsh t v (Vptr b Ptrofs.zero) in
  let stack_tail := (cell tulong capv cb * cell uchar_ptr ctxv xb * R)%logic in
  let before := (((buffer_members buffer ++ base) ++ all) ++ keep) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  fn_return code = tint ->
  Genv.find_symbol (globalenv program) _free = Some fn -> Genv.find_funct_ptr (globalenv program) fn = Some free_external ->
  PTree.get _count te = Some (size_word (Zlength all)) -> PTree.get _result te = Some (Vint result) ->
  Zlength (field_slots all slots) = 6 -> Forall (fun a => 0 < id_size a) all -> buffer_extent buffer ->
  heap_matches before jm ->
  ConfigReadReleaseStep.reader_cleanup_frame fb (Vptr lb Ptrofs.zero) all slots buffer base keep stack_tail (m_phi jm) ->
  single_root call ep (State code reader_cleanup k ve te (m_dry jm)) (at_state run n) ->
  reader_open_frame (at_state run n) opened log before ->
  exists j events after,
    (n < j)%nat /\ single_root call ep (Returnstate (Vint result) (Clight.call_cont k) (m_dry after)) (at_state run j) /\
    reader_open_frame (at_state run j) opened log (base ++ keep) /\
    disk_input (at_state run j) = disk_input (at_state run n) /\ disk_output (at_state run j) = disk_output (at_state run n) /\
    reader_events_between run n j events /\ List.length events = S (List.length all) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches (base ++ keep) after /\ (heap_ids (base ++ keep) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Returns Symbol Function Count Result Extent Positive Size Heap Owned Root Frame.
  set (ve := ConfigReadStack.reader_stack_env lb fb cb xb) in *.
  set (field_k := Kseq (Ssequence line_cleanup reader_return) k).
  set (line_k := Kseq reader_return k).
  set (FieldArray := data_at Tsh field_array (field_slots all slots) (Vptr fb Ptrofs.zero)).
  set (Cell := data_at Tsh uchar_ptr (buffer_pointer buffer) (Vptr lb Ptrofs.zero)).
  set (Tail := (data_at Tsh tulong capv (Vptr cb Ptrofs.zero) * data_at Tsh uchar_ptr ctxv (Vptr xb Ptrofs.zero) * R)%logic) in *.
  set (FieldFrame := (Cell * buffer_at buffer * Tail)%logic) in *.
  assert (Start : ProcessInput.ordinary_steps (globalenv program)
    (State code reader_cleanup k ve te (m_dry jm)) (State code (field_cleanup _t'14 _t'16) field_k ve te (m_dry jm))).
  { unfold reader_cleanup, field_k. eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_seq | constructor]. }
  destruct (fair_reader_ordinary_open points program call run ep opened log _ _ _ n Linked Exec Fairly Start Root Frame)
    as (at_fields & FieldsStart & InFields & FieldsFrame & (In & Out & _)).
  assert (Shape : Zlength (field_slots (all ++ []) slots) = 6) by now rewrite app_nil_r.
  assert (FieldOwn : field_release_frame fb (all ++ []) slots all (buffer_members buffer ++ base) keep FieldFrame (m_phi jm)).
  { rewrite app_nil_r. exact Owned. }
  destruct (fair_reader_fields_release points program call run ep opened log code ve field_k _t'14 _t'16 fb fn
    all [] slots (buffer_members buffer ++ base) keep FieldFrame te jm at_fields Linked Exec Fairly Owner
    ltac:(discriminate) ltac:(discriminate) eq_refl eq_refl Symbol Function Shape Positive Count Heap FieldOwn InFields FieldsFrame)
    as (fields_end & field_events & after_fields & fields_te & FieldsEnd & FieldsDone & ReleasedFrame & FieldsIn & FieldsOut
      & FieldsEvents & FieldEventCount & _ & Kept & FieldsImage & AfterFieldsHeap & ReleasedFields).
  rewrite app_nil_r in ReleasedFields. rewrite <- app_assoc in AfterFieldsHeap, ReleasedFrame.
  assert (LineOwn : ConfigReadReleaseStep.line_free_input (Vptr lb Ptrofs.zero) buffer (base ++ keep)
    (FieldArray * Tail)%logic (m_phi after_fields)).
  { unfold ConfigReadReleaseStep.line_free_input, FieldArray, Cell.
    eapply WritevMemory.use_derives; [|exact ReleasedFields].
    unfold field_release_frame, FieldFrame, Cell. rewrite app_nil_r, <- app_assoc.
    cbn [owned List.map fold_right_sepcon]. cancel. }
  assert (ToLine : ProcessInput.ordinary_steps (globalenv program)
    (State code Sskip field_k ve fields_te (m_dry after_fields)) (State code line_cleanup line_k ve fields_te (m_dry after_fields))).
  { unfold field_k, line_k. eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_skip_seq |].
    eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_seq | constructor]. }
  destruct (fair_reader_ordinary_open points program call run ep opened log _ _ _ fields_end Linked Exec Fairly ToLine FieldsDone ReleasedFrame)
    as (at_line & LineStart & InLine & LineFrame & (LineStartIn & LineStartOut & _)).
  destruct (fair_reader_line_release points program call run ep opened log code ve fields_te line_k after_fields lb fn
    buffer (base ++ keep) (FieldArray * Tail)%logic at_line Linked Exec Fairly Owner eq_refl eq_refl Symbol Function
    Size AfterFieldsHeap LineOwn InLine LineFrame)
    as (line_end & cleaned & LineEnd & LineDone & CleanFrame & LineIn & LineOut & LineEvent & LineImage & CleanHeap & Cleaned).
  set (return_te := ConfigReadReleaseStep.line_release_temps (buffer_pointer buffer) fields_te) in *.
  assert (Preserved : PTree.get _result return_te = Some (Vint result)).
  { unfold return_te, ConfigReadReleaseStep.line_release_temps. rewrite PTree.gso by discriminate.
    rewrite Kept by discriminate. exact Result. }
  set (stack := ConfigReadStack.reader_stack_slots lb fb cb xb).
  set (caller := (heap_ids (base ++ keep) * R)%logic).
  assert (Stack : (owned stack * caller)%logic (m_phi cleaned)).
  { eapply WritevMemory.use_derives; [|exact Cleaned].
    unfold stack, caller, ConfigReadStack.reader_stack_slots, owned, ConfigReadReleaseStep.line_free_output, FieldArray, Tail.
    cbn [List.map fold_right_sepcon allocation_at id_pointer id_size id_block].
    repeat progress (sep_apply data_at_memory_block).
    unfold allocation_at, id_pointer. cbn [id_size id_block].
    change (sizeof uchar_ptr) with 8. change (sizeof tulong) with 8. change (sizeof field_array) with 48. cancel. }
  assert (StackSize : Forall (fun a => 0 < id_size a) stack).
  { unfold stack, ConfigReadStack.reader_stack_slots. repeat constructor; cbn [id_size]; lia. }
  destruct (ConfigReadStack.free_owned_stack stack cleaned caller StackSize Stack)
    as (after & Released & Ghost & Blocks & Caller).
  assert (Return : ProcessInput.ordinary_steps (globalenv program)
    (State code Sskip line_k ve return_te (m_dry cleaned)) (Returnstate (Vint result) (Clight.call_cont k) (m_dry after))).
  { unfold line_k, reader_return. eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_skip_seq |].
    eapply Relation_Operators.rt1n_trans; [|constructor]. eapply ClightLocal.step_return_1 with (v := Vint result).
    - now apply eval_Etempvar.
    - rewrite Returns. reflexivity.
    - unfold ve. now rewrite ConfigReadStack.reader_stack_layout. }
  destruct (fair_reader_ordinary_open points program call run ep opened log _ _ _ line_end Linked Exec Fairly Return LineDone CleanFrame)
    as (j & End & Final & FinalFrame & (FinalIn & FinalOut & _)).
  set (line_event := InputMemory (root_pid call)
    (ReleaseReaderAllocation (buffer_members buffer ++ (base ++ keep)) (base ++ keep))) in *.
  exists j, (field_events ++ [line_event]), after. split; [lia |]. split; [exact Final |]. split; [exact FinalFrame |].
  rewrite FinalIn, FinalOut, LineIn, LineOut, LineStartIn, LineStartOut, FieldsIn, FieldsOut.
  split; [exact In |]. split; [exact Out |]. split.
  - eapply reader_events_prepend_silent; [exact FieldsStart |].
    eapply reader_events_append with (middle := fields_end); [lia | exact FieldsEvents |].
    eapply reader_events_prepend_silent; [exact LineStart |].
    change (reader_events_between run at_line j ([line_event] ++ [])).
    eapply reader_events_append with (middle := line_end); [lia | exact LineEvent | constructor].
  - rewrite app_length, FieldEventCount. split; [simpl; lia |]. split.
    { eapply image_join; [exact FieldsImage|]. eapply image_join; [exact LineImage|eapply image_release; exact Released]. }
    split; [|exact Caller].
    eapply ConfigReadStack.heap_matches_after_stack_free; eassumption.
Qed.
