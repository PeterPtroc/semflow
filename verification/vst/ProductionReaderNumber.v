From Coq Require Import Lia List Relation_Operators Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Memdata.
From SemFlow Require Import ConfigClight ConfigReadStart ConfigNumber ConfigNumberCall ConfigNumberEntry ConfigNumberMemory ConfigHeapCalls
  ConfigRecordNumberStep ProcessCore ProductionConfigImage ProductionExecution ProductionReaderEntry ProductionSingleRoot.
From SemFlow Require ClightLocal ClightStackInit ConfigLibc ConfigNumberOperands ConfigWords DecimalPrefix
  ProcessInput ProgramLink ProductionDiagnostics ProductionInput ProductionReadRequests.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Theorem fair_linux_errno_reply points program call run ep sg args ret cc k m :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  forall n, single_root call ep (syscall "__errno_location" sg args ret cc [] k m) (at_state run n) ->
  exists j, (n < j)%nat /\ single_root call ep (Clight.Returnstate ep k m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly. eapply fair_single_root_errno_reply; [exact Linked | exact Exec | exact Fairly |].
  intros before after reply Root.
  apply (ProductionReadRequests.linux_external_excludes_errno points program (root_pid call) reply before after
    sg args ret cc k m).
  - intros p st Found Live. unfold current_process in Found.
    rewrite (root_processes _ _ _ _ Root), PTree.gss in Found. injection Found as <-.
    injection Live as Source. exact (eq_sym Source).
  - exact (root_no_mapping _ _ _ _ Root).
Qed.

Theorem fair_single_root_follows_errno_steps points program call run ep s t :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  errno_c_steps (Clight.globalenv program) ep s t ->
  forall n, single_root call ep s (at_state run n) ->
  exists j, (n <= j)%nat /\ single_root call ep t (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly Path.
  induction Path as [s |s mid t Step Rest IH]; intros n Root.
  - exists n. split; [lia|]. split; [exact Root|repeat split].
  - assert (Move : exists j, (n <= j)%nat /\ single_root call ep mid (at_state run j) /\
         single_root_resources (at_state run n) (at_state run j)).
    { destruct Step as [s mid Ordinary | sg args ret cc k m].
      - eapply fair_single_root_follows_ordinary_steps; [exact Linked | exact Exec | exact Fairly | | exact Root].
        eapply Relation_Operators.rt1n_trans; [exact Ordinary | apply Relation_Operators.rt1n_refl].
      - destruct (fair_linux_errno_reply points program call run ep sg args ret cc k m Linked Exec Fairly n Root)
          as (j & Later & At & Frame). exists j. split; [lia | now split]. }
    destruct Move as (middle & Later & At & Before).
    destruct (IH _ At) as (finish & End & Final & After).
    exists finish. split; [lia|]. split; [exact Final|].
    destruct Before as (In & Out & Libc & Acq & Handle & Sig & Sem & Adj).
    destruct After as (In' & Out' & Libc' & Acq' & Handle' & Sig' & Sem' & Adj'). repeat split; congruence.
Qed.

Local Lemma memory_reply_at_strtol p kind src endp k m returned :
  ProcessInput.input_memory_call p kind (strtol_request src endp k m) returned ->
  kind = ProcessInput.ParseDecimal /\ strtol_call (errno_cell p) (strtol_request src endp k m) returned.
Proof.
  destruct kind; cbn [ProcessInput.input_memory_call]; try solve [inversion 1].
  intro Call. now split.
Qed.

(* The enabled reply is only a witness for progress. The postcondition comes
   from the memory reply chosen by the execution, for every such reply. *)
(* strtol writes its end pointer into the fresh local variable of number.
   The errno write and the eventual output store contain integers only. *)
Lemma number_image_strtol ep src b k m pending returned :
  ~ Mem.valid_block m b -> image_frame m pending ->
  strtol_call ep (strtol_request src (Vptr b Ptrofs.zero) k pending) returned ->
  image_frame m (state_mem returned).
Proof.
  intros Fresh Before Call.
  inversion Call as [src' endp' k' m0 m1 m2 token cut value err Text Spacing Errno Result End Err]; subst.
  assert (Stored : image_frame m m1).
  { intros d x Image. eapply image_store; [exact End| |now apply Before].
    intro Eq. subst x. contradiction (Fresh (proj1 Image)). }
  cbn [state_mem]. unfold strtol_write_errno in Err. destruct (Int.eq err Int.zero).
  - injection Err as <-. exact Stored.
  - destruct ep; cbn [Mem.storev] in Err; try discriminate Err.
    eapply image_join; [exact Stored|]. eapply image_scalar_store; [exact Err|constructor].
Qed.

Theorem fair_reader_number points program call run ep opened log jm ids k src lo hi out sh token old previous R n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (number_entry src lo hi out k (m_dry jm)) (at_state run n) ->
  output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
  stream_owner opened = root_pid call -> diagnostics (libc (at_state run n)) = Some log ->
  allocations (libc (at_state run n)) = ids -> heap_matches ids jm -> isptr src ->
  readable_share sh -> DecimalPrefix.token_has_no_space token -> int_range lo -> int_range hi ->
  number_caller_resources sh src token ep old out previous R (m_phi jm) ->
  exists replied j answer err after,
    (n <= replied < j)%nat /\ action_at run replied = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root call ep (Clight.Returnstate (number_status answer) (Clight.call_cont k) (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = ids /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome token lo hi answer /\
    number_caller_resources sh src token ep err out (number_written previous answer) R (m_phi after).
Proof.
  intros Linked Exec Fairly At Handle Open Owner Log Alloc Heap Ptr Read Spacing Low High Own.
  set (frame := (data_at Tsh tint previous out * R)%logic) in *.
  destruct (linked_number_strtol_prefix program ep ids jm k src (Int.repr lo) (Int.repr hi) out sh token old frame
    Linked Ptr Heap Own) as (b & pending_jm & Path & Fresh & StartImage & PendingHeap & PendingOwn).
  destruct (fair_single_root_follows_errno_steps _ _ _ _ _ _ _ Linked Exec Fairly Path n At)
    as (pending & Reached & Pending & PrefixFrame).
  destruct PrefixFrame as (In & Out & Libc & _ & Handle' & _).
  set (endp := Vptr b Ptrofs.zero) in *.
  set (cont := number_strtol_cont b src (Int.repr lo) (Int.repr hi) out ep k) in *.
  destruct (strtol_enabled pending_jm sh src endp ep token frame cont Read Spacing PendingOwn) as (possible & CanCall).
  assert (PendingOpen : input_stream (libc (at_state run pending)) = Some opened) by now rewrite Libc.
  assert (PendingLog : diagnostics (libc (at_state run pending)) = Some log) by now rewrite Libc.
  assert (Ledger : allocations (libc (at_state run pending)) = ids) by now rewrite Libc.
  unfold strtol_request, strtol_external in Pending.
  destruct (fair_reader_memory_reply points program call run ep opened log "strtol" _ _ _ _ _ _ _ pending
      Linked Exec Fairly eq_refl Pending (eq_trans Handle' Handle) PendingOpen Owner PendingLog)
    as (replied & kind & ids' & returned & code & Replies & Seen & Class & Called & Heaps & Returned
      & StillOpen & StillLog & StillLedger & StillIn & StillOut & StillHandle).
  { exists ProcessInput.ParseDecimal, ids, possible. split; [exact CanCall | exact Ledger]. }
  destruct (memory_reply_at_strtol _ _ _ _ _ _ _ Called) as (-> & Actual).
  cbn [ProductionInput.reader_reply] in Class. injection Class as <-.
  cbn [ProcessInput.input_memory_heaps] in Heaps. subst ids'.
  pose proof (number_image_strtol _ _ _ _ _ _ _ Fresh StartImage Actual) as CallImage.
  pose proof (strtol_preserves_nextblock _ _ _ _ _ _ Actual) as Blocks.
  destruct (strtol_call_realizes_contract pending_jm sh src endp ep token frame cont returned Read PendingOwn Actual)
    as (cut & value & err & after_call & Result & -> & Ghost & Post).
  cbn [state_mem] in Blocks.
  assert (CallHeap : heap_matches ids after_call).
  { unfold heap_matches, ConfigLibc.live_id_blocks, Mem.valid_block in *. now rewrite Ghost, Blocks. }
  destruct (linked_number_finish_path program ep ids after_call k b src lo hi out sh token previous cut value err R
    Linked Read Low High Result CallHeap Post) as (after & Finish & FinishImage & AfterHeap & Outcome & Resources).
  destruct (fair_single_root_follows_errno_steps _ _ _ _ _ _ _ Linked Exec Fairly Finish (S replied) Returned)
    as (j & End & Final & FinalFrame).
  destruct FinalFrame as (FinalIn & FinalOut & FinalLibc & _ & FinalHandle & _).
  exists replied, j, (if ConfigNumberOperands.bad_number token cut value err lo hi then None else Some value), err, after.
  split; [lia |]. split; [exact Seen|]. split; [exact Final|].
  rewrite FinalLibc, FinalIn, FinalOut, FinalHandle.
  split; [exact StillOpen |]. split; [exact StillLog |]. split; [exact (eq_trans StillLedger Ledger) |].
  split; [exact (eq_trans StillIn In) |]. split; [exact (eq_trans StillOut Out) |].
  exact (conj StillHandle (conj (image_join _ _ _ CallImage FinishImage) (conj AfterHeap (conj Outcome Resources)))).
Qed.

Theorem fair_reader_record_number_at_operand points program call run ep opened log jm ids code ve te k fb fields width i operand
    temp result slot out lo hi sh token src old previous R n :
  let outp := Vptr out Ptrofs.zero in
  let frame := (data_at Tsh (tarray uchar_ptr width) fields (Vptr fb Ptrofs.zero) * R)%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (Clight.State code (record_number_from_operand operand temp result slot lo hi) k ve te (m_dry jm))
    (at_state run n) ->
  output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
  stream_owner opened = root_pid call -> diagnostics (libc (at_state run n)) = Some log ->
  allocations (libc (at_state run n)) = ids -> heap_matches ids jm ->
  0 <= i < width -> width <= 6 -> Zlength fields = width -> Znth i fields = src ->
  (Mem.load Mptr (m_dry jm) fb (8 * i) = Some src ->
    Clight.eval_expr (Clight.globalenv program) ve te (m_dry jm) operand src) ->
  PTree.get record_number_symbol ve = None ->
  PTree.get slot ve = Some (out, tint) ->
  readable_share sh -> DecimalPrefix.token_has_no_space token -> int_range lo -> int_range hi ->
  number_caller_resources sh src token ep old outp previous frame (m_phi jm) ->
  exists replied j answer err after,
    (n <= replied < j)%nat /\ action_at run replied = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root call ep (Clight.State code Sskip k ve (PTree.set result (number_status answer) (PTree.set temp src te))
      (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = ids /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome token lo hi answer /\
    number_caller_resources sh src token ep err outp (number_written previous answer) frame (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Alloc Heap Index Width Len Entry Operand NoShadow Slot
    Read Spacing Low High Own.
  destruct (record_number_owned_operand_prefix program ep jm code ve te k fb fields width i operand temp result slot out
    lo hi sh token src old previous R Linked Index Width Len Entry Operand NoShadow Slot Read Own) as (Ptr & Prefix).
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Prefix n At)
    as (entered & Entered & AtNumber & Before).
  destruct Before as (In & Out & Libc & _ & Handle' & _).
  set (call_k := Clight.Kcall (Some result) code ve (PTree.set temp src te) k) in *.
  destruct (fair_reader_number points program call run ep opened log jm ids call_k src lo hi (Vptr out Ptrofs.zero)
      sh token old previous _ entered Linked Exec Fairly AtNumber (eq_trans Handle' Handle)
      ltac:(now rewrite Libc) Owner ltac:(now rewrite Libc) ltac:(now rewrite Libc) Heap Ptr Read Spacing Low High Own)
    as (replied & returned & answer & err & after & Replied & Seen & AtReturn & Open' & Log' & Alloc'
      & SameIn & SameOut & SameHandle & Image & AfterHeap & Outcome & Resources).
  assert (Resume : ClightStackInit.ordinary_steps (Clight.globalenv program)
    (Clight.Returnstate (number_status answer) call_k (m_dry after))
    (Clight.State code Sskip k ve (PTree.set result (number_status answer) (PTree.set temp src te)) (m_dry after))).
  { eapply Relation_Operators.rt1n_trans; [apply ClightLocal.step_returnstate | apply Relation_Operators.rt1n_refl]. }
  destruct (fair_single_root_follows_ordinary_steps _ _ _ _ _ _ _ Linked Exec Fairly Resume returned AtReturn)
    as (j & End & Final & After).
  destruct After as (FinalIn & FinalOut & FinalLibc & _ & FinalHandle & _).
  exists replied, j, answer, err, after. split; [lia |]. split; [exact Seen|]. split; [exact Final|].
  rewrite FinalLibc, FinalIn, FinalOut, FinalHandle.
  split; [exact Open' |]. split; [exact Log' |]. split; [exact Alloc' |].
  split; [exact (eq_trans SameIn In) |]. split; [exact (eq_trans SameOut Out) |].
  exact (conj SameHandle (conj Image (conj AfterHeap (conj Outcome Resources)))).
Qed.

Theorem fair_reader_record_number_at_field points program call run ep opened log jm ids code ve te k fb fields width i
    temp result slot out lo hi sh token src old previous R n :
  let outp := Vptr out Ptrofs.zero in
  let frame := (data_at Tsh (tarray uchar_ptr width) fields (Vptr fb Ptrofs.zero) * R)%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run ->
  single_root call ep (Clight.State code (record_number_from_field i temp result slot lo hi) k ve te (m_dry jm))
    (at_state run n) ->
  output_handle (at_state run n) = None -> input_stream (libc (at_state run n)) = Some opened ->
  stream_owner opened = root_pid call -> diagnostics (libc (at_state run n)) = Some log ->
  allocations (libc (at_state run n)) = ids -> heap_matches ids jm ->
  0 <= i < width -> width <= 6 -> Zlength fields = width -> Znth i fields = src ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> PTree.get record_number_symbol ve = None ->
  PTree.get slot ve = Some (out, tint) ->
  readable_share sh -> DecimalPrefix.token_has_no_space token -> int_range lo -> int_range hi ->
  number_caller_resources sh src token ep old outp previous frame (m_phi jm) ->
  exists replied j answer err after,
    (n <= replied < j)%nat /\ action_at run replied = Some (ExternalEvent (root_pid call) ExternalOK) /\
    single_root call ep (Clight.State code Sskip k ve (PTree.set result (number_status answer) (PTree.set temp src te))
      (m_dry after)) (at_state run j) /\
    input_stream (libc (at_state run j)) = Some opened /\ diagnostics (libc (at_state run j)) = Some log /\
    allocations (libc (at_state run j)) = ids /\ disk_input (at_state run j) = disk_input (at_state run n) /\
    disk_output (at_state run j) = disk_output (at_state run n) /\ output_handle (at_state run j) = None /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome token lo hi answer /\
    number_caller_resources sh src token ep err outp (number_written previous answer) frame (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly At Handle Open Owner Log Alloc Heap Index Width Len Entry Fields NoShadow Slot
    Read Spacing Low High Own.
  eapply fair_reader_record_number_at_operand with (i := i) (fb := fb) (out := out); try eassumption.
  now apply ConfigRecordNumberStep.eval_record_field with (fb := fb) (i := i); [lia |].
Qed.
