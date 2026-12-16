From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Globalenvs Maps Memdata.
From SemFlow Require Import ConfigClight ConfigOwned ConfigGetline ConfigHeap ConfigHeapCalls
  ConfigReadStart ConfigReadFields ConfigReadFree ConfigReadCleanup ConfigReadFieldReleaseStep
  ProgramLink ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require ClightLocal ConfigTask ConfigWords ScalarStore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Theorem linked_reader_cleanup :
  match linked with
  | Some program =>
      (match PTree.get _config_read (prog_defmap program) with
       | Some (Gfun (Ctypes.Internal code)) => find_reader_cleanup (fn_body code) = [reader_cleanup]
       | _ => False
       end) /\
      PTree.get _free (prog_defmap program) = Some (Gfun free_external)
  | None => False
  end.
Proof. vm_compute. split; reflexivity. Qed.

Definition line_release_temps (p : val) te := PTree.set _t'15 p te.
Definition line_release_cont code ve te p k :=
  Clight.Kcall None code ve (line_release_temps p te) k.

Theorem reader_line_reaches_free (ge : Clight.genv) code ve te k m lb fn buffer :
  PTree.get _line ve = Some (lb, uchar_ptr) ->
  Mem.loadv Mptr m (Vptr lb Ptrofs.zero) = Some (buffer_pointer buffer) ->
  PTree.get _free ve = None -> Genv.find_symbol ge _free = Some fn ->
  Genv.find_funct_ptr ge fn = Some free_external ->
  ordinary_steps ge (Clight.State code line_cleanup k ve te m)
    (free_request (buffer_pointer buffer) (line_release_cont code ve te (buffer_pointer buffer) k) m).
Proof.
  intros Line Load Shadow Symbol Function. unfold line_cleanup.
  eapply next; [apply ClightLocal.step_seq |].
  eapply next.
  { apply ClightLocal.step_set.
    eapply eval_Elvalue with (loc := lb) (ofs := Ptrofs.zero) (bf := Full).
    - now apply eval_Evar_local.
    - eapply deref_loc_value; [reflexivity | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|apply done].
  unfold free_request, line_release_cont, free_external, line_release_temps.
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := buffer_pointer buffer).
    + apply eval_Etempvar, PTree.gss.
    + destruct buffer; reflexivity.
    + constructor.
  - exact Function.
Qed.

Definition line_free_input line buffer other R :=
  (data_at Tsh uchar_ptr (buffer_pointer buffer) line * buffer_at buffer * heap_ids (buffer_members buffer ++ other) * R)%logic.
Definition line_free_output line buffer other R :=
  (data_at Tsh uchar_ptr (buffer_pointer buffer) line * heap_ids other * R)%logic.

Local Lemma line_free_owned_pointer jm line buffer other R :
  line_free_input line buffer other R (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) line = Some (buffer_pointer buffer).
Proof.
  intro Own.
  eapply (ScalarStore.load_owned_scalar jm uchar_ptr Mptr) with
    (contents := buffer_pointer buffer) (R := VST.msl.seplog.TT);
    try reflexivity; try apply JMeq_refl.
  - destruct buffer; discriminate.
  - eapply WritevMemory.use_derives; [|exact Own]. unfold line_free_input. cancel.
Qed.

Local Lemma free_line_cell jm line buffer other R k :
  buffer_extent buffer -> heap_matches (buffer_members buffer ++ other) jm ->
  line_free_input line buffer other R (m_phi jm) ->
  exists after,
    free_call (buffer_members buffer ++ other) (free_request (buffer_pointer buffer) k (m_dry jm))
      other (Clight.Returnstate Vundef k (m_dry after)) /\
    heap_matches other after /\ line_free_output line buffer other R (m_phi after).
Proof.
  intros Size Heap Own. unfold line_free_input in Own. unfold line_free_output.
  set (allocation := match buffer with NoBuffer _ => None | LiveBuffer a => Some a end).
  assert (Member : allocation_member allocation = buffer_members buffer) by (destruct buffer; reflexivity).
  assert (Storage : optional_allocation allocation = buffer_at buffer) by (destruct buffer; reflexivity).
  assert (Pointer : ConfigTask.duplicate_address allocation = buffer_pointer buffer) by (destruct buffer; reflexivity).
  assert (Positive : allocation_size_positive allocation) by (destruct buffer; cbn in *; tauto).
  rewrite <- Member in Heap, Own |- *. rewrite <- Storage in Own. rewrite <- Pointer.
  set (Frame := (data_at Tsh uchar_ptr (buffer_pointer buffer) line * R)%logic).
  assert (Owned : (optional_allocation allocation * (heap_ids (allocation_member allocation ++ other) * Frame))%logic (m_phi jm)).
  { unfold Frame. eapply WritevMemory.use_derives; [|exact Own]. cancel. }
  destruct (reader_free_realizes_contract jm allocation [] other Frame k Positive Heap Owned)
    as (m' & after & Release & Dry & NewHeap & Post).
  exists after. rewrite Dry. split; [exact Release |]. split; [exact NewHeap |].
  rewrite Pointer. unfold Frame in Post. cbn [app] in Post.
  eapply WritevMemory.use_derives; [|exact Post]. cancel.
Qed.

(* This fragment starts after release of the pending field strings. The
   input event exposes the ledger transition and the frame keeps the line
   pointer cell, caller resources and all remaining live allocations. *)
Theorem reader_line_release_scheduled (ge : Clight.genv) code ve te k w log pid p f state jm lb fn buffer other R :
  let line := Vptr lb Ptrofs.zero in
  let event := InputMemory pid (ReleaseReaderAllocation (buffer_members buffer ++ other) other) in
  let start := Clight.State code line_cleanup k ve te (m_dry jm) in
  mapping w = None ->
  PTree.get _line ve = Some (lb, uchar_ptr) ->
  PTree.get _free ve = None -> Genv.find_symbol ge _free = Some fn ->
  Genv.find_funct_ptr ge fn = Some free_external ->
  buffer_extent buffer -> heap_matches (buffer_members buffer ++ other) jm ->
  line_free_input line buffer other R (m_phi jm) ->
  exists after,
    input_path ge pid (replace_input_life w log pid p f state (buffer_members buffer ++ other) start) [event]
      (replace_input_life w log pid p f state other
        (Clight.State code Sskip k ve (line_release_temps (buffer_pointer buffer) te) (m_dry after))) /\
    heap_matches other after /\ line_free_output line buffer other R (m_phi after).
Proof.
  cbn zeta. intros Map Line Shadow Symbol Function Size Heap Own.
  pose proof (line_free_owned_pointer _ _ _ _ _ Own) as Load.
  set (kont := line_release_cont code ve te (buffer_pointer buffer) k).
  destruct (free_line_cell _ _ _ _ _ kont Size Heap Own) as (after & Call & HeapAfter & Frame).
  exists after. split; [|auto].
  set (pending := free_request (buffer_pointer buffer) kont (m_dry jm)).
  set (returned := Clight.Returnstate Vundef kont (m_dry after)).
  eapply InputEmit with (pending := replace_input_life w log pid p f state (buffer_members buffer ++ other) pending)
    (resumed := replace_input_life w log pid p f state other returned).
  - apply input_c_steps_replace; [exact Map |]. unfold pending, kont.
    eapply reader_line_reaches_free; eassumption.
  - apply input_memory_call_schedule; [exact Map | exact Call | now split].
  - apply InputSilent. apply input_c_steps_replace; [exact Map |].
    unfold returned, kont, line_release_cont. eapply next; [apply ClightLocal.step_returnstate | apply done].
Qed.

Definition reader_cleanup_frame fields line all slots buffer base keep R :=
  field_release_frame fields all slots all (buffer_members buffer ++ base) keep
    (data_at Tsh uchar_ptr (buffer_pointer buffer) line * buffer_at buffer * R)%logic.

(* Run the generated field-release loop followed by the generated line
   release. The return statement then sees the original result and the
   caller's heap table, including the persistent configuration IDs. *)
Theorem reader_cleanup_releases_owned (ge : Clight.genv) code ve te k w log pid p f state jm fb lb fn
    all slots buffer base keep R result :
  let fields := Vptr fb Ptrofs.zero in
  let line := Vptr lb Ptrofs.zero in
  mapping w = None ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _line ve = Some (lb, uchar_ptr) ->
  PTree.get _free ve = None -> Genv.find_symbol ge _free = Some fn ->
  Genv.find_funct_ptr ge fn = Some free_external ->
  PTree.get _count te = Some (size_word (Zlength all)) -> PTree.get _result te = Some (Vint result) ->
  Zlength (field_slots all slots) = 6 -> Forall (fun a => 0 < id_size a) all -> buffer_extent buffer ->
  heap_matches (((buffer_members buffer ++ base) ++ all) ++ keep) jm ->
  reader_cleanup_frame fb line all slots buffer base keep R (m_phi jm) ->
  exists events after te',
    input_path ge pid
      (replace_input_life w log pid p f state (((buffer_members buffer ++ base) ++ all) ++ keep) (Clight.State code reader_cleanup k ve te (m_dry jm))) events
      (replace_input_life w log pid p f state (base ++ keep) (Clight.State code reader_return k ve te' (m_dry after))) /\
    PTree.get _result te' = Some (Vint result) /\
    heap_matches (base ++ keep) after /\
    (data_at Tsh field_array (field_slots all slots) fields *
     data_at Tsh uchar_ptr (buffer_pointer buffer) line * heap_ids (base ++ keep) * R)%logic (m_phi after).
Proof.
  cbn zeta. intros Map Fields Line Shadow Symbol Function Count Result Extent Positive Size Heap Owned.
  set (field_k := Clight.Kseq (Ssequence line_cleanup reader_return) k).
  set (line_k := Clight.Kseq reader_return k).
  set (FieldArray := data_at Tsh field_array (field_slots all slots) (Vptr fb Ptrofs.zero)).
  set (Cell := data_at Tsh uchar_ptr (buffer_pointer buffer) (Vptr lb Ptrofs.zero)).
  set (Frame := (Cell * buffer_at buffer * R)%logic).
  assert (Shape : Zlength (field_slots (all ++ []) slots) = 6) by now rewrite app_nil_r.
  assert (FieldFrame : field_release_frame fb (all ++ []) slots all (buffer_members buffer ++ base) keep Frame (m_phi jm)).
  { rewrite app_nil_r. exact Owned. }
  destruct (reader_fields_release_scheduled ge code ve field_k w log pid p f state _t'14 _t'16 fb fn
    all [] slots (buffer_members buffer ++ base) keep Frame te jm Map ltac:(discriminate) ltac:(discriminate)
    Fields Shadow Symbol Function Shape Positive Count Heap FieldFrame)
    as (field_events & after_fields & fields_te & FieldSteps & Zero & Kept & FieldHeap & ReleasedFields).
  rewrite app_nil_r in ReleasedFields. rewrite <- app_assoc in FieldHeap.
  unfold field_release_frame in ReleasedFields. rewrite app_nil_r in ReleasedFields.
  replace ((buffer_members buffer ++ base) ++ keep) with
    (buffer_members buffer ++ (base ++ keep)) in FieldSteps by (apply app_assoc).
  rewrite <- app_assoc in ReleasedFields. unfold Frame, Cell in ReleasedFields.
  cbn [owned List.map fold_right_sepcon] in ReleasedFields.
  assert (LineFrame : line_free_input (Vptr lb Ptrofs.zero) buffer (base ++ keep) (FieldArray * R)%logic (m_phi after_fields)).
  { unfold line_free_input, FieldArray, Cell.
    eapply WritevMemory.use_derives; [|exact ReleasedFields]. cancel. }
  destruct (reader_line_release_scheduled ge code ve fields_te line_k w log pid p f state after_fields lb fn
    buffer (base ++ keep) (FieldArray * R)%logic Map Line Shadow Symbol Function Size FieldHeap LineFrame)
    as (after & LineSteps & AfterHeap & AfterLine).
  set (line_event := InputMemory pid (ReleaseReaderAllocation (buffer_members buffer ++ (base ++ keep)) (base ++ keep))).
  exists (field_events ++ [line_event]), after, (line_release_temps (buffer_pointer buffer) fields_te). split.
  - eapply (input_path_append ge pid _ _ _ []).
    + apply InputSilent. apply input_c_steps_replace; [exact Map |].
      unfold reader_cleanup, field_k. eapply next; [apply ClightLocal.step_seq | apply done].
    + eapply (input_path_append ge pid _ _ _ field_events); [exact FieldSteps |].
      eapply (input_path_append ge pid _ _ _ []).
      * apply InputSilent. apply input_c_steps_replace; [exact Map |].
        unfold field_k, line_k. eapply next; [apply ClightLocal.step_skip_seq |].
        eapply next; [apply ClightLocal.step_seq | apply done].
      * eapply (input_path_append ge pid _ _ _ [line_event] []); [exact LineSteps |].
        apply InputSilent. apply input_c_steps_replace; [exact Map |].
        unfold line_k. eapply next; [apply ClightLocal.step_skip_seq | apply done].
  - split.
    + unfold line_release_temps. rewrite PTree.gso by discriminate. rewrite Kept by discriminate. exact Result.
    + split; [exact AfterHeap |].
      unfold line_free_output, FieldArray in AfterLine.
      eapply WritevMemory.use_derives; [|exact AfterLine]. cancel.
Qed.
