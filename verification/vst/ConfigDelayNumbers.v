From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Coqlib Maps.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigDelay ConfigHeapCalls ConfigNumber ConfigNumberCall ConfigOwned
  ConfigReadEndStep ConfigReadStack ConfigReadStart ConfigRecordNumberStep ProcessCore ProcessInput.
From SemFlow Require ClightLocal ConfigReadEntryStep ConfigTask ConfigWords DecimalPrefix ProgramLink WritevMemory.
Import JuicyMemOps.
Import ConfigTask (Word, address, chars, word_at).

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition linked_delay := ProgramLink.rename_func config_global f_parse_delay.
Definition delay_env sb wb := PTree.set _work (wb, tint) (PTree.set _start (sb, tint) Clight.empty_env).
Definition delay_params cfg fb := PTree.set _fields (Vptr fb Ptrofs.zero)
  (PTree.set _config cfg (Clight.create_undef_temps (fn_temps linked_delay))).
Definition delay_start_number := record_number_from_field 2 _t'10 _t'1 _start 0 3000.
Definition delay_work_number := record_number_from_field 3 _t'9 _t'3 _work 0 3000.
Definition number_failed dst := Eunop Cop.Onotbool (Etempvar dst tbool) tint.
Definition mark_start_failed := Sset _t'2 (Econst_int Int.one tint).
Definition mark_work_result := Sset _t'2 (Ecast (number_failed _t'3) tbool).
Definition delay_try_work := Sifthenelse (number_failed _t'1) mark_start_failed
  (Ssequence delay_work_number mark_work_result).
Definition return_bad_delay := Sreturn (Some (Econst_int Int.zero tint)).
Definition delay_take_result := Sifthenelse (Etempvar _t'2 tint) return_bad_delay Sskip.
Definition delay_search := match fn_body linked_delay with Ssequence _ tail => tail | _ => Sskip end.
Definition delay_guard_cont k := Clight.Kseq delay_take_result (Clight.Kseq delay_search k).
Definition delay_start_cont k := Clight.Kseq delay_try_work (delay_guard_cont k).
Definition delay_work_cont k := Clight.Kseq mark_work_result (delay_guard_cont k).

Theorem delay_number_prefix_generated : fn_body linked_delay = Ssequence
  (Ssequence (Ssequence delay_start_number delay_try_work) delay_take_result) delay_search.
Proof. reflexivity. Qed.

Definition delay_cells sb wb sr wr :=
  (data_at Tsh tint (scratch_value sr) (Vptr sb Ptrofs.zero) *
   data_at Tsh tint (scratch_value wr) (Vptr wb Ptrofs.zero))%logic.
Definition delay_number_frame sh fb n fields start work ep err R :=
  (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) *
     (word_at sh start * (word_at sh work * (errno_at ep err * R))))%logic.

Local Ltac new_int_fits :=
  unfold field_compatible, size_compatible, align_compatible;
  repeat split; try reflexivity; try exact I;
  try (apply la_env_cs_sound; reflexivity); vm_compute; congruence.

Local Lemma delay_stack_new (ge : Clight.genv) jm ids cfg fb (R : mpred) :
  heap_matches ids jm -> R (m_phi jm) ->
  exists sb wb after,
    Clight.function_entry2 ge linked_delay [cfg; Vptr fb Ptrofs.zero] (m_dry jm) (delay_env sb wb)
      (delay_params cfg fb) (m_dry after) /\ image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ (delay_cells sb wb None None * R)%logic (m_phi after).
Proof.
  intros (Head & Live & Distinct) Frame.
  destruct (juicy_mem_alloc jm 0 4) as (first & sb) eqn:Start.
  destruct (juicy_mem_alloc first 0 4) as (after & wb) eqn:Work.
  assert (Juicy : alloc_juicy_variables ge Clight.empty_env jm (fn_vars linked_delay) = (delay_env sb wb, after)).
  { change (alloc_juicy_variables ge Clight.empty_env jm [(_start, tint); (_work, tint)] = (delay_env sb wb, after)).
    cbn [alloc_juicy_variables]. change (@Ctypes.sizeof ge tint) with 4. now rewrite Start, Work. }
  pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
  pose proof (alloc_juicy_variables_ghost (fn_vars linked_delay) ge Clight.empty_env jm) as Ghost.
  rewrite Juicy in Ghost. simpl in Ghost. exists sb, wb, after. split.
  - constructor.
    + repeat constructor; cbn; intuition discriminate.
    + repeat constructor; cbn; intuition discriminate.
    + vm_compute. intros x y [<- | [<- | []]] Member Same; subst y;
        repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
    + exact Dry.
    + reflexivity.
  - split; [eapply image_stack; exact Dry|]. split.
    + unfold heap_matches. rewrite Ghost. split; [exact Head | split; [|exact Distinct]].
      eapply Forall_impl; [|exact Live]. intros a Valid. eapply ConfigReadEntryStep.stack_alloc_preserves_valid; eassumption.
    + pose proof (ConfigReadEntryStep.stack_cell_from_alloc jm first tint sb R
        ltac:(vm_compute; split; congruence) ltac:(new_int_fits) Start Frame) as OwnStart.
      pose proof (ConfigReadEntryStep.stack_cell_from_alloc first after tint wb _
        ltac:(vm_compute; split; congruence) ltac:(new_int_fits) Work OwnStart) as OwnWork.
      eapply WritevMemory.use_derives; [|exact OwnWork]. unfold delay_cells, scratch_value. cancel.
Qed.

Local Lemma delay_enter_first ge jm ids cfg fb k (R : mpred) :
  heap_matches ids jm -> R (m_phi jm) ->
  exists sb wb after,
    ordinary_steps ge (Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm))
      (Clight.State linked_delay delay_start_number (delay_start_cont k) (delay_env sb wb) (delay_params cfg fb) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ (delay_cells sb wb None None * R)%logic (m_phi after).
Proof.
  intros Heap Frame. destruct (delay_stack_new ge jm ids cfg fb R Heap Frame) as (sb & wb & after & Entry & Rest).
  exists sb, wb, after. split; [|exact Rest].
  eapply next; [apply ClightLocal.step_internal_function; exact Entry |].
  rewrite delay_number_prefix_generated.
  do 3 (eapply next; [apply ClightLocal.step_seq |]). apply done.
Qed.

Definition number_rejected (answer : option Z) := if answer then false else true.
Local Lemma eval_number_failed ge ve te m dst answer :
  PTree.get dst te = Some (number_status answer) ->
  Clight.eval_expr ge ve te m (number_failed dst) (Val.of_bool (number_rejected answer)).
Proof.
  intro Has. unfold number_failed.
  eapply eval_Eunop with (v1 := number_status answer); [now apply eval_Etempvar | destruct answer; reflexivity].
Qed.

Local Lemma start_number_branch ge ve te k m answer :
  PTree.get _t'1 te = Some (number_status answer) ->
  ordinary_steps ge (Clight.State linked_delay Sskip (delay_start_cont k) ve te m)
    (if number_rejected answer
     then Clight.State linked_delay Sskip (delay_guard_cont k) ve (PTree.set _t'2 (Vint Int.one) te) m
     else Clight.State linked_delay delay_work_number (delay_work_cont k) ve te m).
Proof.
  intro Has. unfold delay_start_cont, delay_try_work, delay_work_cont.
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := number_rejected answer) (v1 := Val.of_bool (number_rejected answer)).
    + now apply eval_number_failed.
    + destruct answer; reflexivity.
  - destruct answer; cbn [number_rejected].
    + eapply next; [apply ClightLocal.step_seq | apply done].
    + eapply next; [apply ClightLocal.step_set, eval_Econst_int | apply done].
Qed.

Local Lemma mark_work_number ge ve te k m answer :
  PTree.get _t'3 te = Some (number_status answer) ->
  ordinary_steps ge (Clight.State linked_delay Sskip (delay_work_cont k) ve te m)
    (Clight.State linked_delay Sskip (delay_guard_cont k) ve (PTree.set _t'2 (Val.of_bool (number_rejected answer)) te) m).
Proof.
  intro Has. unfold delay_work_cont, mark_work_result.
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [|apply done]. apply ClightLocal.step_set.
  eapply eval_Ecast with (v1 := Val.of_bool (number_rejected answer)); [now apply eval_number_failed | destruct answer; reflexivity].
Qed.

Definition delay_results_bad (sr wr : option Z) := match sr, wr with Some _, Some _ => false | _, _ => true end.
Definition delay_number_site (bad : bool) k ve te m :=
  if bad then Clight.State linked_delay return_bad_delay (Clight.Kseq delay_search k) ve te m
  else Clight.State linked_delay delay_search k ve te m.

Local Lemma take_numbers ge ve te k m bad : PTree.get _t'2 te = Some (Val.of_bool bad) ->
  ordinary_steps ge (Clight.State linked_delay Sskip (delay_guard_cont k) ve te m) (delay_number_site bad k ve te m).
Proof.
  intro Tested. unfold delay_guard_cont, delay_take_result.
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := bad) (v1 := Val.of_bool bad).
    + now apply eval_Etempvar.
    + destruct bad; reflexivity.
  - destruct bad; [apply done | eapply next; [apply ClightLocal.step_skip_seq | apply done]].
Qed.

Definition delay_number_events pid (sr : option Z) := InputMemory pid ParseDecimal ::
  (if sr then [InputMemory pid ParseDecimal] else []).

Local Ltac arrange_delay_frame pred :=
  unfold pred, delay_number_frame, delay_cells, word_at, ConfigTask.word_bytes, number_caller_resources, scratch_value;
  cancel; apply VST.msl.seplog.derives_refl.

(* Interpret the same generated short-circuit control over either the
   local input path or a segment of an arbitrary fair production run. *)
Theorem delay_number_fields_compose program pid ep ids jm k cfg fb (fields : list val) n sh start work old R
  (effect : mem -> mem -> Prop) (position : Type) (current : position -> Clight.state -> Prop) (follows : position -> list InputEvent -> position -> Prop) :
  let ge := Clight.globalenv program in
  let entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  (forall m m', image_frame m m' -> effect m m') ->
  (forall m mid after, effect m mid -> effect mid after -> effect m after) ->
  (forall s t n, ordinary_steps ge s t -> current n s -> exists j, current j t /\ follows n nil j) ->
  (forall s t u es fs, follows s es t -> follows t fs u -> follows s (es ++ fs) u) ->
  (forall memory ve te cont i temp result slot out token src err frame n0,
    heap_matches ids memory -> 0 <= i < n -> n <= 6 -> Zlength fields = n -> Znth i fields = src ->
    PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> PTree.get record_number_symbol ve = None ->
    PTree.get slot ve = Some (out, tint) -> readable_share sh -> DecimalPrefix.token_has_no_space token ->
    number_caller_resources sh src token ep err (Vptr out Ptrofs.zero) Vundef
      (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) * frame)%logic (m_phi memory) ->
    current n0 (Clight.State linked_delay (record_number_from_field i temp result slot 0 3000) cont ve te (m_dry memory)) ->
    exists j answer err' after,
      follows n0 [InputMemory pid ParseDecimal] j /\
      current j (Clight.State linked_delay Sskip cont ve (PTree.set result (number_status answer) (PTree.set temp src te)) (m_dry after)) /\
      effect (m_dry memory) (m_dry after) /\ heap_matches ids after /\ number_outcome token 0 3000 answer /\
      number_caller_resources sh src token ep err' (Vptr out Ptrofs.zero) (number_written Vundef answer)
        (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) * frame)%logic (m_phi after)) ->
  heap_matches ids jm ->
  4 <= n <= 6 -> Zlength fields = n -> Znth 2 fields = address start -> Znth 3 fields = address work ->
  readable_share sh -> DecimalPrefix.token_has_no_space (chars start) -> DecimalPrefix.token_has_no_space (chars work) ->
  delay_number_frame sh fb n fields start work ep old R (m_phi jm) ->
  forall n0, current n0 entry ->
  exists j sr wr err sb wb te after,
    follows n0 (delay_number_events pid sr) j /\
    current j (delay_number_site (delay_results_bad sr wr) k (delay_env sb wb) te (m_dry after)) /\
    effect (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome (chars start) 0 3000 sr /\ after_start work sr wr /\
    (delay_cells sb wb sr wr * delay_number_frame sh fb n fields start work ep err R)%logic (m_phi after) /\
    PTree.get _config te = Some cfg /\ PTree.get _fields te = Some (Vptr fb Ptrofs.zero).
Proof.
  cbn zeta. intros Frame Join Ordinary Append Number Heap Width Len StartSlot WorkSlot Read StartSpace WorkSpace Own n0 AtEntry.
  destruct (delay_enter_first (Clight.globalenv program) jm ids cfg fb k _ Heap Own)
    as (sb & wb & allocated & Enter & AllocImage & AllocHeap & Allocated).
  destruct (Ordinary _ _ _ Enter AtEntry) as (first_call & AtFirst & EntryPath).
  set (start_frame := (word_at sh work * (data_at Tsh tint Vundef (Vptr wb Ptrofs.zero) * R))%logic).
  assert (StartOwn : number_caller_resources sh (address start) (chars start) ep old (Vptr sb Ptrofs.zero) Vundef
    (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) * start_frame)%logic (m_phi allocated)).
  { eapply WritevMemory.use_derives; [|exact Allocated]. arrange_delay_frame start_frame. }
  destruct (Number allocated (delay_env sb wb) (delay_params cfg fb)
    (delay_start_cont k) 2 _t'10 _t'1 _start sb (chars start) (address start) old start_frame first_call
    AllocHeap ltac:(lia) ltac:(lia) Len StartSlot eq_refl eq_refl eq_refl Read StartSpace StartOwn AtFirst)
    as (first_done & sr & first_err & first & StartPath & AtFirstDone & FirstImage & FirstHeap & StartValue & FirstOwn).
  pose proof (Join _ _ _ (Frame _ _ AllocImage) FirstImage) as PrefixImage.
  set (te1 := PTree.set _t'1 (number_status sr) (PTree.set _t'10 (address start) (delay_params cfg fb))) in *.
  pose proof (start_number_branch (Clight.globalenv program) (delay_env sb wb) te1 k (m_dry first) sr (PTree.gss _ _ _)) as Branch.
  assert (Cfg1 : PTree.get _config te1 = Some cfg).
  { unfold te1, delay_params. do 3 (rewrite PTree.gso by discriminate). apply PTree.gss. }
  assert (Fields1 : PTree.get _fields te1 = Some (Vptr fb Ptrofs.zero)).
  { unfold te1, delay_params. do 2 (rewrite PTree.gso by discriminate). apply PTree.gss. }
  pose proof (Append _ _ _ [] [InputMemory pid ParseDecimal] EntryPath StartPath) as StartPrefix.
  destruct (Ordinary _ _ _ Branch AtFirstDone) as (branch & AtBranch & BranchPath).
  destruct sr as [u |]; cbn [number_rejected] in Branch.
  - set (work_frame := (word_at sh start * (data_at Tsh tint (scratch_value (Some u)) (Vptr sb Ptrofs.zero) * R))%logic).
    assert (WorkOwn : number_caller_resources sh (address work) (chars work) ep first_err (Vptr wb Ptrofs.zero) Vundef
      (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) * work_frame)%logic (m_phi first)).
    { eapply WritevMemory.use_derives; [|exact FirstOwn]. unfold start_frame, number_written. arrange_delay_frame work_frame. }
    destruct (Number first (delay_env sb wb) te1 (delay_work_cont k)
      3 _t'9 _t'3 _work wb (chars work) (address work) first_err work_frame branch
      FirstHeap ltac:(lia) ltac:(lia) Len WorkSlot Fields1 eq_refl eq_refl Read WorkSpace WorkOwn AtBranch)
      as (work_done & wr & err & after & WorkPath & AtWorkDone & LastImage & AfterHeap & WorkValue & AfterOwn).
    set (te2 := PTree.set _t'3 (number_status wr) (PTree.set _t'9 (address work) te1)) in *.
    set (te3 := PTree.set _t'2 (Val.of_bool (number_rejected wr)) te2).
    assert (Finish : ordinary_steps (Clight.globalenv program)
      (Clight.State linked_delay Sskip (delay_work_cont k) (delay_env sb wb) te2 (m_dry after))
      (delay_number_site (delay_results_bad (Some u) wr) k (delay_env sb wb) te3 (m_dry after))).
    { apply Operators_Properties.clos_rt_rt1n. eapply rt_trans; apply Operators_Properties.clos_rt1n_rt.
      - apply mark_work_number. apply PTree.gss.
      - replace (delay_results_bad (Some u) wr) with (number_rejected wr) by now destruct wr.
        unfold te3. apply take_numbers, PTree.gss. }
    destruct (Ordinary _ _ _ Finish AtWorkDone) as (j & Final & FinishPath).
    exists j, (Some u), wr, err, sb, wb, te3, after. split.
    + change (delay_number_events pid (Some u)) with ([InputMemory pid ParseDecimal] ++
        ([] ++ ([InputMemory pid ParseDecimal] ++ []))).
      eapply Append; [exact StartPrefix |].
      eapply Append; [exact BranchPath |].
      eapply Append; [exact WorkPath | exact FinishPath].
    + split; [exact Final|]. split; [exact (Join _ _ _ PrefixImage LastImage)|].
      refine ((conj AfterHeap (conj StartValue (conj WorkValue (conj _ (conj _ _)))))).
      * eapply WritevMemory.use_derives; [|exact AfterOwn].
        assert (Written : number_written Vundef wr = scratch_value wr) by now destruct wr.
        rewrite Written. arrange_delay_frame work_frame.
      * unfold te3, te2. do 3 (rewrite PTree.gso by discriminate); assumption.
      * unfold te3, te2. do 3 (rewrite PTree.gso by discriminate); assumption.
  - set (te3 := PTree.set _t'2 (Vint Int.one) te1).
    assert (Finish : ordinary_steps (Clight.globalenv program)
      (Clight.State linked_delay Sskip (delay_guard_cont k) (delay_env sb wb) te3 (m_dry first))
      (delay_number_site true k (delay_env sb wb) te3 (m_dry first))).
    { unfold te3. apply take_numbers, PTree.gss. }
    destruct (Ordinary _ _ _ Finish AtBranch) as (j & Final & FinishPath).
    exists j, None, None, first_err, sb, wb, te3, first. split.
    + change (delay_number_events pid None) with ([InputMemory pid ParseDecimal] ++ ([] ++ [])).
      eapply Append; [exact StartPrefix |]. eapply Append; [exact BranchPath | exact FinishPath].
    + split; [exact Final|]. split; [exact PrefixImage|].
      refine ((conj FirstHeap (conj StartValue (conj eq_refl (conj _ (conj _ _)))))).
      * eapply WritevMemory.use_derives; [|exact FirstOwn]. unfold number_written. arrange_delay_frame start_frame.
      * unfold te3. rewrite PTree.gso by discriminate. assumption.
      * unfold te3. rewrite PTree.gso by discriminate. assumption.
Qed.

(* The first number may short-circuit the second call. The number contract
   determines the branch and both stack cells retain their exact values. *)
Theorem linked_delay_parses_number_fields program w log pid p f stream ids jm k cfg fb (fields : list val) n sh start work old R :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  let host := replace_input_life w log pid p f stream ids in
  let entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm) in
  ProgramLink.linked = Some program -> mapping w = None -> heap_matches ids jm ->
  4 <= n <= 6 -> Zlength fields = n -> Znth 2 fields = address start -> Znth 3 fields = address work ->
  readable_share sh -> DecimalPrefix.token_has_no_space (chars start) -> DecimalPrefix.token_has_no_space (chars work) ->
  delay_number_frame sh fb n fields start work ep old R (m_phi jm) ->
  exists sr wr err sb wb te after,
    input_path ge pid (host entry) (delay_number_events pid sr)
      (host (delay_number_site (delay_results_bad sr wr) k (delay_env sb wb) te (m_dry after))) /\
    heap_matches ids after /\ number_outcome (chars start) 0 3000 sr /\ after_start work sr wr /\
    (delay_cells sb wb sr wr * delay_number_frame sh fb n fields start work ep err R)%logic (m_phi after) /\
    PTree.get _config te = Some cfg /\ PTree.get _fields te = Some (Vptr fb Ptrofs.zero).
Proof.
  cbn zeta. intros Linked Map Heap Width Len StartSlot WorkSlot Read StartSpace WorkSpace Own.
  set (host := replace_input_life w log pid p f stream ids).
  set (entry := Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm)).
  set (position := Clight.state).
  set (current := @eq position).
  set (follows := fun s events t => input_path (Clight.globalenv program) pid (host s) events (host t)).
  assert (Ordinary : forall s t n, ordinary_steps (Clight.globalenv program) s t -> current n s ->
    exists j, current j t /\ follows n [] j).
  { intros s t pos Steps Same. unfold current in Same. subst pos. exists t. split; [reflexivity |].
    apply InputSilent. now apply input_c_steps_replace. }
  assert (Append : forall s t u es fs, follows s es t -> follows t fs u -> follows s (es ++ fs) u).
  { intros s t u es fs First Rest. eapply input_path_append; eassumption. }
  assert (Limits : int_range 0 /\ int_range 3000) by (unfold int_range; split; rep_lia).
  destruct Limits as [Low High].
  unshelve epose proof (delay_number_fields_compose program pid (errno_cell p) ids jm k cfg fb fields n sh start work old R
    (fun _ _ => True) position current follows (fun _ _ _ => I) (fun _ _ _ _ _ => I) Ordinary Append _ Heap Width Len StartSlot WorkSlot Read StartSpace WorkSpace Own entry eq_refl) as Composed.
  { intros memory ve te cont i temp result slot out token src err frame n0 MemHeap Index AtMost Size Field
      Fields NoShadow Slot CanRead Spacing Owned Same.
    unfold current in Same. subst n0.
    destruct (record_number_at_field program w log pid p f stream ids memory linked_delay ve te cont fb fields n
      i temp result slot out 0 3000 sh token src err Vundef frame Linked Map MemHeap Index AtMost Size Field Fields NoShadow
      Slot CanRead Spacing Low High Owned) as (answer & err' & after & Path & AfterHeap & Outcome & Resources).
    eexists _, answer, err', after. exact (conj Path (conj eq_refl (conj I (conj AfterHeap (conj Outcome Resources))))). }
  destruct Composed as (j & sr & wr & err & sb & wb & te & after & Path & Same & _ & Resources).
  unfold current in Same. subst j. exists sr, wr, err, sb, wb, te, after. exact (conj Path Resources).
Qed.

Definition delay_stack_slots sb wb := [id_allocation wb 4; id_allocation sb 4].
Definition delay_return_statement (ok : bool) := Sreturn (Some (Econst_int (if ok then Int.one else Int.zero) tint)).

(* Clight reclaims the two private stack blocks on either bool return.
   None of the caller's field array, strings, or auxiliary resources is freed. *)
Lemma delay_returns_releasing_slots ge sb wb te k jm ids sr wr (R : mpred) ok :
  heap_matches ids jm -> (delay_cells sb wb sr wr * R)%logic (m_phi jm) ->
  exists after,
    ordinary_steps ge (Clight.State linked_delay (delay_return_statement ok) k (delay_env sb wb) te (m_dry jm))
      (Clight.Returnstate (Val.of_bool ok) (Clight.call_cont k) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ R (m_phi after).
Proof.
  intros Heap Cells.
  assert (Stack : (owned (delay_stack_slots sb wb) * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Cells].
    eapply VST.msl.seplog.derives_trans with (Q :=
      ((memory_block Tsh 4 (Vptr sb Ptrofs.zero) * memory_block Tsh 4 (Vptr wb Ptrofs.zero)) * R)%logic).
    - unfold delay_cells. apply VST.msl.seplog.sepcon_derives; [|apply VST.msl.seplog.derives_refl].
      apply VST.msl.seplog.sepcon_derives; apply data_at_memory_block.
    - change (owned (delay_stack_slots sb wb)) with
        (memory_block Tsh 4 (Vptr wb Ptrofs.zero) * (memory_block Tsh 4 (Vptr sb Ptrofs.zero) * emp))%logic.
      cancel. }
  destruct (free_owned_stack (delay_stack_slots sb wb) jm R ltac:(vm_compute; repeat constructor; lia) Stack)
    as (after & Free & Ghost & Blocks & Frame).
  exists after. split; [|split; [eapply image_release; exact Free|]; split; [eapply ConfigReadStack.heap_matches_after_stack_free; eassumption | exact Frame]].
  eapply next; [|apply done]. unfold delay_return_statement.
  eapply ClightLocal.step_return_1; [apply eval_Econst_int | destruct ok; reflexivity | exact Free].
Qed.

(* An invalid numeric field rejects the actual DELAY call before the actor
   lookup and returns all caller resources to parse_record. *)
Theorem linked_delay_rejects_bad_numbers program w log pid p f stream ids jm k cfg fb (fields : list val) n sh actors
    target start work old R :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  let host := replace_input_life w log pid p f stream ids in
  ProgramLink.linked = Some program -> mapping w = None -> heap_matches ids jm ->
  4 <= n <= 6 -> Zlength fields = n -> Znth 2 fields = address start -> Znth 3 fields = address work ->
  readable_share sh -> DecimalPrefix.token_has_no_space (chars start) -> DecimalPrefix.token_has_no_space (chars work) ->
  delay_number_frame sh fb n fields start work ep old R (m_phi jm) ->
  (~ exists u v, ConfigTask.bounded start 0 3000 u /\ ConfigTask.bounded work 0 3000 v) ->
  exists sr err after,
    input_path ge pid (host (Clight.Callstate (Ctypes.Internal linked_delay) [cfg; Vptr fb Ptrofs.zero] k (m_dry jm)))
      (delay_number_events pid sr) (host (Clight.Returnstate Vfalse (Clight.call_cont k) (m_dry after))) /\
    heap_matches ids after /\ delay_ok actors target start work None /\
    delay_number_frame sh fb n fields start work ep err R (m_phi after).
Proof.
  cbn zeta. intros Linked Map Heap Width Len Start Work Read NoSpaceStart NoSpaceWork Own Bad.
  destruct (linked_delay_parses_number_fields program w log pid p f stream ids jm k cfg fb fields n sh start work old R
    Linked Map Heap Width Len Start Work Read NoSpaceStart NoSpaceWork Own)
    as (sr & wr & err & sb & wb & te & parsed & Numbers & ParsedHeap & StartValue & WorkValue & Cells & _).
  assert (Rejects : delay_results_bad sr wr = true).
  { destruct sr as [u|], wr as [v|]; try reflexivity. exfalso. apply Bad. exists u, v. exact (conj StartValue WorkValue). }
  rewrite Rejects in Numbers. cbn [delay_number_site] in Numbers.
  destruct (delay_returns_releasing_slots (Clight.globalenv program) sb wb te (Clight.Kseq delay_search k) parsed ids sr wr _ false
    ParsedHeap Cells) as (after & Returns & _ & AfterHeap & Frame).
  exists sr, err, after. split.
  - rewrite <- (app_nil_r (delay_number_events pid sr)). eapply input_path_append; [exact Numbers |].
    apply InputSilent. apply input_c_steps_replace; [exact Map | exact Returns].
  - refine (conj AfterHeap (conj _ Frame)).
    cbn [delay_ok]. intros (i & u & v & _ & _ & StartBound & WorkBound). apply Bad. exists u, v. exact (conj StartBound WorkBound).
Qed.
