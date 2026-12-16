From Coq Require Import Lia Relation_Operators Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Memdata Maps.
From SemFlow Require Import ConfigClight ConfigNumber ConfigNumberEntry ConfigNumberMemory ConfigNumberOperands
  ConfigNumberReturn ConfigNumberScheduled ConfigReadStart ConfigOwned ConfigHeapCalls ConfigReadStack
  ProcessCore ProcessInput ProductionConfigImage ScalarStore.
From SemFlow Require ClightLocal ConfigReadErrorStep ConfigWords DecimalPrefix ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition number_caller_resources sh src token ep err out written R :=
  (cstring sh (token_bytes token) src * (errno_at ep err * (data_at Tsh tint written out * R)))%logic.
Definition number_written previous answer := match answer with Some n => Vint (Int.repr n) | None => previous end.
Definition number_status (answer : option Z) := Vint (match answer with Some _ => Int.one | None => Int.zero end).

Local Lemma number_result_store ge reject b k te jm ids sh src token cut ep err out previous value R :
  PTree.get _out te = Some out -> PTree.get _value te = Some (Vlong (Int64.repr value)) ->
  heap_matches ids jm -> strtol_after sh src (Vptr b Ptrofs.zero) ep token cut err
    (data_at Tsh tint previous out * R)%logic (m_phi jm) ->
  exists interim,
    ordinary_steps ge (number_result_site reject b k te (m_dry jm))
      (Clight.State linked_number (return_number (negb reject)) (if reject then Clight.Kseq accept_number k else k)
        (number_env b) te (m_dry interim)) /\ image_frame (m_dry jm) (m_dry interim) /\ heap_matches ids interim /\
    (data_at Tsh uchar_ptr (strtol_end src cut) (Vptr b Ptrofs.zero) *
      number_caller_resources sh src token ep err out (if reject then previous else Vint (Int.repr value)) R)%logic (m_phi interim).
Proof.
  intros Out Converted Heap Post. unfold strtol_after in Post.
  destruct reject.
  - exists jm. split; [apply done | split; [intros d x H; exact H | split; [exact Heap |]]].
    eapply WritevMemory.use_derives; [|exact Post]. unfold number_caller_resources. cancel; apply VST.msl.seplog.derives_refl.
  - set (Keep := (data_at Tsh uchar_ptr (strtol_end src cut) (Vptr b Ptrofs.zero) *
        (cstring sh (token_bytes token) src * (errno_at ep err * R)))%logic).
    assert (Cell : (data_at Tsh tint previous out * Keep)%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Post]. unfold Keep. cancel; apply VST.msl.seplog.derives_refl. }
    pose proof (proj1 (WritevMemory.data_at_facts_in_frame _ _ _ _ _ _ Cell)) as Ptr.
    destruct (scalar_store jm tint Mint32 previous (Vint (Int.repr value)) out Keep previous (Vint (Int.repr value))
      eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I (decode_encode_val_general (Vint (Int.repr value)) Mint32 Mint32) Cell)
      as (interim & Store & Ghost & Updated).
    exists interim. split.
    + simpl number_result_site. unfold accept_number, store_number.
      eapply next; [apply ClightLocal.step_seq |].
      destruct out as [| | | | |out_block out_offset]; try contradiction. eapply next.
      * eapply ClightLocal.step_assign with (loc := out_block) (ofs := out_offset) (bf := Full)
          (v2 := Vint (Int.repr value)) (v := Vint (Int.repr value)).
        -- now apply eval_Ederef, eval_Etempvar.
        -- eapply eval_Ecast with (v1 := Vlong (Int64.repr value)); [now apply eval_Etempvar | change (Some (Vint (Int.repr (Int64.unsigned (Int64.repr value)))) = Some (Vint (Int.repr value)));
             f_equal; f_equal; apply Int.eqm_samerepr, Int.eqm_sym;
             apply Zbits.eqmod_divides with Int64.modulus;
             [exact (Int64.eqm_unsigned_repr value) | exists 4294967296; reflexivity]].
        -- reflexivity.
        -- eapply assign_loc_value; [reflexivity | exact Store].
      * eapply next; [apply ClightLocal.step_skip_seq | apply done].
    + split; [|split].
      * destruct out; cbn [Mem.storev] in Store; try discriminate Store.
        eapply image_scalar_store; [exact Store|constructor].
      * eapply ConfigReadStack.heap_matches_after_stack_free; [exact Heap | exact Ghost |].
        destruct out; cbn [Mem.storev] in Store; try discriminate. eapply Mem.nextblock_store; exact Store.
      * eapply WritevMemory.use_derives; [|exact Updated]. unfold Keep, number_caller_resources. cancel; apply VST.msl.seplog.derives_refl.
Qed.

Local Lemma number_drop_stack ge b k te jm ids ok (finish : val) R :
  heap_matches ids jm -> (data_at Tsh uchar_ptr finish (Vptr b Ptrofs.zero) * R)%logic (m_phi jm) ->
  exists after,
    ordinary_steps ge (Clight.State linked_number (return_number ok) k (number_env b) te (m_dry jm))
      (Clight.Returnstate (Val.of_bool ok) (Clight.call_cont k) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ R (m_phi after).
Proof.
  intros Heap Own.
  assert (Stack : (owned [id_allocation b 8] * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own].
    eapply VST.msl.seplog.derives_trans with (Q := (memory_block Tsh 8 (Vptr b Ptrofs.zero) * R)%logic).
    - apply VST.msl.seplog.sepcon_derives; [apply data_at_memory_block | apply VST.msl.seplog.derives_refl].
    - change (owned [id_allocation b 8]) with (memory_block Tsh 8 (Vptr b Ptrofs.zero) * emp)%logic.
      cancel. }
  destruct (free_owned_stack [id_allocation b 8] jm R ltac:(repeat constructor; simpl; lia) Stack)
    as (after & Free & Ghost & Blocks & Frame).
  exists after. split; [|split; [eapply image_release; exact Free|split; [eapply ConfigReadStack.heap_matches_after_stack_free; eassumption | exact Frame]]].
  eapply next; [|apply done]. unfold return_number.
  eapply ClightLocal.step_return_1; [apply eval_Econst_int | destruct ok; reflexivity | exact Free].
Qed.

Local Lemma number_result_arguments src lo hi out ep token cut value err :
  let te := number_checks_temps src lo hi out ep token cut value err in
  PTree.get _out te = Some out /\ PTree.get _value te = Some (Vlong (Int64.repr value)).
Proof.
  cbn zeta. split; unfold number_checks_temps, set_number_tail, set_number_start;
    repeat rewrite PTree.gso by discriminate;
    generalize (bad_number_start cut err), (Int.eq err Int.zero); intros [] [];
    unfold before_first_check, number_temps;
    repeat rewrite PTree.gso by discriminate; apply PTree.gss.
Qed.

(* Resume each legal strtol reply, execute the actual short-circuit guards,
   then carry the caller's scalar cell and its frame past the stack free. *)
Theorem linked_number_finish_path program ep ids jm k b src lo hi out sh token previous cut value err R :
  let ge := Clight.globalenv program in
  let answer := if bad_number token cut value err lo hi then None else Some value in
  ProgramLink.linked = Some program -> readable_share sh -> int_range lo -> int_range hi ->
  strtol_result token cut value err -> heap_matches ids jm ->
  strtol_after sh src (Vptr b Ptrofs.zero) ep token cut err (data_at Tsh tint previous out * R)%logic (m_phi jm) ->
  exists after,
    errno_c_steps ge ep
      (Clight.Returnstate (Vlong (Int64.repr value)) (number_strtol_cont b src (Int.repr lo) (Int.repr hi) out ep k) (m_dry jm))
      (Clight.Returnstate (number_status answer) (Clight.call_cont k) (m_dry after)) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome token lo hi answer /\
    number_caller_resources sh src token ep err out (number_written previous answer) R (m_phi after).
Proof.
  cbn zeta. intros Linked Read Low High Result Heap Own.
  destruct (strtol_bounds _ _ _ _ Result) as (Cut & Long).
  pose proof (strtol_after_provides_guard_reads jm sh src (Vptr b Ptrofs.zero) ep token cut err _ Read Cut Own) as Reads.
  pose proof (proj1 (proj2 Reads)) as Errno. assert (IsPtr : isptr ep).
  { destruct ep; [discriminate Errno .. | exact I]. }
  pose proof (number_errno_suffix program ep src b (Int.repr lo) (Int.repr hi) out k (m_dry jm) value err Linked IsPtr Errno)
    as Reload.
  pose proof (number_guards_select_return (Clight.globalenv program) b src out ep token cut value err lo hi (m_dry jm) k
    Reads Long Low High) as Guards.
  destruct (number_result_arguments src lo hi out ep token cut value err) as (Out & Value).
  set (te := number_checks_temps src lo hi out ep token cut value err) in *.
  set (reject := bad_number token cut value err lo hi) in *.
  destruct (number_result_store (Clight.globalenv program) reject b k te jm ids sh src token cut ep err out previous value R
    Out Value Heap Own) as (interim & Write & Stored & InterimHeap & Interim).
  destruct (number_drop_stack (Clight.globalenv program) b (if reject then Clight.Kseq accept_number k else k) te interim ids
    (negb reject) (strtol_end src cut) _ InterimHeap Interim) as (after & Return & Released & AfterHeap & Frame).
  replace (Clight.call_cont (if reject then Clight.Kseq accept_number k else k)) with (Clight.call_cont k) in Return by now destruct reject.
  replace (Val.of_bool (negb reject)) with (number_status (if reject then None else Some value)) in Return by now destruct reject.
  exists after. split.
  - apply Operators_Properties.clos_rt_rt1n. eapply rt_trans.
    + apply Operators_Properties.clos_rt1n_rt. exact Reload.
    + eapply rt_trans; [|eapply rt_trans]; apply Operators_Properties.clos_rt1n_rt;
        apply ordinary_steps_are_errno_steps; [exact Guards | exact Write | exact Return].
  - split; [exact (image_join _ _ _ Stored Released)|]. split; [exact AfterHeap |]. split; [now apply (strtol_guards_refine_number token cut value err) |].
    destruct reject; exact Frame.
Qed.

Theorem linked_number_finishes program w log pid p f stream ids jm k b src lo hi out sh token previous cut value err R :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  let answer := if bad_number token cut value err lo hi then None else Some value in
  ProgramLink.linked = Some program -> mapping w = None -> readable_share sh -> int_range lo -> int_range hi ->
  strtol_result token cut value err -> heap_matches ids jm ->
  strtol_after sh src (Vptr b Ptrofs.zero) ep token cut err (data_at Tsh tint previous out * R)%logic (m_phi jm) ->
  exists after,
    input_path ge pid
      (replace_input_life w log pid p f stream ids
        (Clight.Returnstate (Vlong (Int64.repr value)) (number_strtol_cont b src (Int.repr lo) (Int.repr hi) out ep k) (m_dry jm))) []
      (replace_input_life w log pid p f stream ids (Clight.Returnstate (number_status answer) (Clight.call_cont k) (m_dry after))) /\
    heap_matches ids after /\ number_outcome token lo hi answer /\
    number_caller_resources sh src token ep err out (number_written previous answer) R (m_phi after).
Proof.
  cbn zeta. intros Linked Map Read Low High Result Heap Own.
  destruct (linked_number_finish_path program (errno_cell p) ids jm k b src lo hi out sh token previous cut value err R
    Linked Read Low High Result Heap Own) as (after & Path & Image & FinishHeap & Answer & Frame).
  exists after. split; [|exact (conj FinishHeap (conj Answer Frame))].
  apply InputSilent. eapply ConfigReadErrorStep.report_steps_replace; [exact Map |].
  now apply errno_steps_are_report_steps.
Qed.

Definition number_entry src lo hi out k m :=
  Clight.Callstate (Ctypes.Internal linked_number) [src; Vint (Int.repr lo); Vint (Int.repr hi); out] k m.

(* The caller can reach the external boundary, the call has a legal reply,
   and every scheduled reply continues to the same abstract number contract. *)
Theorem linked_number_call program w log pid p f stream ids jm k src lo hi out sh token old previous R :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  let host := replace_input_life w log pid p f stream ids in
  ProgramLink.linked = Some program -> mapping w = None -> isptr src -> heap_matches ids jm ->
  readable_share sh -> DecimalPrefix.token_has_no_space token -> int_range lo -> int_range hi ->
  number_caller_resources sh src token ep old out previous R (m_phi jm) ->
  exists pending,
    input_path ge pid (host (number_entry src lo hi out k (m_dry jm))) [] pending /\
    (exists returned, input_step ge pending (InputMemory pid ParseDecimal) returned) /\
    forall returned, input_step ge pending (InputMemory pid ParseDecimal) returned ->
    exists answer err after,
      input_path ge pid returned [] (host (Clight.Returnstate (number_status answer) (Clight.call_cont k) (m_dry after))) /\
      heap_matches ids after /\ number_outcome token lo hi answer /\
      number_caller_resources sh src token ep err out (number_written previous answer) R (m_phi after).
Proof.
  cbn zeta. intros Linked Map Ptr Heap Read NoSpace Low High Own.
  unfold number_caller_resources in Own.
  destruct (linked_number_enters_strtol program w log pid p f stream ids jm k src (Int.repr lo) (Int.repr hi) out sh token old
    (data_at Tsh tint previous out * R)%logic Linked Map Ptr Heap Own) as (b & interim & Entry & InterimHeap & Ready).
  eexists. split; [exact Entry |]. split.
  - eapply input_strtol_enabled; eassumption.
  - intros returned Step.
    destruct (input_strtol_reply_realizes_contract (Clight.globalenv program) w log pid p f stream ids src (Vptr b Ptrofs.zero)
      (number_strtol_cont b src (Int.repr lo) (Int.repr hi) out (errno_cell p) k) interim sh token _ returned Read InterimHeap Ready Step)
      as (cut & value & err & after_call & Result & -> & HeapAfterCall & Post).
    destruct (linked_number_finishes program w log pid p f stream ids after_call k b src lo hi out sh token previous cut value err R
      Linked Map Read Low High Result HeapAfterCall Post) as (after & Path & AfterHeap & Outcome & Resources).
    do 3 eexists. exact (conj Path (conj AfterHeap (conj Outcome Resources))).
Qed.

Theorem linked_number_executes program w log pid p f stream ids jm k src lo hi out sh token old previous R :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  let host := replace_input_life w log pid p f stream ids in
  ProgramLink.linked = Some program -> mapping w = None -> isptr src -> heap_matches ids jm ->
  readable_share sh -> DecimalPrefix.token_has_no_space token -> int_range lo -> int_range hi ->
  number_caller_resources sh src token ep old out previous R (m_phi jm) ->
  exists answer err after,
    input_path ge pid (host (number_entry src lo hi out k (m_dry jm))) [InputMemory pid ParseDecimal]
      (host (Clight.Returnstate (number_status answer) (Clight.call_cont k) (m_dry after))) /\
    heap_matches ids after /\ number_outcome token lo hi answer /\
    number_caller_resources sh src token ep err out (number_written previous answer) R (m_phi after).
Proof.
  cbn zeta. intros Linked Map Ptr Heap Read NoSpace Low High Own.
  destruct (linked_number_call program w log pid p f stream ids jm k src lo hi out sh token old previous R
    Linked Map Ptr Heap Read NoSpace Low High Own) as (pending & Enter & (returned & Step) & Continue).
  destruct (Continue returned Step) as (answer & err & after & Finish & AfterHeap & Outcome & Resources).
  exists answer, err, after. split; [|exact (conj AfterHeap (conj Outcome Resources))].
  change [InputMemory pid ParseDecimal] with ([] ++ [InputMemory pid ParseDecimal]).
  eapply input_path_append; [exact Enter |].
  eapply InputEmit; [apply done | exact Step | exact Finish].
Qed.
