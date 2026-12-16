From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigNumber ConfigNumberCall ConfigNumberEntry ConfigReadStart
  ConfigHeapCalls ConfigReadEndStep MainReadParser ProcessCore ProcessInput ScalarArray.
From SemFlow Require ClightLocal ConfigLibc ConfigWords DecimalPrefix ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition record_field_expr i := Ederef
  (Ebinop Cop.Oadd (Etempvar _fields (tptr uchar_ptr)) (Econst_int (Int.repr i) tint) (tptr uchar_ptr)) uchar_ptr.
Definition local_int_addr slot := Eaddrof (Evar slot tint) (tptr tint).
Definition record_number_symbol := config_global _number.
Definition record_number_stmt temp result slot lo hi :=
  Scall (Some result)
    (Evar record_number_symbol (Tfunction [uchar_ptr; tint; tint; tptr tint] tbool cc_default))
    [Etempvar temp uchar_ptr; Econst_int (Int.repr lo) tint; Econst_int (Int.repr hi) tint; local_int_addr slot].
Definition record_number_from_operand operand temp result slot lo hi :=
  Ssequence (Sset temp operand) (record_number_stmt temp result slot lo hi).
Definition record_number_from_field i := record_number_from_operand (record_field_expr i).

Local Lemma eval_record_field ge ve te m fb i ptr :
  0 <= i < 6 -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  Mem.load Mptr m fb (8 * i) = Some ptr -> Clight.eval_expr ge ve te m (record_field_expr i) ptr.
Proof.
  intros Index Fields Load. unfold record_field_expr.
  eapply eval_Elvalue with (loc := fb) (ofs := Ptrofs.repr (8 * i)) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr fb Ptrofs.zero) (v2 := Vint (Int.repr i));
      [now apply eval_Etempvar | apply eval_Econst_int |].
    change (Some (Vptr fb (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints (Int.repr i))))) =
      Some (Vptr fb (Ptrofs.repr (8 * i)))).
    unfold Ptrofs.of_ints. rewrite Int.signed_repr by rep_lia. now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
  - eapply deref_loc_value; [reflexivity |].
    change (Mem.load Mptr m fb (Ptrofs.unsigned (Ptrofs.repr (8 * i))) = Some ptr).
    now rewrite Ptrofs.unsigned_repr by rep_lia.
Qed.

Local Lemma record_number_loads_and_calls program code ve te k m operand src temp result slot out lo hi :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> isptr src -> Clight.eval_expr ge ve te m operand src ->
  PTree.get record_number_symbol ve = None -> PTree.get slot ve = Some (out, tint) ->
  ordinary_steps ge (Clight.State code (record_number_from_operand operand temp result slot lo hi) k ve te m)
    (number_entry src lo hi (Vptr out Ptrofs.zero) (Clight.Kcall (Some result) code ve (PTree.set temp src te) k) m).
Proof.
  cbn zeta. intros Linked Ptr Operand NoShadow Local.
  pose proof linked_number_definitions as Sites. rewrite Linked in Sites. destruct Sites as (Site & _ & _).
  destruct (defmap_callable _ _ _ Site) as (b & Symbol & Found).
  unfold record_number_from_operand. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := src); exact Operand |].
  eapply next; [apply ClightLocal.step_skip_seq |].
  unfold record_number_stmt, number_entry. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero); try reflexivity.
  - apply ConfigNumberEntry.number_callable; [exact NoShadow | exact Symbol | reflexivity].
  - eapply eval_Econs with (v1 := src).
    + apply eval_Etempvar, PTree.gss.
    + destruct src; try contradiction; reflexivity.
    + eapply eval_Econs; [apply eval_Econst_int | reflexivity |].
      eapply eval_Econs; [apply eval_Econst_int | reflexivity |].
      eapply eval_Econs with (v1 := Vptr out Ptrofs.zero).
      * apply eval_Eaddrof. now apply eval_Evar_local.
      * reflexivity.
      * apply eval_Enil.
  - exact Found.
Qed.

Theorem record_number_owned_operand_prefix program ep jm code ve te k fb fields n i operand temp result slot out
    lo hi sh token src old previous R :
  let ge := Clight.globalenv program in
  let outp := Vptr out Ptrofs.zero in
  let frame := (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) * R)%logic in
  ProgramLink.linked = Some program ->
  0 <= i < n -> n <= 6 -> Zlength fields = n -> Znth i fields = src ->
  (Mem.load Mptr (m_dry jm) fb (8 * i) = Some src -> Clight.eval_expr ge ve te (m_dry jm) operand src) ->
  PTree.get record_number_symbol ve = None ->
  PTree.get slot ve = Some (out, tint) -> readable_share sh ->
  number_caller_resources sh src token ep old outp previous frame (m_phi jm) ->
  isptr src /\ ordinary_steps ge
    (Clight.State code (record_number_from_operand operand temp result slot lo hi) k ve te (m_dry jm))
    (number_entry src lo hi outp (Clight.Kcall (Some result) code ve (PTree.set temp src te) k) (m_dry jm)).
Proof.
  cbn zeta. intros Linked Index AtMost Len Entry Operand NoShadow Slot Read Own.
  pose proof (ConfigLibc.owned_cstring_load jm sh src (token_bytes token) _ Read Own) as Dry.
  assert (Ptr : isptr src) by (destruct src; exact Dry || exact I).
  assert (Load : Mem.load Mptr (m_dry jm) fb (8 * i) = Some src).
  { change (8 * i) with (Ptrofs.unsigned Ptrofs.zero + sizeof uchar_ptr * i).
    eapply (load_owned_array_cell jm uchar_ptr Mptr n fields fb Ptrofs.zero i src VST.msl.seplog.TT);
      try reflexivity; try assumption.
    - split; [reflexivity | exact I].
    - change (JMeq src (Znth i fields)). exact (eq_ind_r (fun v => JMeq src v) (JMeq_refl src) Entry).
    - destruct src; try contradiction; discriminate.
    - eapply WritevMemory.use_derives; [|exact Own]. unfold number_caller_resources. cancel. }
  pose proof (record_number_loads_and_calls program code ve te k (m_dry jm) operand src temp result slot out lo hi
    Linked Ptr (Operand Load) NoShadow Slot) as Prefix.
  exact (conj Ptr Prefix).
Qed.

Theorem record_number_owned_prefix program ep jm code ve te k fb fields n i temp result slot out
    lo hi sh token src old previous R :
  let ge := Clight.globalenv program in
  let outp := Vptr out Ptrofs.zero in
  let frame := (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) * R)%logic in
  ProgramLink.linked = Some program ->
  0 <= i < n -> n <= 6 -> Zlength fields = n -> Znth i fields = src ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> PTree.get record_number_symbol ve = None ->
  PTree.get slot ve = Some (out, tint) -> readable_share sh ->
  number_caller_resources sh src token ep old outp previous frame (m_phi jm) ->
  isptr src /\ ordinary_steps ge
    (Clight.State code (record_number_from_field i temp result slot lo hi) k ve te (m_dry jm))
    (number_entry src lo hi outp (Clight.Kcall (Some result) code ve (PTree.set temp src te) k) (m_dry jm)).
Proof.
  cbn zeta. intros Linked Index AtMost Len Entry Fields NoShadow Slot Read Own.
  unfold record_number_from_field. eapply record_number_owned_operand_prefix; try eassumption.
  now apply eval_record_field with (fb := fb) (i := i); [lia |].
Qed.

(* The same field load and call shape occurs at both DELAY number sites,
   the CONFIG capacity field, and the TASK value field. *)
Theorem record_number_at_field program w log pid p f stream ids jm code ve te k fb fields n i temp result slot out
    lo hi sh token src old previous R :
  let ge := Clight.globalenv program in
  let ep := errno_cell p in
  let outp := Vptr out Ptrofs.zero in
  let host := replace_input_life w log pid p f stream ids in
  let frame := (data_at Tsh (tarray uchar_ptr n) fields (Vptr fb Ptrofs.zero) * R)%logic in
  ProgramLink.linked = Some program -> mapping w = None -> heap_matches ids jm ->
  0 <= i < n -> n <= 6 -> Zlength fields = n -> Znth i fields = src ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> PTree.get record_number_symbol ve = None ->
  PTree.get slot ve = Some (out, tint) ->
  readable_share sh -> DecimalPrefix.token_has_no_space token -> int_range lo -> int_range hi ->
  number_caller_resources sh src token ep old outp previous frame (m_phi jm) ->
  exists answer err after,
    input_path ge pid (host (Clight.State code (record_number_from_field i temp result slot lo hi) k ve te (m_dry jm)))
      [InputMemory pid ParseDecimal]
      (host (Clight.State code Sskip k ve (PTree.set result (number_status answer) (PTree.set temp src te)) (m_dry after))) /\
    heap_matches ids after /\ number_outcome token lo hi answer /\
    number_caller_resources sh src token ep err outp (number_written previous answer) frame (m_phi after).
Proof.
  cbn zeta. intros Linked Map Heap Index AtMost Len Entry Fields NoShadow Slot Read NoSpace Low High Own.
  destruct (record_number_owned_prefix program (errno_cell p) jm code ve te k fb fields n i temp result slot out
    lo hi sh token src old previous R Linked Index AtMost Len Entry Fields NoShadow Slot Read Own) as (Ptr & Prefix).
  set (call_k := Clight.Kcall (Some result) code ve (PTree.set temp src te) k) in *.
  destruct (linked_number_executes program w log pid p f stream ids jm call_k src lo hi (Vptr out Ptrofs.zero) sh token old previous _
    Linked Map Ptr Heap Read NoSpace Low High Own) as (answer & err & after & Calls & AfterHeap & Outcome & Resources).
  exists answer, err, after. split; [|exact (conj AfterHeap (conj Outcome Resources))].
  change [InputMemory pid ParseDecimal] with ([] ++ [InputMemory pid ParseDecimal] ++ []).
  eapply input_path_append.
  - apply InputSilent. eapply input_c_steps_replace; [exact Map | exact Prefix].
  - eapply input_path_append; [exact Calls |]. apply InputSilent. apply input_c_steps_replace; [exact Map |].
    eapply next; [apply ClightLocal.step_returnstate | apply done].
Qed.
