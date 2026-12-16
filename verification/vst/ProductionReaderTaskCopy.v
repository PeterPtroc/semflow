From Coq Require Import Lia List Relation_Operators Strings.String.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps.
From SemFlow Require Import ConfigClight ConfigHeapCalls ConfigOwned ConfigReadCopyStep ConfigReadEndStep ConfigReadStart ConfigReadTokenControl
  MainReadParser ProcessCore ProcessInput ProductionExecution ProductionReaderDelay ProductionReaderEntry
  ProductionReaderImage ProductionReaderTaskControl ProductionReaderTaskId ProductionReaderTaskSearch.
From SemFlow Require ClightLocal ClightStackInit ConfigLibc ConfigTask ConfigWords ProgramLink ProductionDiagnostics ProductionInput.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition task_copy_call := Scall (Some _t'7) (Evar _strdup (Tfunction [uchar_ptr] uchar_ptr cc_default)) [Etempvar _id uchar_ptr].
Definition task_copy_assign := Sset _copy (Etempvar _t'7 uchar_ptr).
Definition task_no_memory := Sreturn (Some (Evar (config_global ___stringlit_10) (tarray tuchar 24))).
Definition task_copy_guard := Sifthenelse (Ebinop Cop.Oeq (Etempvar _copy uchar_ptr) id_null tint) task_no_memory Sskip.
Definition task_append_tail := match task_copy_tail with Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Definition task_after_copy := Ssequence task_copy_guard task_append_tail.
Definition task_copy_k ve te k := Clight.Kcall (Some _t'7) linked_task ve te
  (Clight.Kseq task_copy_assign (Clight.Kseq task_after_copy k)).
Definition task_copy_request ve te k target m := Clight.Callstate copy_external [target] (task_copy_k ve te k) m.

Theorem task_copy_generated : task_copy_tail = Ssequence (Ssequence task_copy_call task_copy_assign) task_after_copy.
Proof. reflexivity. Qed.

Local Lemma task_requests_copy program ve te k m target :
  ProgramLink.linked = Some program -> PTree.get _id te = Some target -> isptr target -> PTree.get _strdup ve = None ->
  ClightStackInit.ordinary_steps (Clight.globalenv program) (Clight.State linked_task task_copy_tail k ve te m)
    (task_copy_request ve te k target m).
Proof.
  intros Linked Id Ptr Shadow. set (ge := Clight.globalenv program) in *.
  pose proof linked_reader_copy_symbols as Sites. rewrite Linked in Sites. destruct Sites as (Site & _).
  destruct (defmap_callable _ _ _ Site) as (b & Symbol & Found). fold ge in Symbol, Found.
  rewrite task_copy_generated. do 2 (eapply next; [apply ClightLocal.step_seq |]).
  unfold task_copy_call, task_copy_request, task_copy_k. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := target); [now apply eval_Etempvar | | constructor].
    destruct target; try contradiction; reflexivity.
  - exact Found.
Qed.

Definition task_copy_temps te reply := PTree.set _copy (ConfigTask.duplicate_address reply) (PTree.set _t'7 (ConfigTask.duplicate_address reply) te).
Definition task_copy_exit k ve te m (reply : option IdAllocation) := match reply with
  | Some _ => Clight.State linked_task task_append_tail k ve (task_copy_temps te reply) m
  | None => Clight.State linked_task task_no_memory (Clight.Kseq task_append_tail k) ve (task_copy_temps te reply) m
  end.

Local Lemma task_observes_copy ge ve te k m (reply : option IdAllocation) :
  pointer_test m (ConfigTask.duplicate_address reply) (if reply then true else false) ->
  ClightStackInit.ordinary_steps ge (Clight.Returnstate (ConfigTask.duplicate_address reply) (task_copy_k ve te k) m)
    (task_copy_exit k ve te m reply).
Proof.
  intro Test. unfold task_copy_k, task_copy_assign.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.duplicate_address reply); apply eval_Etempvar, PTree.gss |].
  eapply next; [apply ClightLocal.step_skip_seq |]. unfold task_after_copy. eapply next; [apply ClightLocal.step_seq |].
  unfold task_copy_guard, id_null. eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := if reply then false else true) (v1 := Val.of_bool (if reply then false else true)).
    + eapply eval_Ebinop with (v1 := ConfigTask.duplicate_address reply) (v2 := nullval).
      * apply eval_Etempvar, PTree.gss.
      * eapply eval_Ecast; [constructor | reflexivity].
      * destruct reply as [a|]; [|reflexivity].
        destruct Test as [(_ & Contra) | (b & ofs & At & _ & Valid)]; [discriminate |]. rewrite At.
        change (option_map Val.of_bool (if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs)
          then Some false else None) = Some Vfalse). now rewrite Valid.
    + destruct reply; reflexivity.
  - destruct reply; [eapply next; [apply ClightLocal.step_skip_seq | apply done] | apply done].
Qed.

Local Lemma selected_task_copy p kind ve te k target m returned :
  input_memory_call p kind (task_copy_request ve te k target m) returned ->
  exists before reply memory,
    kind = DuplicateReaderAllocation before reply /\
    returned = Clight.Returnstate (ConfigTask.duplicate_address reply) (task_copy_k ve te k) memory /\
    ConfigLibc.libc_strdup p target m reply memory.
Proof.
  destruct kind; cbn [input_memory_call]; intro Called; inversion Called; subst.
  do 3 eexists. exact (conj eq_refl (conj eq_refl ltac:(eassumption))).
Qed.

Theorem fair_reader_task_copy points program call run ep opened log ids jm k ve te target bytes old R n :
  let pr := process None ep (Running (task_copy_request ve te k target (m_dry jm))) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  PTree.get _id te = Some target -> PTree.get _strdup ve = None -> heap_matches ids jm ->
  dup_resources Tsh target bytes pr old ids R (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_task task_copy_tail k ve te (m_dry jm)) ->
  exists j reply after err,
    reader_number_current call run ep opened log (ConfigTask.duplicate_allocations ids reply) j
      (task_copy_exit k ve te (m_dry after) reply) /\
    reader_number_segment run n [InputMemory (root_pid call) (DuplicateReaderAllocation ids reply)] j /\
    (forall a, reply = Some a -> copied_image (m_dry jm) (m_dry after) (id_block a)) /\
    ConfigTask.duplicate_result ids bytes reply /\ heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
    (ConfigTask.duplicate_content bytes reply * dup_resources Tsh target bytes pr err (ConfigTask.duplicate_allocations ids reply) R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Id Shadow Heap Owned AtCopy.
  set (request := task_copy_request ve te k target (m_dry jm)) in *.
  set (pr := process None ep (Running request)) in *.
  pose proof (ConfigLibc.owned_cstring_load jm Tsh _ _ _ readable_share_top Owned) as Dry.
  assert (Ptr : isptr target) by (destruct target; exact I || exact Dry).
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n Linked Exec Fairly
    (task_requests_copy program ve te k (m_dry jm) target Linked Id Ptr Shadow) AtCopy)
    as (entered & (AtRequest & Handle & Open & Log & Ledger) & Prefix).
  destruct (ConfigLibc.strdup_dry_success_exists pr target bytes (m_dry jm) Dry) as (allocated & possible & Available).
  destruct (fair_reader_memory_reply points program call run ep opened log "strdup"%string _ _ _ _ _ (task_copy_k ve te k)
    (m_dry jm) entered Linked Exec Fairly eq_refl AtRequest Handle Open Owner Log)
    as (selected & kind & ids' & returned & code & Replies & Seen & Class & Called & Heaps & Returned
      & Rest & Log' & Ledger' & In & Out & Handle').
  { exists (DuplicateReaderAllocation ids (Some allocated)), (ConfigTask.duplicate_allocations ids (Some allocated)),
      (Clight.Returnstate (ConfigTask.duplicate_address (Some allocated)) (task_copy_k ve te k) possible).
    split; [now constructor | exact (conj Ledger eq_refl)]. }
  destruct (selected_task_copy _ _ _ _ _ _ _ _ Called) as (before & reply & memory & -> & -> & Selected).
  cbn [input_memory_heaps] in Heaps. destruct Heaps as (AtLedger & ->). rewrite Ledger in AtLedger. subst before.
  destruct (strdup_call_realizes_contract jm pr Tsh target bytes old ids R reply memory readable_share_top Heap Owned Selected)
    as (after & err & DryAfter & Duplicated & AfterHeap & Post).
  subst memory.
  assert (Test : pointer_test (m_dry after) (ConfigTask.duplicate_address reply) (if reply then true else false)).
  { destruct reply; [|left; auto].
    exact (cstring_pointer_test after Tsh bytes _ _ readable_share_top Post). }
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log (ConfigTask.duplicate_allocations ids reply)
    _ _ (S selected) Linked Exec Fairly (task_observes_copy (Clight.globalenv program) ve te k (m_dry after) reply Test)
    (conj Returned (conj Handle' (conj Rest (conj Log' Ledger'))))) as (j & End & Suffix).
  assert (Image : forall a, reply = Some a -> copied_image (m_dry jm) (m_dry after) (id_block a)).
  { intros a Eq. subst reply. eapply reader_duplicate_image; exact Selected. }
  exists j, reply, after, err. refine (conj End (conj _ (conj Image (conj Duplicated (conj AfterHeap Post))))).
  refine (ProductionReaderDelay.reader_number_append run n entered j [] _ Prefix _).
  refine (ProductionReaderDelay.reader_number_append run entered (S selected) j
    [InputMemory (root_pid call) (DuplicateReaderAllocation ids reply)] [] _ Suffix).
  split; [lia |]. refine (conj In (conj Out _)). eapply ReaderEventsCons with (at_reply := selected);
    [lia | exact Class | exact Seen | constructor].
Qed.
