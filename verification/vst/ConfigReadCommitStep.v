From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigReadRecords ConfigReadAssembly
  ConfigReadClose ConfigReadCommit ConfigReadCopyStep ConfigReadFieldStep ConfigReadTokenControl
  ConfigReadEndStep ConfigReadFlow ConfigReadCleanup ConfigReadFieldReleaseStep ConfigHeap ConfigHeapCalls
  MainReadParser ProcessInput ConfigReadReleaseStep ConfigReadInvariant ConfigReadPrefix ConfigReadOpen.
From SemFlow Require ClightLocal ConfigDispatch ConfigWords ConfigTask ProcessCore ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition commit_site := config_global _parse_record.
Definition linked_record_parser := ProgramLink.rename_func config_global f_parse_record.
Definition store_record_reply := Sset _error (Etempvar _t'11 uchar_ptr).
Definition commit_cont ve te k := Clight.Kcall (Some _t'11) linked_reader ve te
  (Clight.Kseq store_record_reply (Clight.Kseq after_record_statement (reader_token_cont k))).
Definition commit_request ve te k cfg fb width m :=
  Clight.Callstate (Ctypes.Internal linked_record_parser) [cfg; size_word width; Vptr fb Ptrofs.zero]
    (commit_cont ve te k) m.

Theorem reader_commit_arm_generated :
  reader_commit_arm = Ssequence (ProgramLink.rename_stmt config_global commit_record) after_record_statement.
Proof. reflexivity. Qed.

Theorem linked_record_commit_site :
  match ProgramLink.linked with
  | Some program => PTree.get commit_site (prog_defmap program) = Some (Gfun (Ctypes.Internal linked_record_parser))
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

(* The full-count branch passes the actual config pointer, count and local
   field array to the linked parser, with no external action in this prefix. *)
Theorem reader_enters_record_parser program k ve te m cfg fb width :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> PTree.get commit_site ve = None ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _config te = Some cfg -> isptr cfg ->
  PTree.get _count te = Some (size_word width) ->
  ordinary_steps ge (Clight.State linked_reader reader_commit_arm (reader_token_cont k) ve te m)
    (commit_request ve te k cfg fb width m).
Proof.
  cbn zeta. intros Linked Local Fields Config Ptr Count.
  pose proof linked_record_commit_site as DefinitionAtSite. rewrite Linked in DefinitionAtSite.
  destruct (defmap_callable _ _ _ DefinitionAtSite) as (b & Symbol & Found).
  rewrite reader_commit_arm_generated. unfold commit_record. cbn [ProgramLink.rename_stmt ProgramLink.rename_expr].
  eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |]. eapply next; [|apply done].
  unfold commit_request, commit_cont, store_record_reply, commit_site in *.
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := cfg).
    + now apply eval_Etempvar.
    + destruct cfg; try contradiction; reflexivity.
    + eapply eval_Econs with (v1 := size_word width).
      * now apply eval_Etempvar.
      * reflexivity.
      * eapply eval_Econs with (v1 := Vptr fb Ptrofs.zero).
        -- eapply eval_Elvalue with (loc := fb) (ofs := Ptrofs.zero) (bf := Full);
             [now apply eval_Evar_local | now apply deref_loc_reference].
        -- reflexivity.
        -- constructor.
  - exact Found.
Qed.

(* Reconstruct the grammar request from the fields that made the generated
   comparison take its full-count branch. Only ordinary steps are needed
   to reach the linked parser on the caller's memory. *)
Theorem reader_full_record_parser_prefix program k ve te m cfg fb phase saved fresh expected label other :
  let ge := Clight.globalenv program in
  let width := choose_new (Zlength saved) expected (grammar_width phase (saved_word fresh)) in
  let live := saved ++ [fresh] in
  let temps := advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved) in
  ProgramLink.linked = Some program ->
  PTree.get commit_site ve = None -> PTree.get _fields ve = Some (fb, field_array) ->
  PTree.get _config te = Some cfg -> isptr cfg ->
  pending_fields phase saved expected -> 0 < width -> Zlength live = width ->
  exists req, reader_request phase req /\ ConfigDispatch.words req = map saved_word live /\
    width = ConfigDispatch.width req /\ task_other_matches req other /\
    ordinary_steps ge (after_reader_field k ve te (Zlength saved) width label (Some (storage fresh)) m)
      (commit_request ve temps k cfg fb (ConfigDispatch.width req) m).
Proof.
  cbn zeta. intros Linked Local Fields Config Ptr Pending Width Full.
  pose proof (pending_field_push phase saved fresh expected other Pending Width) as (_ & _ & Request).
  destruct (Request Full) as (req & Required & Words & WidthEq & Ledger).
  exists req. split; [exact Required | split; [exact Words | split; [exact WidthEq | split; [exact Ledger |]]]].
  assert (Count : Zlength saved + 1 = ConfigDispatch.width req).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Full. lia. }
  unfold after_reader_field, reader_after_count_test. rewrite WidthEq, Count, Z.eqb_refl.
  pose proof (reader_enters_record_parser program k ve
    (advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved)) m cfg fb (ConfigDispatch.width req)
    Linked Local Fields) as Enter.
  assert (Config' : PTree.get _config (advanced_count_temps (tested_copy_temps te (Some (storage fresh)))
      (Zlength saved)) = Some cfg).
  { unfold advanced_count_temps, tested_copy_temps, copy_temps. now rewrite !PTree.gso by discriminate. }
  assert (Count' : PTree.get _count (advanced_count_temps (tested_copy_temps te (Some (storage fresh)))
      (Zlength saved)) = Some (size_word (ConfigDispatch.width req))).
  { unfold advanced_count_temps. now rewrite PTree.gss, Count. }
  exact (Enter Config' Ptr Count').
Qed.

Theorem linked_reader_full_record_calls_parser program w log pid p f state k ve te m cfg fb phase saved fresh expected label ids other
    origin events :
  let ge := Clight.globalenv program in
  let width := choose_new (Zlength saved) expected (grammar_width phase (saved_word fresh)) in
  let live := saved ++ [fresh] in
  let temps := advanced_count_temps (tested_copy_temps te (Some (storage fresh))) (Zlength saved) in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None ->
  PTree.get commit_site ve = None -> PTree.get _fields ve = Some (fb, field_array) ->
  PTree.get _config te = Some cfg -> isptr cfg ->
  pending_fields phase saved expected -> 0 < width -> Zlength live = width ->
  input_path ge pid origin events
    (replace_input_life w log pid p f state ids
      (after_reader_field k ve te (Zlength saved) width label (Some (storage fresh)) m)) ->
  exists req, reader_request phase req /\ ConfigDispatch.words req = map saved_word live /\
    width = ConfigDispatch.width req /\ task_other_matches req other /\
    input_path ge pid origin events
      (replace_input_life w log pid p f state ids (commit_request ve temps k cfg fb (ConfigDispatch.width req) m)).
Proof.
  cbn zeta. intros Linked Map Local Fields Config Ptr Pending Width Full Path.
  destruct (reader_full_record_parser_prefix program k ve te m cfg fb phase saved fresh expected label other
    Linked Local Fields Config Ptr Pending Width Full) as (req & Required & Words & WidthEq & Ledger & Enter).
  exists req. split; [exact Required | split; [exact Words | split; [exact WidthEq | split; [exact Ledger |]]]].
  pose proof (input_c_steps_replace (Clight.globalenv program) pid w p log f state ids _ _ Map Enter) as Steps.
  pose proof (input_path_append _ _ _ _ _ events [] Path (InputSilent _ _ _ _ Steps)) as Reaches.
  now rewrite app_nil_r in Reaches.
Qed.

Definition committed_reply_temps te (answer : val) := PTree.set _error answer (PTree.set _t'11 answer te).
Definition committed_success_temps te := PTree.set _has_config (Val.of_bool true) (committed_reply_temps te nullval).
Definition record_release := field_cleanup _t'12 _t'18.

(* Check the actual return assignment and pointer guard. An error exits
   through the common report. Success sets has_config before any free. *)
Theorem reader_checks_record_reply ge k ve te m answer failed :
  pointer_test m answer failed ->
  ordinary_steps ge (Clight.Returnstate answer (commit_cont ve te k) m)
    (if failed then Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve
         (committed_reply_temps te answer) m
     else Clight.State linked_reader record_release (reader_token_cont k) ve (committed_success_temps te) m).
Proof.
  intro Test. unfold commit_cont, store_record_reply.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_set, eval_Etempvar, PTree.gss |].
  eapply next; [apply ClightLocal.step_skip_seq |]. fold (committed_reply_temps te answer).
  unfold after_record_statement. eapply next; [apply ClightLocal.step_seq |]. unfold check_record.
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := failed) (v1 := Val.of_bool failed).
    + apply reader_eval_pointer_test with (address := answer); [apply PTree.gss | exact Test].
    + destruct failed; reflexivity.
  - destruct failed.
    + eapply reader_token_failure_to_report; [apply PTree.gss | exact Test].
    + destruct Test as [[-> _] | (? & ? & _ & Contra & _)]; [|discriminate].
      eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
      eapply next; [|eapply next; [apply ClightLocal.step_skip_seq | apply done]].
      unfold accept_record. apply ClightLocal.step_set.
      eapply eval_Ecast; [constructor | reflexivity].
Qed.

Lemma committed_fields_release_frame jm fb saved tail left right R :
  let live := map storage saved in
  let before := (left ++ live) ++ right in
  Forall saved_extent saved ->
  (copy_slots fb (field_slots live tail) * (saved_texts saved * (heap_ids before * R)))%logic (m_phi jm) ->
  field_release_frame fb (live ++ []) tail live left right R (m_phi jm).
Proof.
  cbn zeta. intros Extent Own. set (live := map storage saved) in *.
  eapply WritevMemory.use_derives; [|exact Own]. unfold field_release_frame, copy_slots.
  rewrite app_nil_r. eapply VST.msl.seplog.derives_trans with (Q :=
    (data_at Tsh field_array (field_slots live tail) (Vptr fb Ptrofs.zero) *
     (owned live * (heap_ids ((left ++ live) ++ right) * R)))%logic).
  - apply sepcon_derives; [apply VST.msl.seplog.derives_refl |].
    apply sepcon_derives; [exact (saved_texts_can_be_released _ Extent) | apply VST.msl.seplog.derives_refl].
  - cancel.
Qed.

(* Consume the successful return of the actual internal call. The input
   execution leading to that return remains a separate proof obligation. *)
Theorem linked_reader_releases_committed_fields program w log pid p f state k ve te jm fb saved tail left right R :
  let ge := Clight.globalenv program in
  let live := map storage saved in
  let before := (left ++ live) ++ right in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _free ve = None ->
  PTree.get _count te = Some (size_word (Zlength live)) -> Zlength (field_slots live tail) = 6 ->
  Forall saved_extent saved -> heap_matches before jm ->
  (copy_slots fb (field_slots live tail) * (saved_texts saved * (heap_ids before * R)))%logic (m_phi jm) ->
  exists events after temps,
    input_path ge pid
      (replace_input_life w log pid p f state before (Clight.Returnstate nullval (commit_cont ve te k) (m_dry jm))) events
      (replace_input_life w log pid p f state (left ++ right) (Clight.State linked_reader Sskip (reader_token_cont k) ve temps (m_dry after))) /\
    PTree.get _count temps = Some (size_word 0) /\ PTree.get _has_config temps = Some (Val.of_bool true) /\
    PTree.get _error temps = Some nullval /\ heap_matches (left ++ right) after /\
    (copy_slots fb (field_slots live tail) * (heap_ids (left ++ right) * R))%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Map Fields FreeVar Count Slots Extent Heap Own.
  (* The free site is also used by the reader's common exit. *)
  pose proof ConfigReadReleaseStep.linked_reader_cleanup as CleanupSites. rewrite Linked in CleanupSites.
  destruct CleanupSites as (_ & Free).
  destruct (defmap_callable _ _ _ Free) as (fn & Symbol & Found).
  set (live := map storage saved) in *.
  pose proof (committed_fields_release_frame jm fb saved tail left right R Extent Own) as Ready.
  assert (TempCount : PTree.get _count (committed_success_temps te) = Some (size_word (Zlength live))).
  { unfold committed_success_temps, committed_reply_temps. now rewrite !PTree.gso by discriminate. }
  destruct (reader_fields_release_scheduled _ linked_reader ve (reader_token_cont k) w log pid p f state _t'12 _t'18 fb fn
    live [] tail left right R (committed_success_temps te) jm Map ltac:(discriminate) ltac:(discriminate)
    Fields FreeVar Symbol Found ltac:(now rewrite app_nil_r) (saved_field_sizes _ Extent) TempCount Heap Ready)
    as (events & after & temps & Released & Zero & Kept & AfterHeap & Owned).
  exists events, after, temps. refine (conj _ (conj Zero (conj _ (conj _ (conj AfterHeap _))))).
  - eapply (input_path_append _ _ _ _ _ [] events); [|exact Released].
    apply InputSilent. apply input_c_steps_replace; [exact Map |].
    exact (reader_checks_record_reply _ k ve te (m_dry jm) nullval false (or_introl (conj eq_refl eq_refl))).
  - rewrite Kept by discriminate. apply PTree.gss.
  - rewrite Kept by discriminate. unfold committed_success_temps, committed_reply_temps; rewrite PTree.gso by discriminate. apply PTree.gss.
  - eapply WritevMemory.use_derives; [|exact Owned]. unfold field_release_frame, copy_slots.
    rewrite !app_nil_r. cancel.
Qed.
