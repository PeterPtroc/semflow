From Coq Require Import Lia Operators_Properties Relation_Operators Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadFields ConfigReadAssembly
  ConfigReadWord ConfigReadCopyStep ConfigReadTokenControl ConfigHeapCalls ConfigReadFlow ConfigReadCleanup MainReadParser ProcessInput.
From SemFlow Require ConfigLibc ConfigTask ConfigWords ConfigNumber ProcessCore ProgramLink WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.

Definition field_error_address label := Vptr label Ptrofs.zero.
Definition field_error_string label := cstring Ers (ConfigWords.bytes field_allocation_message) (field_error_address label).

Definition tested_copy_temps te reply := PTree.set _t'19 (ConfigTask.duplicate_address reply) (copy_temps te reply).
Definition after_reader_field k ve te n width label reply m :=
  match reply with
  | Some _ => Clight.State linked_reader (reader_after_count_test n width) (reader_token_cont k) ve
      (advanced_count_temps (tested_copy_temps te reply) n) m
  | None => Clight.State linked_reader reader_report (Clight.Kseq reader_cleanup k) ve
      (PTree.set _error (field_error_address label) (tested_copy_temps te reply)) m
  end.

Lemma reader_field_continues ge k ve te jm fb slots n width label sh word bytes p err ids reply R :
  0 <= n < width -> width <= 6 ->
  PTree.get _count te = Some (size_word n) -> PTree.get _expected te = Some (size_word width) ->
  copied_frame p fb slots n sh word bytes err ids reply (field_error_string label * R)%logic (m_phi jm) ->
  ordinary_steps ge
    (after_copy_check linked_reader ve (copy_temps te reply) (reader_token_cont k) reader_after_word_copy
      (field_error_address label) reply (m_dry jm))
    (after_reader_field k ve te n width label reply (m_dry jm)).
Proof.
  intros Index Width Count Expected Own.
  destruct reply as [a|].
  - cbn [after_copy_check after_reader_field]. fold (tested_copy_temps te (Some a)).
    apply reader_selects_commit; [exact Index | exact Width | |];
      unfold tested_copy_temps, copy_temps; now rewrite !PTree.gso by discriminate.
  - unfold after_reader_field, after_copy_check. fold (tested_copy_temps te None).
    apply reader_token_failure_to_report with (address := field_error_address label); [apply PTree.gss |].
    assert (Literal : (field_error_string label *
      (copy_slots fb (upd_Znth n slots nullval) * dup_resources sh word bytes p err ids R))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. unfold copied_frame, dup_resources.
      cbn [ConfigTask.duplicate_address ConfigTask.duplicate_content ConfigTask.duplicate_allocations]. cancel. }
    apply (cstring_pointer_test jm Ers (ConfigWords.bytes field_allocation_message) (field_error_address label) _ readable_Ers Literal).
Qed.

Local Lemma copy_token_is_live p jm fb slots sh word bytes err ids R :
  readable_share sh -> copy_frame p fb slots sh word bytes err ids R (m_phi jm) ->
  pointer_test (m_dry jm) word true.
Proof.
  intros Read Owned.
  apply (cstring_pointer_test jm sh bytes word
    (copy_slots fb slots * ConfigNumber.errno_at (ProcessCore.errno_cell p) err * heap_ids ids * R)%logic Read).
  eapply WritevMemory.use_derives; [|exact Owned]. unfold copy_frame, dup_resources. cancel.
Qed.

(* The opening branch has established the width. Consume the selected
   allocation reply, then reach either the commit test's chosen successor
   or the common line-report control state. *)
Theorem linked_reader_loop_copies_field program w log pid p f state k ve te jm fb slots n width label sh word bytes err ids R reply memory :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None ->
  0 <= n < width -> width <= 6 -> Zlength slots = 6 ->
  PTree.get _count te = Some (size_word n) -> PTree.get _expected te = Some (size_word width) -> PTree.get _word te = Some word ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _strdup ve = None -> PTree.get linked_copy_label ve = None ->
  Genv.find_symbol ge linked_copy_label = Some label -> readable_share sh -> heap_matches ids jm ->
  copy_frame p fb slots sh word bytes err ids (field_error_string label * R)%logic (m_phi jm) ->
  ConfigLibc.libc_strdup p word (m_dry jm) reply memory ->
  exists after e, ConfigTask.duplicate_result ids bytes reply /\
    heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
    copied_frame p fb slots n sh word bytes e ids reply (field_error_string label * R)%logic (m_phi after) /\
    input_path ge pid
      (replace_input_life w log pid p f state ids (Clight.State linked_reader
        (copy_fragment linked_copy_label reader_after_word_copy) (reader_token_cont k) ve te (m_dry jm)))
      [InputMemory pid (DuplicateReaderAllocation ids reply)]
      (replace_input_life w log pid p f state (ConfigTask.duplicate_allocations ids reply)
        (after_reader_field k ve te n width label reply (m_dry after))).
Proof.
  cbn zeta. intros Linked Map Index Width Slots Count Expected Word Fields DupGlobal ErrorGlobal Symbol Read Heap Owned Call.
  assert (Ptr : isptr word).
  { destruct (copy_token_is_live p jm fb slots sh word bytes err ids _ Read Owned)
      as [(_ & Contra) | (b & ofs & -> & _)]; [discriminate | exact I]. }
  destruct (reader_copy_scheduled program w p log pid f state linked_reader ve te (reader_token_cont k) jm
    linked_copy_label label reader_after_word_copy fb slots n sh word bytes err ids (field_error_string label * R)%logic reply memory
    Linked Map ltac:(lia) Slots Count Fields ErrorGlobal Symbol DupGlobal Ptr Word Read Heap Owned Call)
    as (after & e & Copied & NewHeap & Post & Path).
  exists after, e. split; [exact Copied | split; [exact NewHeap | split; [exact Post |]]].
  rewrite <- (app_nil_r [InputMemory pid (DuplicateReaderAllocation ids reply)]) at 1.
  eapply input_path_append; [exact Path |]. apply InputSilent. apply input_c_steps_replace; [exact Map |].
  eapply reader_field_continues; [exact Index | exact Width | exact Count | exact Expected | exact Post].
Qed.

(* Recover the existing field-array predicate without re-proving its
   ownership or the layout of the new slot. *)
Theorem reader_successful_copy_extends_fields p jm fb saved old tail sh word raw e ids a R :
  copied_frame p fb (field_slots (map storage saved) (old :: tail)) (Zlength saved) sh word
    (ConfigNumber.token_bytes raw) e ids (Some a) (saved_texts saved * R)%logic (m_phi jm) ->
  (copy_slots fb (field_slots (map storage (saved ++ [saved_field a raw])) tail) *
   (saved_texts (saved ++ [saved_field a raw]) *
    dup_resources sh word (ConfigNumber.token_bytes raw) p e (ids ++ [a]) R))%logic (m_phi jm).
Proof.
  intro Owned. eapply WritevMemory.use_derives; [|exact Owned].
  unfold copied_frame. cbn [ConfigTask.duplicate_address ConfigTask.duplicate_allocations ConfigTask.duplicate_content].
  change (id_pointer a) with (id_pointer (storage (saved_field a raw))) at 1.
  rewrite store_adds_next_field. unfold saved_texts. rewrite !map_app, fold_right_sepcon_app. cbn [map fold_right_sepcon].
  unfold saved_word, ConfigTask.word_at, ConfigTask.word_bytes, dup_resources. cbn [storage text ConfigTask.chars ConfigTask.address].
  cancel.
Qed.

(* Resume a record that already has at least one field. The pointer guard
   uses the current token's storage, and the same count/width conditions
   apply whether the previous field was on this line or a preceding one. *)
Theorem linked_reader_continues_record program w log pid p f state k ve te jm fb slots n width label sh word bytes err ids R reply memory :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> ProcessCore.mapping w = None ->
  0 < n < width -> width <= 6 -> Zlength slots = 6 ->
  PTree.get _count te = Some (size_word n) -> PTree.get _expected te = Some (size_word width) -> PTree.get _word te = Some word ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get _strdup ve = None -> PTree.get linked_copy_label ve = None ->
  Genv.find_symbol ge linked_copy_label = Some label -> readable_share sh -> heap_matches ids jm ->
  copy_frame p fb slots sh word bytes err ids (field_error_string label * R)%logic (m_phi jm) ->
  ConfigLibc.libc_strdup p word (m_dry jm) reply memory ->
  exists after e, ConfigTask.duplicate_result ids bytes reply /\
    heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
    copied_frame p fb slots n sh word bytes e ids reply (field_error_string label * R)%logic (m_phi after) /\
    input_path ge pid
      (replace_input_life w log pid p f state ids (reader_token_head k ve te (m_dry jm)))
      [InputMemory pid (DuplicateReaderAllocation ids reply)]
      (replace_input_life w log pid p f state (ConfigTask.duplicate_allocations ids reply)
        (after_reader_field k ve te n width label reply (m_dry after))).
Proof.
  cbn zeta. intros Linked Map Index Width Slots Count Expected Word Fields DupGlobal ErrorGlobal Symbol Read Heap Owned Call.
  destruct (linked_reader_loop_copies_field program w log pid p f state k ve te jm fb slots n width label sh word bytes err ids R reply memory
    Linked Map ltac:(lia) Width Slots Count Expected Word Fields DupGlobal ErrorGlobal Symbol Read Heap Owned Call)
    as (after & e & Copied & NewHeap & Post & Path).
  exists after, e. split; [exact Copied | split; [exact NewHeap | split; [exact Post |]]].
  eapply (input_path_append _ pid _ _ _ [] [InputMemory pid (DuplicateReaderAllocation ids reply)]); [|exact Path].
  apply InputSilent. apply input_c_steps_replace; [exact Map |].
  apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt.
  - exact (reader_token_guard _ k ve te (m_dry jm) word true Word
      (copy_token_is_live p jm fb slots sh word bytes err ids _ Read Owned)).
  - apply reader_outstanding_record_reaches_copy with (n := n); [lia | exact Count].
Qed.
