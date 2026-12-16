From Coq Require Import Lia Relation_Operators Operators_Properties Strings.String.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem binop_lemmas4.
From VST.veric Require compcert_rmaps.
From compcert Require Import Globalenvs Maps Memdata.
From SemFlow Require Import ConfigClight ConfigOwned ConfigReadStart ConfigReadWord ConfigReadAdvance ConfigReadEndStep
  ConfigReadAssembly ConfigReadFlow ConfigReadIterationStep ConfigHeapCalls MainReadParser ProcessInput ProcessCore.
From SemFlow Require ClightLocal ConfigLibc ConfigTask ConfigWords ProgramLink ScalarArray ScalarArrayStore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition copy_external : Clight.fundef := Ctypes.External (EF_external "strdup"%string
  (mksignature [AST.Xptr] AST.Xptr cc_default)) [uchar_ptr] uchar_ptr cc_default.
Definition copy_assignment := Sassign (field_cell _count) (Etempvar _t'10 uchar_ptr).
Definition copy_guard label := ProgramLink.rename_stmt (fun id => if Pos.eqb id ___stringlit_22 then label else id) check_word.
Definition copy_tail label following := Ssequence (copy_guard label) following.
Definition copy_fragment label following := Ssequence capture_word (copy_tail label following).
Definition copy_cont code ve te k label following :=
  Clight.Kcall (Some _t'10) code ve te (Clight.Kseq copy_assignment (Clight.Kseq (copy_tail label following) k)).
Definition copy_request code ve te k label following word m :=
  Clight.Callstate copy_external [word] (copy_cont code ve te k label following) m.

Definition linked_copy_label := config_global ___stringlit_22.
Definition reader_word_loop_body := match fst reader_token_parts with Sloop body _ => body | _ => Sskip end.
Definition reader_word_block := match reader_word_loop_body with Ssequence _ body => body | _ => Sskip end.
Definition reader_after_word_copy := Ssequence increment_count
  (match reader_word_block with Ssequence _ (Ssequence _ (Ssequence _ (Ssequence _ tail))) => tail | _ => Sskip end).

Lemma reader_word_copy_generated :
  reader_word_block = Ssequence
    (match reader_word_block with Ssequence opening _ => opening | _ => Sskip end)
    (copy_fragment linked_copy_label reader_after_word_copy).
Proof. reflexivity. Qed.

Theorem linked_reader_copy_symbols :
  match ProgramLink.linked with
  | Some program => PTree.get _strdup (prog_defmap program) = Some (Gfun copy_external) /\
      PTree.get linked_copy_label (prog_defmap program) = Some (Gvar v___stringlit_22)
  | None => False
  end.
Proof. vm_compute. auto. Qed.

Theorem reader_copy_reaches_call (ge : Clight.genv) code ve te k m label following word fn :
  isptr word -> PTree.get _word te = Some word -> PTree.get _strdup ve = None ->
  Genv.find_symbol ge _strdup = Some fn -> Genv.find_funct_ptr ge fn = Some copy_external ->
  ordinary_steps ge (Clight.State code (copy_fragment label following) k ve te m)
    (copy_request code ve te k label following word m).
Proof.
  intros Word Temp Local Symbol Function. unfold copy_fragment, capture_word, copy_request, copy_cont.
  eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [|apply done]. eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := word).
    + now apply eval_Etempvar.
    + destruct word; try contradiction; reflexivity.
    + constructor.
  - exact Function.
Qed.

Lemma eval_reader_field_cell (ge : Clight.genv) ve te m fb index n :
  0 <= n < 6 -> PTree.get _fields ve = Some (fb, field_array) -> PTree.get index te = Some (size_word n) ->
  Clight.eval_lvalue ge ve te m (field_cell index) fb (Ptrofs.repr (8 * n)) Full.
Proof.
  intros Bounds Fields Count. unfold field_cell. apply eval_Ederef.
  eapply eval_Ebinop with (v1 := Vptr fb Ptrofs.zero) (v2 := size_word n).
  - eapply eval_Elvalue with (loc := fb) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_local | now apply deref_loc_reference].
  - now apply eval_Etempvar.
  - change (Some (Vptr fb (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8)
      (Ptrofs.of_int64 (Int64.repr n))))) = Some (Vptr fb (Ptrofs.repr (8 * n)))).
    unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia. now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
Qed.

Definition copy_slots fb slots := data_at Tsh field_array slots (Vptr fb Ptrofs.zero).
Definition copy_temps te reply := PTree.set _t'10 (ConfigTask.duplicate_address reply) te.

Local Lemma store_copy_result jm fb slots n reply R :
  0 <= n < 6 -> (copy_slots fb slots * R)%logic (m_phi jm) ->
  exists after,
    Mem.store Mptr (m_dry jm) fb (Ptrofs.unsigned (Ptrofs.repr (8 * n)))
      (ConfigTask.duplicate_address reply) = Some (m_dry after) /\
    compcert_rmaps.RML.R.ghost_of (m_phi after) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    (copy_slots fb (upd_Znth n slots (ConfigTask.duplicate_address reply)) * R)%logic (m_phi after).
Proof.
  intros Index Owned. set (v := ConfigTask.duplicate_address reply).
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Fit.
  assert (Field : field_address field_array [ArraySubsc n] (Vptr fb Ptrofs.zero) = Vptr fb (Ptrofs.repr (8 * n))).
  { rewrite field_address_offset by (eapply field_compatible_cons_Tarray; [reflexivity | exact Fit | exact Index]).
    change (Vptr fb (Ptrofs.add Ptrofs.zero (Ptrofs.repr (8 * n))) = Vptr fb (Ptrofs.repr (8 * n))).
    now rewrite Ptrofs.add_zero_l. }
  assert (Typed : tc_val uchar_ptr v).
  { destruct reply; cbn [v uchar_ptr ConfigTask.duplicate_address id_pointer]; [exact I | reflexivity]. }
  assert (RoundTrip : decode_val Mptr (encode_val Mptr v) = v).
  { destruct reply as [a|]; cbn [v ConfigTask.duplicate_address id_pointer].
    - exact (decode_encode_val_general (id_pointer a) Mptr Mptr).
    - reflexivity. }
  destruct (ScalarArrayStore.store_owned_array_cell jm uchar_ptr Mptr 6 slots (Vptr fb Ptrofs.zero) n
    v (Znth n slots) v R Index eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) Typed RoundTrip Owned)
    as (after & Store & Ghost & Updated).
  change (Mem.storev Mptr (m_dry jm) (field_address field_array [ArraySubsc n] (Vptr fb Ptrofs.zero)) v =
    Some (m_dry after)) in Store.
  exists after. rewrite Field in Store. exact (conj Store (conj Ghost Updated)).
Qed.

(* The application writes the return value even on ENOMEM, before testing
   the saved pointer. Only this one array cell changes. *)
Theorem reader_copy_stores_reply (ge : Clight.genv) code ve te k jm label following fb slots n reply ids R :
  0 <= n < 6 -> PTree.get _count te = Some (size_word n) -> PTree.get _fields ve = Some (fb, field_array) ->
  heap_matches ids jm -> (copy_slots fb slots * R)%logic (m_phi jm) ->
  exists after,
    ordinary_steps ge
      (Clight.Returnstate (ConfigTask.duplicate_address reply) (copy_cont code ve te k label following) (m_dry jm))
      (Clight.State code (copy_tail label following) k ve (copy_temps te reply) (m_dry after)) /\
    Mem.store Mptr (m_dry jm) fb (Ptrofs.unsigned (Ptrofs.repr (8 * n)))
      (ConfigTask.duplicate_address reply) = Some (m_dry after) /\
    heap_matches ids after /\ (copy_slots fb (upd_Znth n slots (ConfigTask.duplicate_address reply)) * R)%logic (m_phi after).
Proof.
  intros Index Count Fields (Head & Live & Distinct) Owned.
  destruct (store_copy_result jm fb slots n reply R Index Owned) as (after & Stored & Ghost & Updated).
  exists after. split.
  - unfold copy_cont. eapply next; [apply ClightLocal.step_returnstate |].
    eapply next; [apply ClightLocal.step_skip_seq |]. eapply next.
    { unfold copy_assignment. eapply ClightLocal.step_assign with
        (loc := fb) (ofs := Ptrofs.repr (8 * n)) (bf := Full)
        (v := ConfigTask.duplicate_address reply) (v2 := ConfigTask.duplicate_address reply).
      - apply eval_reader_field_cell; [exact Index | exact Fields |]. cbn [Clight.set_opttemp]. now rewrite PTree.gso by discriminate.
      - apply eval_Etempvar, PTree.gss.
      - destruct reply; reflexivity.
      - eapply assign_loc_value; [reflexivity | exact Stored]. }
    eapply next; [apply ClightLocal.step_skip_seq | apply done].
  - split; [exact Stored|]. split; [|exact Updated]. split; [now rewrite Ghost | split; [|exact Distinct]].
    unfold ConfigLibc.live_id_blocks, Mem.valid_block in *. erewrite Mem.nextblock_store; eassumption.
Qed.

Definition after_copy_check code ve te k following (msg : val) reply m :=
  let temps := PTree.set _t'19 (ConfigTask.duplicate_address reply) te in
  match reply with
  | Some _ => Clight.State code following k ve temps m
  | None => Clight.State code Sbreak (Clight.Kseq following k) ve (PTree.set _error msg temps) m
  end.

Local Lemma load_copy_result jm fb slots n reply R :
  0 <= n < 6 -> Zlength slots = 6 ->
  (copy_slots fb (upd_Znth n slots (ConfigTask.duplicate_address reply)) * R)%logic (m_phi jm) ->
  Mem.load Mptr (m_dry jm) fb (8 * n) = Some (ConfigTask.duplicate_address reply).
Proof.
  intros Index Slots Owned.
  change (8 * n)%Z with (Ptrofs.unsigned Ptrofs.zero + sizeof uchar_ptr * n).
  eapply (ScalarArray.load_owned_array_cell jm uchar_ptr Mptr 6
    (upd_Znth n slots (ConfigTask.duplicate_address reply)) fb Ptrofs.zero n); try (reflexivity || exact Owned || exact Index).
  - split; [reflexivity | exact I].
  - now rewrite Zlength_upd_Znth.
  - change (JMeq (ConfigTask.duplicate_address reply)
        (Znth n (upd_Znth n slots (ConfigTask.duplicate_address reply)))).
    rewrite upd_Znth_same by (rewrite Slots; exact Index). apply JMeq_refl.
  - destruct reply; discriminate.
Qed.

Local Lemma copy_null_guard (ge : Clight.genv) jm reply text R :
  (ConfigTask.duplicate_content text reply * R)%logic (m_phi jm) ->
  Cop.sem_binary_operation ge Cop.Oeq (ConfigTask.duplicate_address reply) uchar_ptr nullval (tptr tvoid) (m_dry jm) =
  Some (Val.of_bool (match reply with Some _ => false | None => true end)).
Proof.
  intro Owned. destruct reply as [[b n] |]; [|reflexivity].
  assert (Valid : Mem.weak_valid_pointer (m_dry jm) b 0 = true).
  { change 0 with (Ptrofs.unsigned Ptrofs.zero). apply weak_valid_pointer_dry.
    eapply WritevMemory.use_derives; [|exact Owned].
    apply valid_pointer_weak', sepcon_valid_pointer1, cstring_valid_pointer, readable_nonidentity, readable_share_top. }
  change (option_map Val.of_bool (if Mem.weak_valid_pointer (m_dry jm) b 0 then Some false else None) = Some Vfalse).
  now rewrite Valid.
Qed.

(* Observe the value reloaded from the field slot. A null result breaks the
   token loop before count is incremented, preserving the old live fields. *)
Theorem reader_checks_copy (ge : Clight.genv) code ve te k jm label label_block following fb slots n reply text R :
  0 <= n < 6 -> Zlength slots = 6 -> PTree.get _count te = Some (size_word n) ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get label ve = None -> Genv.find_symbol ge label = Some label_block ->
  (copy_slots fb (upd_Znth n slots (ConfigTask.duplicate_address reply)) * (ConfigTask.duplicate_content text reply * R))%logic (m_phi jm) ->
  ordinary_steps ge (Clight.State code (copy_tail label following) k ve te (m_dry jm))
    (after_copy_check code ve te k following (Vptr label_block Ptrofs.zero) reply (m_dry jm)).
Proof.
  intros Index Slots Count Fields Local Symbol Owned.
  pose proof (load_copy_result jm fb slots n reply _ Index Slots Owned) as Read.
  assert (Compared : Cop.sem_binary_operation ge Cop.Oeq (ConfigTask.duplicate_address reply) uchar_ptr nullval (tptr tvoid) (m_dry jm) =
    Some (Val.of_bool (match reply with Some _ => false | None => true end))).
  { set (SlotsAfter := copy_slots fb (upd_Znth n slots (ConfigTask.duplicate_address reply))) in *.
    apply (copy_null_guard ge jm reply text (SlotsAfter * R)%logic).
    rewrite <- sepcon_assoc, (sepcon_comm (ConfigTask.duplicate_content text reply)), sepcon_assoc.
    exact Owned. }
  unfold copy_tail, copy_guard. cbn [check_word ProgramLink.rename_stmt ProgramLink.rename_expr Pos.eqb].
  eapply next; [apply ClightLocal.step_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply next.
  { eapply ClightLocal.step_set with (v := ConfigTask.duplicate_address reply).
    eapply eval_Elvalue with (loc := fb) (ofs := Ptrofs.repr (8 * n)) (bf := Full).
    - apply eval_reader_field_cell; assumption.
    - eapply deref_loc_value; [reflexivity |].
      change (Mem.load Mptr (m_dry jm) fb (Ptrofs.unsigned (Ptrofs.repr (8 * n))) = Some (ConfigTask.duplicate_address reply)).
      now rewrite Ptrofs.unsigned_repr by rep_lia. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next with (y := Clight.State code
    (if match reply with Some _ => false | None => true end then
      Ssequence (Sset _error (Evar label (tarray tuchar 28))) Sbreak else Sskip) (Clight.Kseq following k) ve
    (PTree.set _t'19 (ConfigTask.duplicate_address reply) te) (m_dry jm)).
  - eapply ClightLocal.step_ifthenelse with (b := match reply with Some _ => false | None => true end)
      (v1 := Val.of_bool (match reply with Some _ => false | None => true end)).
    + eapply eval_Ebinop with (v1 := ConfigTask.duplicate_address reply) (v2 := nullval).
      * apply eval_Etempvar, PTree.gss.
      * eapply eval_Ecast; [constructor | reflexivity].
      * exact Compared.
    + destruct reply; reflexivity.
  - destruct reply; [eapply next; [apply ClightLocal.step_skip_seq | apply done] |].
    eapply next; [apply ClightLocal.step_seq |]. eapply next.
    + apply ClightLocal.step_set. eapply eval_Elvalue with (loc := label_block) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference].
    + eapply next; [apply ClightLocal.step_skip_seq | apply done].
Qed.

Definition copy_frame p fb slots sh word text err ids (R : mpred) :=
  (copy_slots fb slots * dup_resources sh word text p err ids R)%logic.

Definition copied_frame p fb slots n sh word text err ids reply (R : mpred) :=
  (copy_slots fb (upd_Znth n slots (ConfigTask.duplicate_address reply)) *
   (ConfigTask.duplicate_content text reply *
    dup_resources sh word text p err (ConfigTask.duplicate_allocations ids reply) R))%logic.

(* Join the existing strdup contract to the assignment and null check in
   the generated function. Both replies preserve the source token, which
   still belongs to the line cursor. *)
Theorem reader_copy_resumes (ge : Clight.genv) p code ve te k jm label label_block following fb slots n
    sh word text err ids (R : mpred) reply memory :
  0 <= n < 6 -> Zlength slots = 6 -> PTree.get _count te = Some (size_word n) ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get label ve = None ->
  Genv.find_symbol ge label = Some label_block -> readable_share sh -> heap_matches ids jm ->
  copy_frame p fb slots sh word text err ids R (m_phi jm) ->
  ConfigLibc.libc_strdup p word (m_dry jm) reply memory ->
  exists after e, ConfigTask.duplicate_result ids text reply /\
    Mem.store Mptr memory fb (Ptrofs.unsigned (Ptrofs.repr (8 * n)))
      (ConfigTask.duplicate_address reply) = Some (m_dry after) /\
    heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
    copied_frame p fb slots n sh word text e ids reply R (m_phi after) /\
    ordinary_steps ge
      (Clight.Returnstate (ConfigTask.duplicate_address reply) (copy_cont code ve te k label following) memory)
      (after_copy_check code ve (copy_temps te reply) k following (Vptr label_block Ptrofs.zero) reply (m_dry after)).
Proof.
  intros Index Slots Count Fields Local Symbol Read Heap Owned Libc.
  assert (Frame : dup_resources sh word text p err ids (copy_slots fb slots * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold copy_frame, dup_resources. cancel. }
  destruct (strdup_call_realizes_contract jm p sh word text err ids _ reply memory Read Heap Frame Libc)
    as (returned & e & Dry & Duplicated & Live & Resources).
  assert (FrameReturned :
    (copy_slots fb slots * (ConfigTask.duplicate_content text reply *
      dup_resources sh word text p e (ConfigTask.duplicate_allocations ids reply) R))%logic (m_phi returned)).
  { eapply WritevMemory.use_derives; [|exact Resources]. unfold dup_resources. cancel. }
  destruct (reader_copy_stores_reply ge code ve te k returned label following fb slots n reply _ _ Index Count Fields Live FrameReturned)
    as (after & Assignment & Stored & NewHeap & Post).
  assert (PTree.get _count (copy_temps te reply) = Some (size_word n)) as StillCount.
  { unfold copy_temps. now rewrite PTree.gso by discriminate. }
  pose proof (reader_checks_copy ge code ve (copy_temps te reply) k after label label_block following fb slots n reply text _
    Index Slots StillCount Fields Local Symbol Post) as Tested.
  exists after, e. split; [exact Duplicated |]. split; [now rewrite <- Dry | split; [exact NewHeap | split; [exact Post |]]].
  rewrite <- Dry. apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; eassumption.
Qed.

Theorem reader_copy_scheduled program w p log pid f state code ve te k jm label label_block following fb slots n
    sh word text err ids (R : mpred) reply memory :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> mapping w = None ->
  0 <= n < 6 -> Zlength slots = 6 -> PTree.get _count te = Some (size_word n) ->
  PTree.get _fields ve = Some (fb, field_array) -> PTree.get label ve = None ->
  Genv.find_symbol ge label = Some label_block -> PTree.get _strdup ve = None ->
  isptr word -> PTree.get _word te = Some word -> readable_share sh -> heap_matches ids jm ->
  copy_frame p fb slots sh word text err ids R (m_phi jm) ->
  ConfigLibc.libc_strdup p word (m_dry jm) reply memory ->
  exists after e, ConfigTask.duplicate_result ids text reply /\
    heap_matches (ConfigTask.duplicate_allocations ids reply) after /\
    copied_frame p fb slots n sh word text e ids reply R (m_phi after) /\
    input_path ge pid
      (replace_input_life w log pid p f state ids (Clight.State code (copy_fragment label following) k ve te (m_dry jm)))
      [InputMemory pid (DuplicateReaderAllocation ids reply)]
      (replace_input_life w log pid p f state (ConfigTask.duplicate_allocations ids reply)
        (after_copy_check code ve (copy_temps te reply) k following (Vptr label_block Ptrofs.zero) reply (m_dry after))).
Proof.
  cbn zeta. intros Linked Map Index Slots Count Fields Global Label NoShadow Ptr Word Read Heap Owned Libc.
  pose proof linked_reader_copy_symbols as Definitions. rewrite Linked in Definitions. destruct Definitions as (Def & _).
  destruct (defmap_callable _ _ _ Def) as (fn & Symbol & Found).
  destruct (reader_copy_resumes _ p code ve te k jm label label_block following fb slots n sh word text err ids R reply memory
    Index Slots Count Fields Global Label Read Heap Owned Libc) as (after & e & Duplicated & _ & NewHeap & Post & Continue).
  exists after, e. split; [exact Duplicated | split; [exact NewHeap | split; [exact Post |]]].
  eapply InputEmit.
  - apply input_c_steps_replace; [exact Map |].
    exact (reader_copy_reaches_call _ code ve te k (m_dry jm) label following word fn Ptr Word NoShadow Symbol Found).
  - eapply input_memory_call_schedule with (returned :=
      Clight.Returnstate (ConfigTask.duplicate_address reply) (copy_cont code ve te k label following) memory).
    + exact Map.
    + cbn [input_memory_call]. unfold copy_request, copy_external. constructor. exact Libc.
    + split; reflexivity.
  - apply InputSilent. now apply input_c_steps_replace.
Qed.

(* Interpret the reply actually selected by the scheduler at this pending
   call. The event cannot select a different allocation ledger. *)
Theorem scheduled_copy_realizes_contract ge w p log pid f state code ve te k jm label following fb slots sh word text err ids
    (R : mpred) reply dst :
  readable_share sh -> heap_matches ids jm -> copy_frame p fb slots sh word text err ids R (m_phi jm) ->
  input_step ge
    (replace_input_life w log pid p f state ids (copy_request code ve te k label following word (m_dry jm)))
    (InputMemory pid (DuplicateReaderAllocation ids reply)) dst ->
  exists returned e, ConfigTask.duplicate_result ids text reply /\
    heap_matches (ConfigTask.duplicate_allocations ids reply) returned /\
    (copy_slots fb slots * (ConfigTask.duplicate_content text reply *
      dup_resources sh word text p e (ConfigTask.duplicate_allocations ids reply) R))%logic (m_phi returned) /\
    dst = replace_input_life w log pid p f state (ConfigTask.duplicate_allocations ids reply)
      (Clight.Returnstate (ConfigTask.duplicate_address reply) (copy_cont code ve te k label following) (m_dry returned)).
Proof.
  intros Read Heap Owned Step.
  destruct (input_memory_reply_at _ _ _ _ _ _ _ _ _ _ _ Step) as (ids' & returned & -> & Ledger & Called).
  cbn [input_memory_heaps] in Ledger. destruct Ledger as (_ & ->).
  change (ConfigLibc.strdup_call p (copy_request code ve te k label following word (m_dry jm)) reply returned) in Called.
  unfold copy_request, copy_external, ProcessCore.syscall in *. inversion Called; subst.
  assert (Frame : dup_resources sh word text p err ids (copy_slots fb slots * R)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold copy_frame, dup_resources. cancel. }
  destruct (strdup_call_realizes_contract jm p sh word text err ids _ reply _ Read Heap Frame ltac:(eassumption))
    as (after & e & Dry & Duplicated & NewHeap & Post).
  exists after, e. split; [exact Duplicated | split; [exact NewHeap | split; [|now rewrite Dry]]].
  eapply WritevMemory.use_derives; [|exact Post]. unfold dup_resources. cancel.
Qed.
