From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Globalenvs Maps Memdata.
From SemFlow Require Import ConfigClight ConfigOwned ConfigHeap ConfigHeapCalls ConfigReadStart
  ConfigReadFields ConfigReadFree ProcessCore ProcessDiagnostics ProcessInput.
From SemFlow Require ClightLocal ConfigWords ScalarArray WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition field_loop_body index dst :=
  match field_cleanup index dst with Sloop body _ => body | _ => Sskip end.
Definition field_loop_cont index dst k := Clight.Kloop1 (field_loop_body index dst) Sskip k.
Definition field_release_temps index dst (p : val) i te :=
  PTree.set dst p (PTree.set _count (size_word i) (PTree.set index (size_word i) te)).
Definition field_release_cont code ve te index dst p i k :=
  Clight.Kcall None code ve (field_release_temps index dst p i te) (field_loop_cont index dst k).
Definition field_count_guard := Ebinop Cop.One (Etempvar _count tulong) (Econst_int Int.zero tint) tint.

Local Lemma field_count_eval (ge : Clight.genv) ve te m n :
  0 <= n <= 6 -> PTree.get _count te = Some (size_word n) ->
  Clight.eval_expr ge ve te m field_count_guard (Val.of_bool (negb (Z.eqb n 0))).
Proof.
  intros Range Count. unfold field_count_guard.
  eapply eval_Ebinop with (v1 := size_word n) (v2 := Vint Int.zero).
  - now apply eval_Etempvar.
  - constructor.
  - change (Some (Val.of_bool (negb (Int64.eq (Int64.repr n) Int64.zero))) =
      Some (Val.of_bool (negb (Z.eqb n 0)))).
    unfold Int64.eq. rewrite (Int64.unsigned_repr n) by rep_lia.
    change (Int64.unsigned Int64.zero) with 0.
    destruct (zeq n 0) as [-> | Different]; [reflexivity |].
    now rewrite (proj2 (Z.eqb_neq n 0) Different).
Qed.

Theorem reader_field_loop_exits (ge : Clight.genv) code ve te k m index dst :
  PTree.get _count te = Some (size_word 0) ->
  ordinary_steps ge (Clight.State code (field_cleanup index dst) k ve te m) (Clight.State code Sskip k ve te m).
Proof.
  intro Count. unfold field_cleanup, Swhile.
  eapply next; [apply ClightLocal.step_loop |].
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero) |].
  - change (Clight.eval_expr ge ve te m field_count_guard (Val.of_bool (negb (Z.eqb 0 0)))).
    apply field_count_eval; [lia | exact Count].
  - reflexivity.
  - eapply next; [apply ClightLocal.step_break_seq |].
    eapply next; [apply ClightLocal.step_break_loop1 | apply done].
Qed.

Theorem reader_field_reaches_free (ge : Clight.genv) code ve te k m index dst b fn i a :
  index <> _count -> 0 <= i < 6 -> PTree.get _count te = Some (size_word (i + 1)) ->
  PTree.get _fields ve = Some (b, field_array) -> Mem.load Mptr m b (8 * i) = Some (id_pointer a) ->
  PTree.get _free ve = None -> Genv.find_symbol ge _free = Some fn ->
  Genv.find_funct_ptr ge fn = Some free_external ->
  ordinary_steps ge (Clight.State code (field_cleanup index dst) k ve te m)
    (free_request (id_pointer a) (field_release_cont code ve te index dst (id_pointer a) i k) m).
Proof.
  intros IndexTemp Index Count Fields Load Shadow Symbol Function. unfold field_cleanup, Swhile.
  eapply next; [apply ClightLocal.step_loop |].
  eapply next; [apply ClightLocal.step_seq |].
  eapply next; [eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one) |].
  - pose proof (field_count_eval ge ve te m (i + 1) ltac:(lia) Count) as Tested.
    replace (Z.eqb (i + 1) 0) with false in Tested by (symmetry; apply Z.eqb_neq; lia). exact Tested.
  - reflexivity.
  - eapply next; [apply ClightLocal.step_skip_seq |].
    do 2 (eapply next; [apply ClightLocal.step_seq |]).
    eapply next.
    { apply ClightLocal.step_set. eapply eval_Ecast with (v1 := size_word i); [|reflexivity].
      eapply eval_Ebinop with (v1 := size_word (i + 1)) (v2 := Vint Int.one).
      - now apply eval_Etempvar.
      - constructor.
      - change (Some (Vlong (Int64.sub (Int64.repr (i + 1)) (Int64.repr 1))) = Some (size_word i)).
        unfold size_word. rewrite sub64_repr. now replace (i + 1 - 1) with i by lia. }
    eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [apply ClightLocal.step_set, eval_Etempvar, PTree.gss |].
    eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [apply ClightLocal.step_seq |].
    eapply next.
    { apply ClightLocal.step_set with (v := id_pointer a).
      eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr (8 * i)) (bf := Full).
      - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b Ptrofs.zero) (v2 := size_word i).
        + eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
            [now apply eval_Evar_local | now apply deref_loc_reference].
        + apply eval_Etempvar. rewrite PTree.gso by exact IndexTemp. apply PTree.gss.
        + change (Some (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.mul (Ptrofs.repr 8)
            (Ptrofs.of_int64 (Int64.repr i))))) = Some (Vptr b (Ptrofs.repr (8 * i)))).
          unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by rep_lia.
          now rewrite ptrofs_mul_repr, Ptrofs.add_zero_l.
      - eapply deref_loc_value; [reflexivity |].
        change (Mem.load Mptr m b (Ptrofs.unsigned (Ptrofs.repr (8 * i))) = Some (id_pointer a)).
        rewrite Ptrofs.unsigned_repr by rep_lia. exact Load. }
    eapply next; [apply ClightLocal.step_skip_seq |].
    eapply next; [|apply done].
    unfold free_request, field_release_cont, free_external, field_release_temps, field_loop_cont, field_loop_body.
    eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
    + eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
        [now apply eval_Evar_global | now apply deref_loc_reference].
    + eapply eval_Econs with (v1 := id_pointer a).
      * apply eval_Etempvar, PTree.gss.
      * destruct a; reflexivity.
      * constructor.
    + exact Function.
Qed.

Definition field_release_frame b all slots pending left right R :=
  (data_at Tsh field_array (field_slots all slots) (Vptr b Ptrofs.zero) *
   owned pending * heap_ids ((left ++ pending) ++ right) * R)%logic.

Local Lemma field_release_recovers_pointer jm b pending a released slots left right R :
  Zlength (field_slots (pending ++ a :: released) slots) = 6 ->
  field_release_frame b (pending ++ a :: released) slots (pending ++ [a]) left right R (m_phi jm) ->
  Mem.load Mptr (m_dry jm) b (8 * Zlength pending) = Some (id_pointer a).
Proof.
  intros Extent Own. set (xs := field_slots (pending ++ a :: released) slots).
  assert (Index : 0 <= Zlength pending < 6).
  { unfold field_slots in Extent. rewrite Zlength_app, Zlength_map, Zlength_app, Zlength_cons in Extent.
    pose proof (Zlength_nonneg pending). pose proof (Zlength_nonneg released).
    pose proof (Zlength_nonneg slots). lia. }
  assert (Value : Znth (Zlength pending) xs = id_pointer a).
  { unfold xs, field_slots. rewrite map_app, <- app_assoc. cbn [map].
    rewrite Znth_app2 by (rewrite Zlength_map; lia). now rewrite Zlength_map, Z.sub_diag. }
  assert (Array : (data_at Tsh (tarray uchar_ptr 6) xs (Vptr b Ptrofs.zero) * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold field_release_frame, xs. cancel. }
  change (8 * Zlength pending) with (Ptrofs.unsigned Ptrofs.zero + sizeof uchar_ptr * Zlength pending).
  apply (ScalarArray.load_owned_array_cell jm uchar_ptr Mptr 6 xs b Ptrofs.zero (Zlength pending)
    (id_pointer a) VST.msl.seplog.TT);
    try reflexivity; try assumption.
  - split; [reflexivity | exact I].
  - change (JMeq (id_pointer a) (Znth (Zlength pending) xs)). rewrite Value. apply JMeq_refl.
  - destruct a; discriminate.
Qed.

Lemma release_tail_field jm b pending a released slots left right R k :
  0 < id_size a -> heap_matches ((left ++ (pending ++ [a])) ++ right) jm ->
  field_release_frame b (pending ++ a :: released) slots (pending ++ [a]) left right R (m_phi jm) ->
  exists after,
    free_call ((left ++ (pending ++ [a])) ++ right) (free_request (id_pointer a) k (m_dry jm))
      ((left ++ pending) ++ right) (Clight.Returnstate Vundef k (m_dry after)) /\
    heap_matches ((left ++ pending) ++ right) after /\
    field_release_frame b (pending ++ a :: released) slots pending left right R (m_phi after).
Proof.
  intros Positive Heap Own. unfold field_release_frame in Own |- *.
  replace ((left ++ (pending ++ [a])) ++ right) with ((left ++ pending) ++ a :: right) in Heap, Own |- *
    by (rewrite <- !app_assoc; reflexivity).
  rewrite owned_append in Own. change (owned [a]) with (allocation_at a * emp)%logic in Own.
  set (Frame := (data_at Tsh field_array (field_slots (pending ++ a :: released) slots) (Vptr b Ptrofs.zero) *
    owned pending * R)%logic).
  assert (Owned : (optional_allocation (Some a) * (heap_ids ((left ++ pending) ++ a :: right) * Frame))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. cbn [optional_allocation]. unfold Frame. cancel. }
  destruct (reader_free_realizes_contract jm (Some a) (left ++ pending) right Frame k Positive Heap Owned)
    as (m' & after & Release & Dry & NewHeap & Post).
  exists after. rewrite Dry. split; [exact Release |]. split; [exact NewHeap |].
  unfold Frame in Post. eapply WritevMemory.use_derives; [|exact Post]. cancel.
Qed.

Lemma reader_field_owned_prefix (ge : Clight.genv) code ve te k jm index dst b fn pending a released slots left right R :
  index <> _count -> PTree.get _count te = Some (size_word (Zlength pending + 1)) ->
  PTree.get _fields ve = Some (b, field_array) -> PTree.get _free ve = None ->
  Genv.find_symbol ge _free = Some fn -> Genv.find_funct_ptr ge fn = Some free_external ->
  Zlength (field_slots (pending ++ a :: released) slots) = 6 ->
  field_release_frame b (pending ++ a :: released) slots (pending ++ [a]) left right R (m_phi jm) ->
  ordinary_steps ge (Clight.State code (field_cleanup index dst) k ve te (m_dry jm))
    (free_request (id_pointer a) (field_release_cont code ve te index dst (id_pointer a) (Zlength pending) k) (m_dry jm)).
Proof.
  intros IndexTemp Count Fields Shadow Symbol Function Extent Own.
  pose proof (field_release_recovers_pointer _ _ _ _ _ _ _ _ _ Extent Own) as Load.
  assert (Range : 0 <= Zlength pending < 6).
  { unfold field_slots in Extent. rewrite Zlength_app, Zlength_map, Zlength_app, Zlength_cons in Extent.
    pose proof (Zlength_nonneg pending). pose proof (Zlength_nonneg released).
    pose proof (Zlength_nonneg slots). lia. }
  eapply reader_field_reaches_free; eassumption.
Qed.

Lemma reader_field_resumes_after_free ge code ve te k m index dst ptr i :
  ordinary_steps ge
    (Clight.Returnstate Vundef (field_release_cont code ve te index dst ptr i k) m)
    (Clight.State code (field_cleanup index dst) k ve (field_release_temps index dst ptr i te) m).
Proof.
  unfold field_release_cont, field_loop_cont, field_loop_body, field_cleanup, Swhile.
  eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_or_continue_loop1; now left |].
  eapply next; [apply ClightLocal.step_skip_loop2 | apply done].
Qed.

(* One iteration of either generated field cleanup loop. The remaining
   field pointers and unrelated allocations are kept in the same frame. *)
Theorem reader_field_release_scheduled (ge : Clight.genv) code ve te k w log pid p f state jm index dst b fn
    pending a released slots left right R :
  let before := (left ++ (pending ++ [a])) ++ right in
  let rest := (left ++ pending) ++ right in
  let event := InputMemory pid (ReleaseReaderAllocation before rest) in
  let i := Zlength pending in
  let loop := field_cleanup index dst in
  mapping w = None -> index <> _count ->
  PTree.get _count te = Some (size_word (i + 1)) ->
  PTree.get _fields ve = Some (b, field_array) ->
  PTree.get _free ve = None -> Genv.find_symbol ge _free = Some fn ->
  Genv.find_funct_ptr ge fn = Some free_external ->
  0 < id_size a -> Zlength (field_slots (pending ++ a :: released) slots) = 6 ->
  heap_matches before jm ->
  field_release_frame b (pending ++ a :: released) slots (pending ++ [a]) left right R (m_phi jm) ->
  exists after,
    input_path ge pid (replace_input_life w log pid p f state before (Clight.State code loop k ve te (m_dry jm))) [event]
      (replace_input_life w log pid p f state rest
        (Clight.State code loop k ve (field_release_temps index dst (id_pointer a) i te) (m_dry after))) /\
    heap_matches rest after /\
    field_release_frame b (pending ++ a :: released) slots pending left right R (m_phi after).
Proof.
  cbn zeta. intros Map IndexTemp Count Fields Shadow Symbol Function Positive Extent Heap Own.
  set (kont := field_release_cont code ve te index dst (id_pointer a) (Zlength pending) k).
  destruct (release_tail_field jm b pending a released slots left right R kont Positive Heap Own)
    as (after & Call & HeapAfter & Frame).
  exists after. split; [|auto].
  set (pending_call := free_request (id_pointer a) kont (m_dry jm)).
  set (returned := Clight.Returnstate Vundef kont (m_dry after)).
  eapply InputEmit with (pending := replace_input_life w log pid p f state ((left ++ (pending ++ [a])) ++ right) pending_call)
    (resumed := replace_input_life w log pid p f state ((left ++ pending) ++ right) returned).
  - apply input_c_steps_replace; [exact Map |]. unfold pending_call, kont.
    eapply reader_field_owned_prefix; eassumption.
  - apply input_memory_call_schedule; [exact Map | exact Call | now split].
  - apply InputSilent. apply input_c_steps_replace; [exact Map |].
    apply reader_field_resumes_after_free.
Qed.

(* Peel the last live field at each call while preserving the original
   slot array. Each inner iteration reduces the pending list by one. *)
Theorem reader_fields_release_scheduled (ge : Clight.genv) code ve k w log pid p f state index dst b fn
    pending released slots left right R te jm :
  mapping w = None -> index <> _count -> dst <> _count ->
  PTree.get _fields ve = Some (b, field_array) ->
  PTree.get _free ve = None -> Genv.find_symbol ge _free = Some fn ->
  Genv.find_funct_ptr ge fn = Some free_external ->
  Zlength (field_slots (pending ++ released) slots) = 6 ->
  Forall (fun a => 0 < id_size a) pending ->
  PTree.get _count te = Some (size_word (Zlength pending)) ->
  heap_matches ((left ++ pending) ++ right) jm ->
  field_release_frame b (pending ++ released) slots pending left right R (m_phi jm) ->
  exists events after te',
    input_path ge pid
      (replace_input_life w log pid p f state ((left ++ pending) ++ right) (Clight.State code (field_cleanup index dst) k ve te (m_dry jm))) events
      (replace_input_life w log pid p f state (left ++ right) (Clight.State code Sskip k ve te' (m_dry after))) /\
    PTree.get _count te' = Some (size_word 0) /\
    (forall id, id <> _count -> id <> index -> id <> dst -> PTree.get id te' = PTree.get id te) /\
    heap_matches (left ++ right) after /\
    field_release_frame b (pending ++ released) slots [] left right R (m_phi after).
Proof.
  intros Map IndexTemp DstTemp Fields Shadow Symbol Function. revert released te jm.
  induction pending as [|a pending IH] using rev_ind; intros released te jm Extent Positive Count Heap Owned.
  - exists [], jm, te. split.
    + rewrite app_nil_r. apply InputSilent. apply input_c_steps_replace; [exact Map |].
      apply reader_field_loop_exits. exact Count.
    + rewrite app_nil_r in Heap. split; [exact Count |].
      split; [intros; reflexivity |]. split; [exact Heap | exact Owned].
  - replace ((pending ++ [a]) ++ released) with (pending ++ a :: released) in Extent, Owned |- *
      by (rewrite <- app_assoc; reflexivity).
    rewrite Zlength_app in Count. change (Zlength [a]) with 1 in Count.
    apply Forall_app in Positive as [Smaller Tail]. inversion Tail as [|a' rest Size Empty]; subst.
    destruct (reader_field_release_scheduled ge code ve te k w log pid p f state jm index dst b fn
      pending a released slots left right R Map IndexTemp Count Fields Shadow Symbol Function Size Extent Heap Owned)
      as (after & Iteration & NextHeap & NextFrame).
    set (next_te := field_release_temps index dst (id_pointer a) (Zlength pending) te).
    assert (NextCount : PTree.get _count next_te = Some (size_word (Zlength pending))).
    { unfold next_te, field_release_temps. rewrite PTree.gso by congruence. apply PTree.gss. }
    destruct (IH (a :: released) next_te after Extent Smaller NextCount NextHeap NextFrame)
      as (events & finished & end_te & Steps & EndCount & Kept & EndHeap & EndFrame).
    eexists (_ :: events), finished, end_te. split.
    + eapply (input_path_append ge pid _ _ _ [_] events); [exact Iteration | exact Steps].
    + split; [exact EndCount |]. split.
      * intros id DifferentCount DifferentIndex DifferentDst.
        rewrite Kept by assumption. unfold next_te, field_release_temps. now rewrite !PTree.gso by assumption.
      * auto.
Qed.
