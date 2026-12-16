From Coq Require Import Lia List Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Globalenvs Maps.
From SemFlow Require Import ConfigClight ConfigCompareMemory ConfigId ConfigNumber ConfigOwned ConfigReadStart
  ConfigReadEndStep ConfigReadTokenControl ConfigRecordDispatchStep ConfigRecordNumberStep ConfigSpanMemory MainReadParser ProcessCore ProductionExecution
  ProductionReaderDelay ProductionReaderEntry ProductionReaderSpan ProductionReaderTaskControl ProductionReaderTaskNumbers.
From SemFlow Require ClightLocal ClightStackInit ConfigLibc ConfigTask ConfigWords IdNormalization ProcessInput ProgramLink
  ProductionDiagnostics ScalarArray ScalarStore WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition linked_normalize_id := ProgramLink.rename_func config_global f_normalize_task_id.
Definition normalize_symbol := config_global _normalize_task_id.
Definition normalize_entry p k m := Clight.Callstate (Ctypes.Internal linked_normalize_id) [p] k m.
Definition task_normalize_call := Ssequence (Sset _t'16 (record_field_expr 1))
  (Scall (Some _t'5) (Evar normalize_symbol (Tfunction [uchar_ptr] uchar_ptr cc_default)) [Etempvar _t'16 uchar_ptr]).
Definition task_id_guard_tail := match task_id_tail with Ssequence _ tail => tail | _ => Sskip end.
Definition task_normalize_assign := Sset _id (Etempvar _t'5 uchar_ptr).
Definition task_normalize_k ve te k := Clight.Kcall (Some _t'5) linked_task ve te
  (Clight.Kseq task_normalize_assign (Clight.Kseq task_id_guard_tail k)).

Theorem task_normalize_generated : task_id_tail = Ssequence (Ssequence task_normalize_call task_normalize_assign) task_id_guard_tail.
Proof. reflexivity. Qed.

Local Lemma linked_normalize_site : match ProgramLink.linked with Some p =>
  PTree.get normalize_symbol (prog_defmap p) = Some (Gfun (Ctypes.Internal linked_normalize_id)) | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Theorem task_requests_normalize program ve te k m fb p :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> PTree.get normalize_symbol ve = None -> isptr p ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> Mem.load Mptr m fb 8 = Some p ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_task task_id_tail k ve te m)
    (normalize_entry p (task_normalize_k ve (PTree.set _t'16 p te) k) m).
Proof.
  cbn zeta. intros Linked Shadow Ptr Fields Load. set (ge := Clight.globalenv program) in *.
  pose proof linked_normalize_site as Site. rewrite Linked in Site.
  destruct (defmap_callable _ _ _ Site) as (b & Symbol & Found). fold ge in Symbol, Found.
  rewrite task_normalize_generated. unfold task_normalize_call, task_normalize_k, normalize_entry.
  do 3 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := p) |].
  { eapply (ConfigRecordNumberStep.eval_record_field ge ve te m fb 1 p); [lia | exact Fields | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := p); [apply eval_Etempvar, PTree.gss | | constructor].
    destruct p; try contradiction; reflexivity.
  - exact Found.
Qed.

Definition id_null := Ecast (Econst_int Int.zero tint) (tptr tvoid).
Definition id_bad := Sreturn (Some id_null).
Definition id_good := Sreturn (Some (Etempvar _id uchar_ptr)).
Definition id_add ty index := Ebinop Cop.Oadd (Etempvar _id uchar_ptr) index (tptr ty).
Definition id_add_long index := id_add tuchar (Etempvar index tulong).
Definition id_read addr := Ederef addr tuchar.
Definition id_first := id_read (Etempvar _id uchar_ptr).
Definition id_test op temp byte yes := Sifthenelse
  (Ebinop op (Etempvar temp tuchar) (Econst_int (Int.repr byte) tint) tint) yes Sskip.
Definition id_span_call result label len := Scall (Some result)
  (Evar _strspn (Tfunction [uchar_ptr; uchar_ptr] tulong cc_default))
  [Etempvar _id uchar_ptr; Evar (config_global label) (tarray tuchar len)].
Definition id_plus := Ssequence (Sset _t'5 id_first) (id_test Cop.Oeq _t'5 43
  (Sset _id (id_add tuchar (Econst_int Int.one tint)))).
Definition id_skip_zeroes := Ssequence (id_span_call _t'1 ___stringlit_1 2) (Sset _id (id_add_long _t'1)).
Definition id_check_empty := Ssequence (Sset _t'4 id_first) (id_test Cop.Oeq _t'4 0 id_bad).
Definition id_digits := Ssequence (id_span_call _t'2 ___stringlit_2 11)
  (Ssequence (Sset _t'3 (id_read (id_add_long _t'2))) (id_test Cop.One _t'3 0 id_bad)).
Definition id_check_digits := Ssequence id_digits id_good.
Definition id_with_suffix := Ssequence id_check_empty id_check_digits.
Definition id_after_plus := Ssequence id_skip_zeroes id_with_suffix.

Theorem normalize_id_generated : fn_body linked_normalize_id = Ssequence id_plus id_after_plus.
Proof. reflexivity. Qed.

Definition normalize_temps p := PTree.set _id p (Clight.create_undef_temps (fn_temps linked_normalize_id)).
Definition id_state stmt k te m := Clight.State linked_normalize_id stmt k Clight.empty_env te m.

Local Lemma normalize_enters_plus ge p k m :
  ClightStackInit.ordinary_steps ge (normalize_entry p k m)
    (id_state id_plus (Clight.Kseq id_after_plus k) (normalize_temps p) m).
Proof.
  eapply next; [apply ClightLocal.step_internal_function |].
  - constructor.
    + apply list_norepet_nil.
    + repeat constructor; cbn; intuition.
    + vm_compute. intros x y [InParam | []] Member Same; subst x; subst y.
      repeat (destruct Member as [Member | Member]; [discriminate |]); contradiction.
    + apply alloc_variables_nil.
    + reflexivity.
  - rewrite normalize_id_generated. eapply next; [apply ClightLocal.step_seq | apply done].
Qed.

(* The VST text slice lemma exposes precisely one byte, including the
   terminating NUL. The existing scalar load bridge reads that byte. *)
Theorem normalize_reads_owned_text jm xs p i R :
  0 <= i <= Zlength xs -> (text_at Tsh xs p * R)%logic (m_phi jm) ->
  Mem.loadv Mint8unsigned (m_dry jm) (offset_val i p) = Some (Vubyte (byte_at_end (token_bytes xs) i)).
Proof.
  intros Index Owned.
  pose proof (WritevMemory.from_frame jm _ _ R (text_fit Tsh xs p) Owned) as (a & rest & _ & Fit & _).
  rewrite (text_cut Tsh xs p i ltac:(lia) Fit) in Owned. cbv zeta in Owned.
  eapply (ScalarStore.load_owned_scalar jm tuchar Mint8unsigned _ _ VST.msl.seplog.TT
    (Vubyte (byte_at_end (token_bytes xs) i))); try reflexivity; try discriminate.
  - apply JMeq_refl.
  - eapply WritevMemory.use_derives; [|exact Owned]. normalize. cancel.
Qed.

Local Lemma id_read_value ge te m addr b ofs v :
  Clight.eval_expr ge Clight.empty_env te m addr (Vptr b ofs) ->
  Mem.loadv Mint8unsigned m (Vptr b ofs) = Some v ->
  Clight.eval_expr ge Clight.empty_env te m (id_read addr) v.
Proof.
  intros At Load. unfold id_read. eapply eval_Elvalue with (loc := b) (ofs := ofs) (bf := Full).
  - now apply eval_Ederef.
  - eapply deref_loc_value with (chunk := Mint8unsigned); [reflexivity | exact Load].
Qed.

Definition id_zero_k k := Clight.Kseq (Sset _id (id_add_long _t'1)) (Clight.Kseq id_with_suffix k).
Definition after_plus_temps p xs te :=
  let t := PTree.set _t'5 (Vubyte (byte_at_end (token_bytes xs) 0)) te in
  if has_plus xs then PTree.set _id (offset_val 1 p) t else t.

Local Lemma normalize_checks_plus ge p xs k m :
  isptr p -> Mem.loadv Mint8unsigned m p = Some (Vubyte (byte_at_end (token_bytes xs) 0)) ->
  ClightStackInit.ordinary_steps ge (id_state id_plus (Clight.Kseq id_after_plus k) (normalize_temps p) m)
    (id_state (id_span_call _t'1 ___stringlit_1 2) (id_zero_k k) (after_plus_temps p xs (normalize_temps p)) m).
Proof.
  intros Ptr Load. destruct p as [| | | | |b ofs]; try contradiction.
  set (p := Vptr b ofs) in *. set (byte := byte_at_end (token_bytes xs) 0) in *.
  unfold id_plus, id_first, id_state. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := Vubyte byte) |].
  { eapply id_read_value with (b := b) (ofs := ofs); [apply eval_Etempvar, PTree.gss | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. unfold id_test.
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := has_plus xs) (v1 := Val.of_bool (has_plus xs)).
    + eapply eval_Ebinop with (v1 := Vubyte byte) (v2 := Vint (Int.repr 43)); [apply eval_Etempvar, PTree.gss | constructor |].
      change (Some (Val.of_bool (Int.eq (Int.repr (Byte.unsigned byte)) (Int.repr 43))) = Some (Val.of_bool (has_plus xs))).
      unfold Int.eq. rewrite !Int.unsigned_repr by (pose proof (Byte.unsigned_range byte); rep_lia).
      rewrite <- (first_is_plus xs). fold byte. destruct (zeq (Byte.unsigned byte) 43) as [-> | Different]; [reflexivity |].
      apply Z.eqb_neq in Different. now rewrite Different.
    + destruct (has_plus xs); reflexivity.
  - unfold after_plus_temps, id_zero_k.
    destruct (has_plus xs) eqn:Plus.
    + eapply next; [apply ClightLocal.step_set with (v := offset_val 1 p) |].
      { unfold id_add. eapply eval_Ebinop with (v1 := p) (v2 := Vint Int.one).
        - apply eval_Etempvar. rewrite PTree.gso by discriminate. apply PTree.gss.
        - constructor.
        - reflexivity. }
      eapply next; [apply ClightLocal.step_skip_seq |]. unfold id_after_plus, id_skip_zeroes.
      do 2 (eapply next; [apply ClightLocal.step_seq |]). apply done.
    + eapply next; [apply ClightLocal.step_skip_seq |]. unfold id_after_plus, id_skip_zeroes.
      do 2 (eapply next; [apply ClightLocal.step_seq |]). apply done.
Qed.

Definition id_span_k result te k := Clight.Kcall (Some result) linked_normalize_id Clight.empty_env te k.

Local Lemma normalize_requests_span program result label len te k m p b :
  ProgramLink.linked = Some program -> isptr p -> PTree.get _id te = Some p ->
  Genv.find_symbol (Clight.globalenv program) (config_global label) = Some b ->
  ClightStackInit.ordinary_steps (Clight.globalenv program) (id_state (id_span_call result label len) k te m)
    (strspn_request p (Vptr b Ptrofs.zero) (id_span_k result te k) m).
Proof.
  intros Linked Ptr Id Literal. set (ge := Clight.globalenv program) in *.
  pose proof linked_strspn_external as Site. rewrite Linked in Site.
  destruct (defmap_callable _ _ _ Site) as (fn & Symbol & Found). fold ge in Symbol, Found.
  unfold id_state, id_span_call, strspn_request, id_span_k. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero); try reflexivity.
  - eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference].
  - eapply eval_Econs with (v1 := p).
    + now apply eval_Etempvar.
    + destruct p; try contradiction; reflexivity.
    + eapply eval_Econs with (v1 := Vptr b Ptrofs.zero).
      * eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.zero) (bf := Full);
          [now apply eval_Evar_global | now apply deref_loc_reference].
      * reflexivity.
      * constructor.
  - exact Found.
Qed.

Local Lemma eval_id_add_long ge te m reg p n :
  isptr p -> 0 <= n <= Int64.max_unsigned -> PTree.get _id te = Some p -> PTree.get reg te = Some (size_word n) ->
  Clight.eval_expr ge Clight.empty_env te m (id_add_long reg) (offset_val n p).
Proof.
  intros Ptr Range Id Index. unfold id_add_long, id_add.
  eapply eval_Ebinop with (v1 := p) (v2 := size_word n); [now apply eval_Etempvar | now apply eval_Etempvar |].
  pose proof (text_long_index p n Ptr Range) as Add.
  destruct p; try contradiction. cbn [eval_binop force_val sem_binary_operation' sem_binary_operation] in Add |- *.
  now rewrite <- Add.
Qed.

Definition zero_count xs := Z.of_nat (span zero_characters (IdNormalization.id_digits xs)).
Definition plus_pointer xs p := offset_val (Z.of_nat (plus_length xs)) p.
Definition canonical_pointer xs p := offset_val (Z.of_nat (prefix_length xs)) p.

Local Lemma normalize_uses_zero_span ge p xs k m te :
  isptr p -> 0 <= zero_count xs <= Int64.max_unsigned -> PTree.get _id te = Some (plus_pointer xs p) ->
  ClightStackInit.ordinary_steps ge
    (Clight.Returnstate (span_word zero_characters (IdNormalization.id_digits xs)) (id_span_k _t'1 te (id_zero_k k)) m)
    (id_state id_check_empty (Clight.Kseq id_check_digits k)
      (PTree.set _id (canonical_pointer xs p) (PTree.set _t'1 (size_word (zero_count xs)) te)) m).
Proof.
  intros Ptr Bounds Id. unfold id_span_k, id_zero_k, id_state.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_set with (v := canonical_pointer xs p) |].
  { replace (canonical_pointer xs p) with (offset_val (zero_count xs) (plus_pointer xs p)).
    - apply eval_id_add_long; [unfold plus_pointer; now rewrite isptr_offset_val | exact Bounds | | apply PTree.gss].
      cbn [Clight.set_opttemp]. now rewrite PTree.gso by discriminate.
    - unfold canonical_pointer, plus_pointer, zero_count, prefix_length.
      rewrite offset_offset_val by exact Ptr. now rewrite Nat2Z.inj_add. }
  eapply next; [apply ClightLocal.step_skip_seq |]. unfold id_with_suffix. eapply next; [apply ClightLocal.step_seq | apply done].
Qed.

Local Lemma id_uchar_eq ge te m reg b target :
  0 <= target <= Byte.max_unsigned -> PTree.get reg te = Some (Vubyte b) ->
  Clight.eval_expr ge Clight.empty_env te m
    (Ebinop Cop.Oeq (Etempvar reg tuchar) (Econst_int (Int.repr target) tint) tint)
    (Val.of_bool (Int.eq (Int.repr (Byte.unsigned b)) (Int.repr target))).
Proof.
  intros Range Byte. eapply eval_Ebinop with (v1 := Vubyte b) (v2 := Vint (Int.repr target));
    [now apply eval_Etempvar | constructor | reflexivity].
Qed.

Local Lemma normalize_null_return ge k te m :
  ClightStackInit.ordinary_steps ge (id_state id_bad k te m) (Clight.Returnstate nullval (Clight.call_cont k) m).
Proof.
  unfold id_state, id_bad, id_null. eapply next; [|apply done].
  eapply ClightLocal.step_return_1 with (v := nullval); [eapply eval_Ecast; [constructor | reflexivity] | reflexivity | reflexivity].
Qed.

Definition id_digits_k k := Clight.Kseq
  (Ssequence (Sset _t'3 (id_read (id_add_long _t'2))) (id_test Cop.One _t'3 0 id_bad)) (Clight.Kseq id_good k).
Definition after_empty_temps xs te := PTree.set _t'4 (Vubyte (byte_at_end (token_bytes xs) 0)) te.
Definition after_empty_test xs k te m := match xs with
  | [] => Clight.Returnstate nullval (Clight.call_cont k) m
  | _ => id_state (id_span_call _t'2 ___stringlit_2 11) (id_digits_k k) (after_empty_temps xs te) m
  end.

Local Lemma normalize_checks_empty ge p xs k m te :
  isptr p -> PTree.get _id te = Some p -> ~ In Byte.zero (token_bytes xs) ->
  Mem.loadv Mint8unsigned m p = Some (Vubyte (byte_at_end (token_bytes xs) 0)) ->
  ClightStackInit.ordinary_steps ge (id_state id_check_empty (Clight.Kseq id_check_digits k) te m) (after_empty_test xs k te m).
Proof.
  intros Ptr Id NoNul Load. destruct p as [| | | | |b ofs]; try contradiction.
  unfold id_check_empty, id_first, id_state. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := Vubyte (byte_at_end (token_bytes xs) 0)) |].
  { eapply id_read_value; [apply eval_Etempvar; exact Id | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. unfold id_test.
  set (empty := match xs with [] => true | _ => false end).
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := empty) (v1 := Val.of_bool empty).
    + unfold empty. rewrite <- (first_is_zero xs NoNul). apply id_uchar_eq; [compute; intuition discriminate | apply PTree.gss].
    + destruct xs; reflexivity.
  - unfold empty, after_empty_test. destruct xs.
    + exact (normalize_null_return ge (Clight.Kseq id_check_digits k) _ m).
    + eapply next; [apply ClightLocal.step_skip_seq |]. unfold id_check_digits, id_digits, id_digits_k.
      do 2 (eapply next; [apply ClightLocal.step_seq |]). apply done.
Qed.

Definition digit_count xs := Z.of_nat (span decimal_characters xs).

Local Lemma normalize_checks_digits ge p xs k m te :
  isptr p -> PTree.get _id te = Some p -> xs <> [] -> ~ In Byte.zero (token_bytes xs) ->
  0 <= digit_count xs <= Int64.max_unsigned ->
  Mem.loadv Mint8unsigned m (offset_val (digit_count xs) p) = Some (Vubyte (byte_at_end (token_bytes xs) (digit_count xs))) ->
  ClightStackInit.ordinary_steps ge (Clight.Returnstate (span_word decimal_characters xs) (id_span_k _t'2 te (id_digits_k k)) m)
    (Clight.Returnstate (if accepted xs then p else nullval) (Clight.call_cont k) m).
Proof.
  intros Ptr Id Nonempty NoNul Range Load.
  assert (EndByte : Int.eq (Int.repr (Byte.unsigned (byte_at_end (token_bytes xs) (digit_count xs)))) Int.zero = accepted xs).
  { rewrite cut_byte_zero by (try exact NoNul; rewrite token_length, Zlength_correct; unfold digit_count; pose proof (span_le decimal_characters xs); lia).
    rewrite token_length, Zlength_correct. unfold digit_count, accepted.
    destruct xs as [|c tl]; [contradiction |].
    destruct (Nat.eqb_spec (span decimal_characters (c :: tl)) (List.length (c :: tl)));
      [apply Z.eqb_eq | apply Z.eqb_neq]; lia. }
  unfold id_span_k, id_digits_k, id_test. eapply next; [apply ClightLocal.step_returnstate |].
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := Vubyte (byte_at_end (token_bytes xs) (digit_count xs))) |].
  { assert (Eval : Clight.eval_expr ge Clight.empty_env (PTree.set _t'2 (size_word (digit_count xs)) te) m
      (id_add_long _t'2) (offset_val (digit_count xs) p)).
    { apply eval_id_add_long; try assumption; [now rewrite PTree.gso by discriminate | apply PTree.gss]. }
    destruct p; try contradiction. eapply id_read_value; [exact Eval | exact Load]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := negb (accepted xs)) (v1 := Val.of_bool (negb (accepted xs))).
    + rewrite <- EndByte. eapply eval_Ebinop with (v1 := Vubyte (byte_at_end (token_bytes xs) (digit_count xs))) (v2 := Vint Int.zero);
        [apply eval_Etempvar, PTree.gss | constructor | reflexivity].
    + destruct (accepted xs); reflexivity.
  - destruct (accepted xs); [|exact (normalize_null_return ge (Clight.Kseq id_good k) _ m)].
    eapply next; [apply ClightLocal.step_skip_seq |]. unfold id_good. eapply next; [|apply done].
    eapply ClightLocal.step_return_1 with (v := p).
    + apply eval_Etempvar. cbn [Clight.set_opttemp]. now rewrite !PTree.gso by discriminate.
    + destruct p; try contradiction; reflexivity.
    + reflexivity.
Qed.

Definition id_span_event pid := ProcessInput.InputMemory pid ProcessInput.SpanReaderString.

Local Lemma fair_normalize_span points program call run ep opened log ids jm k te p gv result label len xs accept R n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv label -> PTree.get _id te = Some p ->
  compare_resources Tsh Ers p (gv label) (token_bytes xs) (token_bytes accept) R (m_phi jm) ->
  reader_number_current call run ep opened log ids n (id_state (id_span_call result label len) k te (m_dry jm)) ->
  exists j, reader_number_current call run ep opened log ids j
    (Clight.Returnstate (span_word accept xs) (id_span_k result te k) (m_dry jm)) /\
    reader_number_segment run n [id_span_event (root_pid call)] j.
Proof.
  intros Linked Exec Fairly Owner (literal & Symbol & At) Id Owned Current.
  destruct (ConfigCompareMemory.compare_owned_strings _ _ _ _ _ _ _ _ readable_share_top readable_Ers Owned) as (Dry & _).
  assert (Ptr : isptr p) by (destruct p; exact I || exact Dry).
  pose proof (normalize_requests_span program result label len te k (m_dry jm) p literal Linked Ptr Id Symbol) as Steps.
  destruct (ProductionReaderDelay.reader_number_ordinary program _ call run ep opened log ids _ _ n Linked Exec Fairly Steps Current)
    as (entered & (AtSpan & Frame) & Prefix).
  rewrite At in Owned.
  destruct (fair_reader_strspn_reply points program call run ep opened log ids jm _ _ _ Tsh Ers xs accept R entered
    Linked Exec Fairly Owner readable_share_top readable_Ers Owned AtSpan Frame) as (j & Later & End & EndFrame & In & Out & Events).
  exists j. refine (conj (conj End EndFrame) _).
  refine (ProductionReaderDelay.reader_number_append run n entered j [] _ Prefix _).
  exact (conj (Nat.lt_le_incl _ _ Later) (conj In (conj Out Events))).
Qed.

Definition normalize_id_owned xs p gv R := (text_at Tsh xs p * (id_literals gv * R))%logic.
Definition normalize_id_events pid xs := match canonical xs with
  | [] => [id_span_event pid]
  | _ => [id_span_event pid; id_span_event pid]
  end.

Theorem fair_reader_normalize_id points program call run ep opened log ids jm p xs k gv R n :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_1 ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_2 ->
  normalize_id_owned xs p gv R (m_phi jm) ->
  reader_number_current call run ep opened log ids n (normalize_entry p k (m_dry jm)) ->
  exists j, reader_number_current call run ep opened log ids j
    (Clight.Returnstate (answer xs p) (Clight.call_cont k) (m_dry jm)) /\
    reader_number_segment run n (normalize_id_events (root_pid call) xs) j.
Proof.
  intros Linked Exec Fairly Owner ZeroLit DigitLit Own Root. unfold normalize_id_owned in Own.
  set (base := (id_literals gv * R)%logic) in *.
  set (ge := Clight.globalenv program).
  set (span_event := id_span_event (root_pid call)).
  set (move := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  pose proof (WritevMemory.from_frame jm _ _ base (text_fit Tsh xs p) Own) as (o & rest & _ & Fit & _).
  assert (Ptr : isptr p) by exact (proj1 Fit).
  pose proof (ConfigLibc.owned_cstring_load jm Tsh _ _ base readable_share_top Own) as Dry.
  assert (NoNul : ~ In Byte.zero (token_bytes xs)) by (destruct p; try contradiction; exact (proj1 Dry)).
  assert (First : Mem.loadv Mint8unsigned (m_dry jm) p = Some (Vubyte (byte_at_end (token_bytes xs) 0))).
  { pose proof (normalize_reads_owned_text jm xs p 0 base ltac:(pose proof (Zlength_nonneg xs); lia) Own) as Load.
    destruct p; try contradiction. now rewrite offset_val_zero_Vptr in Load. }
  destruct (move _ _ n Linked Exec Fairly (normalize_enters_plus ge p k (m_dry jm)) Root) as (entered & AtPlus & Entered).
  destruct (move _ _ entered Linked Exec Fairly (normalize_checks_plus ge p xs k (m_dry jm) Ptr First) AtPlus)
    as (tested & AtZero & Tested).
  pose proof (ProductionReaderDelay.reader_number_append run n entered tested [] [] Entered Tested) as Before.
  set (q := plus_pointer xs p) in *.
  set (digits := IdNormalization.id_digits xs) in *.
  set (tq := after_plus_temps p xs (normalize_temps p)) in *.
  assert (IdQ : PTree.get _id tq = Some q).
  { unfold tq, after_plus_temps, q, plus_pointer, plus_length, normalize_temps.
    destruct (has_plus xs); [apply PTree.gss |]. rewrite PTree.gso by discriminate. rewrite PTree.gss.
    destruct p; try contradiction. now rewrite offset_val_zero_Vptr. }
  pose proof (text_split_at Tsh xs p (plus_length xs) (plus_length_le xs) Fit NoNul) as SplitPlus.
  rewrite after_plus in SplitPlus. fold digits in SplitPlus. unfold plus_pointer in q. fold q in SplitPlus.
  pose proof Own as WithPlus. rewrite SplitPlus in WithPlus.
  assert (ZeroFrame : compare_resources Tsh Ers q (gv ___stringlit_1) (token_bytes digits) (token_bytes zero_characters) VST.msl.seplog.TT (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact WithPlus]. unfold compare_resources, text_at, base, id_literals.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (ZeroRange : 0 <= zero_count xs <= Int64.max_unsigned).
  { pose proof (ConfigCompareMemory.compare_owned_strings _ _ _ _ _ _ _ _ readable_share_top readable_Ers ZeroFrame) as (Clean & _).
    assert (Q : isptr q) by (unfold q, plus_pointer; now rewrite isptr_offset_val).
    destruct q; try contradiction. destruct Clean as (_ & Size & _).
    unfold ConfigLibc.cstring_size in Size. rewrite token_length, Zlength_correct in Size.
    pose proof (span_le zero_characters digits). unfold zero_count. fold digits. rep_lia. }
  destruct (fair_normalize_span points program call run ep opened log ids jm (id_zero_k k) tq q gv _t'1 ___stringlit_1 2
    digits zero_characters _ tested Linked Exec Fairly Owner ZeroLit IdQ ZeroFrame AtZero) as (zeroed & AtZeroReply & Zeroed).
  pose proof (ProductionReaderDelay.reader_number_append run n tested zeroed [] [span_event] Before Zeroed) as ThroughZeroes.
  set (r := canonical_pointer xs p) in *.
  set (suffix := canonical xs) in *.
  set (tr := PTree.set _id r (PTree.set _t'1 (size_word (zero_count xs)) tq)).
  destruct (move _ _ zeroed Linked Exec Fairly (normalize_uses_zero_span ge p xs k (m_dry jm) tq Ptr ZeroRange IdQ) AtZeroReply)
    as (checked & AtEmpty & Checked).
  change (reader_number_current call run ep opened log ids checked (id_state id_check_empty (Clight.Kseq id_check_digits k) tr (m_dry jm))) in AtEmpty.
  pose proof (ProductionReaderDelay.reader_number_append run n zeroed checked [span_event] [] ThroughZeroes Checked) as ToEmpty.
  pose proof (text_split_at Tsh xs p (prefix_length xs) (prefix_length_le xs) Fit NoNul) as SplitCanon.
  rewrite id_cut in SplitCanon. fold suffix in SplitCanon. unfold canonical_pointer in r. fold r in SplitCanon.
  pose proof Own as WithCanon. rewrite SplitCanon in WithCanon.
  assert (CanonText : (text_at Tsh suffix r * VST.msl.seplog.TT)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact WithCanon]. cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  pose proof (ConfigLibc.owned_cstring_load jm Tsh _ _ _ readable_share_top CanonText) as CanonDry.
  assert (CanonPtr : isptr r) by (destruct r; exact I || exact CanonDry).
  assert (CanonNoNul : ~ In Byte.zero (token_bytes suffix)) by (destruct r; try contradiction; exact (proj1 CanonDry)).
  assert (CanonFirst : Mem.loadv Mint8unsigned (m_dry jm) r = Some (Vubyte (byte_at_end (token_bytes suffix) 0))).
  { pose proof (normalize_reads_owned_text jm suffix r 0 _ ltac:(pose proof (Zlength_nonneg suffix); lia) CanonText) as Load.
    destruct r; try contradiction. now rewrite offset_val_zero_Vptr in Load. }
  destruct (move _ _ checked Linked Exec Fairly (normalize_checks_empty ge r suffix k (m_dry jm) tr CanonPtr (PTree.gss _ _ _) CanonNoNul CanonFirst) AtEmpty)
    as (tested_empty & AfterEmpty & EmptyTest).
  pose proof (ProductionReaderDelay.reader_number_append run n checked tested_empty [span_event] [] ToEmpty EmptyTest) as ToDigits.
  unfold answer, normalize_id_events. fold suffix r. destruct suffix as [|c tl].
  - exists tested_empty. exact (conj AfterEmpty ToDigits).
  - set (suffix := c :: tl) in *.
    assert (DigitsFrame : compare_resources Tsh Ers r (gv ___stringlit_2) (token_bytes suffix) (token_bytes decimal_characters) VST.msl.seplog.TT (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact WithCanon]. unfold compare_resources, text_at, base, id_literals.
      cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
    set (td := after_empty_temps suffix tr) in *.
    assert (IdD : PTree.get _id td = Some r) by (unfold td, after_empty_temps; rewrite PTree.gso by discriminate; apply PTree.gss).
    destruct (fair_normalize_span points program call run ep opened log ids jm (id_digits_k k) td r gv _t'2 ___stringlit_2 11
      suffix decimal_characters _ tested_empty Linked Exec Fairly Owner DigitLit IdD DigitsFrame AfterEmpty) as (parsed & AtDigits & Parsed).
    pose proof (span_le decimal_characters suffix) as Bounded.
    assert (Within : 0 <= digit_count suffix <= Zlength suffix) by (unfold digit_count; rewrite Zlength_correct; lia).
    assert (Fits : 0 <= digit_count suffix <= Int64.max_unsigned).
    { destruct r; try contradiction. destruct CanonDry as (_ & Size & _).
      unfold ConfigLibc.cstring_size in Size. rewrite token_length in Size. rep_lia. }
    pose proof (normalize_reads_owned_text jm suffix r (digit_count suffix) _ Within CanonText) as Load.
    destruct (move _ _ parsed Linked Exec Fairly (normalize_checks_digits ge r suffix k (m_dry jm) td CanonPtr IdD
      ltac:(discriminate) CanonNoNul Fits Load) AtDigits) as (j & End & Finish).
    exists j. refine (conj End _).
    refine (ProductionReaderDelay.reader_number_append run n tested_empty j [span_event] [span_event] ToDigits _).
    exact (ProductionReaderDelay.reader_number_append run tested_empty parsed j [span_event] [] Parsed Finish).
Qed.

Definition task_id_guard := Sifthenelse
  (Ebinop Cop.Oeq (Etempvar _id uchar_ptr) id_null tint) (task_diagnostic ConfigTask.BadId 43) Sskip.
Definition task_search := match task_id_guard_tail with Ssequence _ tail => tail | _ => Sskip end.
Definition task_id_temps te (p normalized : val) :=
  PTree.set _id normalized (PTree.set _t'5 normalized (PTree.set _t'16 p te)).
Definition task_id_exit k ve te m (ok : bool) :=
  if ok then Clight.State linked_task task_search k ve te m
  else Clight.State linked_task (task_diagnostic ConfigTask.BadId 43) (Clight.Kseq task_search k) ve te m.

Theorem task_id_guard_generated : task_id_guard_tail = Ssequence task_id_guard task_search.
Proof. reflexivity. Qed.

Local Lemma task_checks_normalized_id ge ve te k m p normalized ok :
  pointer_test m normalized ok ->
  ClightStackInit.ordinary_steps ge (Clight.Returnstate normalized (task_normalize_k ve (PTree.set _t'16 p te) k) m)
    (task_id_exit k ve (task_id_temps te p normalized) m ok).
Proof.
  intro Test. unfold task_normalize_k, task_normalize_assign, task_id_temps.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next; [apply ClightLocal.step_set with (v := normalized); apply eval_Etempvar, PTree.gss |].
  eapply next; [apply ClightLocal.step_skip_seq |]. rewrite task_id_guard_generated.
  eapply next; [apply ClightLocal.step_seq |]. unfold task_id_guard, id_null.
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := negb ok) (v1 := Val.of_bool (negb ok)).
    + eapply eval_Ebinop with (v1 := normalized) (v2 := nullval).
      * apply eval_Etempvar, PTree.gss.
      * eapply eval_Ecast; [constructor | reflexivity].
      * destruct Test as [[-> ->] | (b & ofs & -> & -> & Valid)]; [reflexivity |].
        change (option_map Val.of_bool (if Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs)
          then Some false else None) = Some Vfalse). now rewrite Valid.
    + destruct ok; reflexivity.
  - destruct ok; [eapply next; [apply ClightLocal.step_skip_seq | apply done] | apply done].
Qed.

Theorem normalized_id_exposes_suffix jm xs p R :
  (text_at Tsh xs p * R)%logic (m_phi jm) ->
  text_at Tsh xs p =
  (raw_prefix Tsh (firstn (prefix_length xs) xs) p * text_at Tsh (canonical xs) (canonical_pointer xs p))%logic.
Proof.
  intro Own.
  pose proof (WritevMemory.from_frame jm _ _ R (text_fit Tsh xs p) Own) as (a & rest & _ & Fit & _).
  pose proof (ConfigLibc.owned_cstring_load jm Tsh _ _ R readable_share_top Own) as Dry.
  assert (NoNul : ~ In Byte.zero (token_bytes xs)) by (destruct p; try contradiction; exact (proj1 Dry)).
  pose proof (text_split_at Tsh xs p (prefix_length xs) (prefix_length_le xs) Fit NoNul) as Split.
  now rewrite id_cut in Split.
Qed.

(* Preserve the ID string and all caller resources through the normalization
   call. The branch after that call observes its actual null/non-null result. *)
Theorem fair_reader_task_id points program call run ep opened log ids jm k ve te fb keyword id typ p v gv R n :
  let ptr := ConfigTask.address id in
  let xs := ConfigTask.chars id in
  let valid := accepted (canonical xs) in
  let frame := (ConfigTask.task_fields_at Tsh (Vptr fb Ptrofs.zero) keyword id typ p v * (id_literals gv * R))%logic in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_1 ->
  return_address_matches (Clight.globalenv program) gv ___stringlit_2 ->
  PTree.get normalize_symbol ve = None -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  (text_at Tsh xs ptr * frame)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_task task_id_tail k ve te (m_dry jm)) ->
  exists j, reader_number_current call run ep opened log ids j
    (task_id_exit k ve (task_id_temps te ptr (answer xs ptr)) (m_dry jm) valid) /\
    reader_number_segment run n (normalize_id_events (root_pid call) xs) j /\
    (valid = true <-> ConfigTask.positive id).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner ZeroLit DigitLit Shadow Fields Own Root.
  set (ptr := ConfigTask.address id) in *. set (xs := ConfigTask.chars id) in *.
  set (frame := (ConfigTask.task_fields_at Tsh (Vptr fb Ptrofs.zero) keyword id typ p v * (id_literals gv * R))%logic) in *.
  pose proof (WritevMemory.from_frame jm _ _ frame (text_fit Tsh xs ptr) Own) as (a & rest & _ & Fit & _).
  assert (Ptr : isptr ptr) by exact (proj1 Fit).
  assert (Load : Mem.load Mptr (m_dry jm) fb 8 = Some ptr).
  { change 8 with (Ptrofs.unsigned Ptrofs.zero + sizeof uchar_ptr * 1).
    eapply (ScalarArray.load_owned_array_cell jm uchar_ptr Mptr 5
      [ConfigTask.address keyword; ConfigTask.address id; ConfigTask.address typ; ConfigTask.address p; ConfigTask.address v]
      fb Ptrofs.zero 1 ptr VST.msl.seplog.TT); try reflexivity.
    - split; [reflexivity | exact I].
    - lia.
    - apply JMeq_refl.
    - destruct ptr; try contradiction; discriminate.
    - eapply WritevMemory.use_derives; [|exact Own]. unfold frame, ConfigTask.task_fields_at.
      cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  set (kont := task_normalize_k ve (PTree.set _t'16 ptr te) k).
  set (move := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  destruct (move _ _ n Linked Exec Fairly (task_requests_normalize program ve te k (m_dry jm) fb ptr Linked Shadow Ptr Fields Load) Root)
    as (entered & AtNormalize & Entered).
  assert (Norm : normalize_id_owned xs ptr gv VST.msl.seplog.TT (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold normalize_id_owned, frame.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (fair_reader_normalize_id points program call run ep opened log ids jm ptr xs kont gv _ entered
    Linked Exec Fairly Owner ZeroLit DigitLit Norm AtNormalize) as (returned & AtResult & Result).
  assert (Test : pointer_test (m_dry jm) (answer xs ptr) (accepted (canonical xs))).
  { unfold answer. destruct (accepted (canonical xs)); [|left; auto].
    pose proof (normalized_id_exposes_suffix jm xs ptr frame Own) as Split.
    rewrite Split in Own. fold (canonical_pointer xs ptr).
    apply (cstring_pointer_test jm Tsh (token_bytes (canonical xs)) (canonical_pointer xs ptr) VST.msl.seplog.TT readable_share_top).
    eapply WritevMemory.use_derives; [|exact Own]. unfold text_at.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (move _ _ returned Linked Exec Fairly (task_checks_normalized_id (Clight.globalenv program) ve te k (m_dry jm) ptr
    (answer xs ptr) (accepted (canonical xs)) Test) AtResult) as (j & End & Suffix).
  exists j. refine (conj End (conj _ (canonical_accepts_exactly_positive_decimal xs))).
  refine (ProductionReaderDelay.reader_number_append run n entered j [] _ Entered _).
  pose proof (ProductionReaderDelay.reader_number_append run entered returned j _ [] Result Suffix) as Through.
  now rewrite app_nil_r in Through.
Qed.
