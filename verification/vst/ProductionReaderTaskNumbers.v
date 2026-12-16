From Coq Require Import Lia List Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Errors Maps.
From SemFlow Require Import ProductionConfigImage ConfigClight ConfigDelayNumbers ConfigHeapCalls ConfigNumber ConfigNumberCall ConfigOwned
  ConfigReadStart ConfigRecordNumberStep MainReadParser ProcessCore ProductionExecution ProductionReaderDelay
  ProductionReaderEntry ProductionReaderNumber ProductionReaderTaskControl.
From SemFlow Require ClightLocal ClightStackInit ConfigLibc ConfigNumberEntry ConfigTask ConfigWords
  DecimalPrefix ProcessInput ProgramLink ProductionDiagnostics Protocol ScalarArray WritevMemory.

Import ListNotations.
#[local] Existing Instance ConfigWords.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation next := Relation_Operators.rt1n_trans.
Local Notation done := Relation_Operators.rt1n_refl.

Definition task_group_expr := Ederef (Ebinop Cop.Oadd
  (Efield (Ederef (Etempvar _config (tptr t_config)) t_config) _group_count (tarray tuint 4))
  (Etempvar _type tint) (tptr tuint)) tuint.

Definition task_number_call temp result slot low high := Scall (Some result)
  (Evar record_number_symbol (Tfunction [uchar_ptr; tint; tint; tptr tint] tbool cc_default))
  [Etempvar temp uchar_ptr; low; high; local_int_addr slot].
Definition task_producer_call := task_number_call _t'18 _t'3 _producer
  (Econst_int Int.one tint) (Ecast (Etempvar _t'19 tuint) tint).
Definition task_value_call := task_number_call _t'17 _t'4 _value
  (Eunop Cop.Oneg (Econst_int (Int.repr 1000) tint) tint) (Econst_int (Int.repr 1000) tint).
Definition task_producer_number := Ssequence (Sset _t'18 (record_field_expr 3))
  (Ssequence (Sset _t'19 task_group_expr) task_producer_call).
Definition task_value_number := Ssequence (Sset _t'17 (record_field_expr 4)) task_value_call.
Definition task_number_guard result := Sifthenelse (number_failed result) (task_diagnostic ConfigTask.BadNumbers 26) Sskip.
Definition task_id_tail := match task_number_tail with Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Definition task_value_tail := Ssequence (Ssequence task_value_number (task_number_guard _t'4)) task_id_tail.

Theorem task_numbers_generated : task_number_tail =
  Ssequence (Ssequence task_producer_number (task_number_guard _t'3)) task_value_tail.
Proof. reflexivity. Qed.

Definition task_group_offset ofs lane := Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr 4)) (Ptrofs.repr (4 * ConfigTask.lane_index lane)).

Theorem task_load_owned_producer_count jm pa pb ca cb b ofs lane R :
  (ConfigTask.group_counts pa pb ca cb (Vptr b ofs) * R)%logic (m_phi jm) ->
  Mem.loadv Mint32 (m_dry jm) (Vptr b (task_group_offset ofs lane)) = Some (ConfigTask.vord (ConfigTask.producer_count pa pb lane)).
Proof.
  intro Own. unfold ConfigTask.group_counts in Own.
  pose proof (WritevMemory.from_frame jm _ _ R (field_at_local_facts Tsh t_config [StructField _group_count] _ _) Own)
    as (part & rest & _ & [Compatible _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Own by exact Compatible.
  change (nested_field_type t_config [StructField _group_count]) with (tarray tuint 4) in Own.
  change (nested_field_offset t_config [StructField _group_count]) with 4 in Own.
  set (base := Ptrofs.add ofs (Ptrofs.repr 4)) in *.
  set (xs := map ConfigTask.vord [pa; pb; ca; cb]) in *.
  set (i := ConfigTask.lane_index lane) in *.
  set (value := ConfigTask.vord (ConfigTask.producer_count pa pb lane)) in *.
  assert (Index : 0 <= i < 4) by (destruct lane; cbv [i ConfigTask.lane_index]; lia).
  assert (Load : Mem.load Mint32 (m_dry jm) b (Ptrofs.unsigned base + 4 * i) = Some value).
  { eapply (ScalarArray.load_owned_array_cell jm tuint Mint32 4 xs b base i value R); try reflexivity; try exact Own.
    - split; [reflexivity | exact I].
    - exact Index.
    - destruct lane; change (JMeq (ConfigTask.vord pa) (ConfigTask.vord pa)) || change (JMeq (ConfigTask.vord pb) (ConfigTask.vord pb)); apply JMeq_refl.
    - discriminate. }
  pose proof (WritevMemory.data_at_facts_in_frame jm Tsh (tarray tuint 4) xs (Vptr b base) R Own) as Fit.
  destruct Fit as (_ & _ & Space & _).
  change (Ptrofs.unsigned base + 16 < Ptrofs.modulus) in Space.
  change (Mem.load Mint32 (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add base (Ptrofs.repr (4 * i)))) = Some value).
  rewrite <- (Ptrofs.repr_unsigned base) at 1. rewrite ptrofs_add_repr, Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; pose proof (Ptrofs.unsigned_range base); lia).
  exact Load.
Qed.

Local Lemma task_producer_count_eval program ve te m b ofs lane count :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> PTree.get _config te = Some (Vptr b ofs) ->
  PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  Mem.loadv Mint32 m (Vptr b (task_group_offset ofs lane)) = Some (ConfigTask.vord count) ->
  Clight.eval_expr ge ve te m task_group_expr (ConfigTask.vord count).
Proof.
  cbn zeta. intros Linked Cfg LaneTemp Load. set (ge := Clight.globalenv program) in *.
  pose proof linked_task_config_layout as Layout. rewrite Linked in Layout. fold ge in Layout.
  unfold task_config_layout in Layout.
  destruct (PTree.get _Config (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  set (base := Ptrofs.add ofs (Ptrofs.repr 4)) in *.
  unfold task_group_expr. eapply eval_Elvalue with (loc := b) (ofs := task_group_offset ofs lane) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b base) (v2 := ConfigTask.vord (ConfigTask.lane_index lane)).
    + eapply eval_Elvalue with (loc := b) (ofs := base) (bf := Full).
      * eapply eval_Efield_struct with (ofs := ofs) (co := co) (delta := 4);
          [now apply ProductionReaderTaskControl.task_struct_eval | reflexivity | exact Composite | exact (proj2 Layout)].
      * apply deref_loc_reference. reflexivity.
    + now apply eval_Etempvar.
    + destruct lane; reflexivity.
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity | exact Load].
Qed.

Local Lemma task_number_invoke program ve te k m temp result slot src out low high lo hi :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> isptr src -> PTree.get temp te = Some src ->
  PTree.get record_number_symbol ve = None -> PTree.get slot ve = Some (out, tint) ->
  typeof low = tint -> typeof high = tint ->
  Clight.eval_expr ge ve te m low (ConfigTask.vord lo) -> Clight.eval_expr ge ve te m high (ConfigTask.vord hi) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_task (task_number_call temp result slot low high) k ve te m)
    (number_entry src lo hi (Vptr out Ptrofs.zero) (Clight.Kcall (Some result) linked_task ve te k) m).
Proof.
  cbn zeta. intros Linked Ptr Temp NoShadow Slot LowTy HighTy Low High.
  pose proof ConfigNumberEntry.linked_number_definitions as Sites. rewrite Linked in Sites. destruct Sites as (Site & _ & _).
  destruct (defmap_callable _ _ _ Site) as (b & Symbol & Found).
  unfold task_number_call, number_entry. eapply next; [|apply done].
  eapply ClightLocal.step_call with (vf := Vptr b Ptrofs.zero); try reflexivity.
  - apply ConfigNumberEntry.number_callable; [exact NoShadow | exact Symbol | reflexivity].
  - eapply eval_Econs with (v1 := src).
    + now apply eval_Etempvar.
    + destruct src; try contradiction; reflexivity.
    + eapply eval_Econs; [exact Low | rewrite LowTy; reflexivity |].
      eapply eval_Econs; [exact High | rewrite HighTy; reflexivity |].
      eapply eval_Econs with (v1 := Vptr out Ptrofs.zero).
      * apply eval_Eaddrof. now apply eval_Evar_local.
      * reflexivity.
      * apply eval_Enil.
  - exact Found.
Qed.

Definition task_number_k result tail k := Clight.Kseq (task_number_guard result) (Clight.Kseq tail k).
Definition producer_temps src count te := PTree.set _t'19 (ConfigTask.vord count) (PTree.set _t'18 src te).

Theorem task_producer_requests_number program ve te k m b ofs fb lane count src out :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> isptr src -> PTree.get _config te = Some (Vptr b ofs) ->
  PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  PTree.get _fields te = Some (Vptr fb Ptrofs.zero) -> Mem.load Mptr m fb 24 = Some src ->
  Mem.loadv Mint32 m (Vptr b (task_group_offset ofs lane)) = Some (ConfigTask.vord count) ->
  PTree.get record_number_symbol ve = None -> PTree.get _producer ve = Some (out, tint) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_task task_number_tail k ve te m)
    (number_entry src 1 count (Vptr out Ptrofs.zero)
      (Clight.Kcall (Some _t'3) linked_task ve (producer_temps src count te) (task_number_k _t'3 task_value_tail k)) m).
Proof.
  cbn zeta. intros Linked Ptr Config LaneTemp Fields Text Count NoShadow Slot. set (ge := Clight.globalenv program) in *.
  rewrite task_numbers_generated. unfold task_producer_number.
  do 3 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := src) |].
  { eapply (ConfigRecordNumberStep.eval_record_field ge ve te m fb 3 src); [lia | exact Fields | exact Text]. }
  eapply next; [apply ClightLocal.step_skip_seq |]. eapply next; [apply ClightLocal.step_seq |].
  eapply next; [apply ClightLocal.step_set with (v := ConfigTask.vord count) |].
  { apply (task_producer_count_eval program ve _ m b ofs lane count Linked); [| |exact Count]; now rewrite PTree.gso by discriminate. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  unfold task_producer_call. apply task_number_invoke; try assumption; try reflexivity.
  - unfold producer_temps. rewrite PTree.gso by discriminate. apply PTree.gss.
  - constructor.
  - eapply eval_Ecast; [apply eval_Etempvar, PTree.gss | reflexivity].
Qed.

Theorem task_value_requests_number program ve te k m fb src out :
  let ge := Clight.globalenv program in
  ProgramLink.linked = Some program -> isptr src -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  Mem.load Mptr m fb 32 = Some src -> PTree.get record_number_symbol ve = None -> PTree.get _value ve = Some (out, tint) ->
  ClightStackInit.ordinary_steps ge (Clight.State linked_task task_value_tail k ve te m)
    (number_entry src (-1000) 1000 (Vptr out Ptrofs.zero)
      (Clight.Kcall (Some _t'4) linked_task ve (PTree.set _t'17 src te) (task_number_k _t'4 task_id_tail k)) m).
Proof.
  cbn zeta. intros Linked Ptr Fields Text NoShadow Slot. set (ge := Clight.globalenv program) in *.
  unfold task_value_tail, task_value_number. do 3 (eapply next; [apply ClightLocal.step_seq |]).
  eapply next; [apply ClightLocal.step_set with (v := src) |].
  { eapply (ConfigRecordNumberStep.eval_record_field ge ve te m fb 4 src); [lia | exact Fields | exact Text]. }
  eapply next; [apply ClightLocal.step_skip_seq |].
  unfold task_value_call. apply task_number_invoke; try assumption; try reflexivity.
  - apply PTree.gss.
  - eapply eval_Eunop; [constructor | reflexivity].
  - constructor.
Qed.

Definition task_number_exit result tail k ve te m (answer : option Z) :=
  let te' := PTree.set result (number_status answer) te in
  match answer with
  | Some _ => Clight.State linked_task tail k ve te' m
  | None => Clight.State linked_task (task_diagnostic ConfigTask.BadNumbers 26) (Clight.Kseq tail k) ve te' m
  end.

Local Lemma task_number_uses_reply ve te m result tail k ge answer :
  ClightStackInit.ordinary_steps ge
    (Clight.Returnstate (number_status answer) (Clight.Kcall (Some result) linked_task ve te (task_number_k result tail k)) m)
    (task_number_exit result tail k ve te m answer).
Proof.
  unfold task_number_k, task_number_guard.
  eapply next; [apply ClightLocal.step_returnstate |]. eapply next; [apply ClightLocal.step_skip_seq |].
  eapply next.
  - eapply ClightLocal.step_ifthenelse with (b := number_rejected answer) (v1 := Val.of_bool (number_rejected answer)).
    + apply ConfigDelayNumbers.eval_number_failed. apply PTree.gss.
    + destruct answer; reflexivity.
  - destruct answer; [eapply next; [apply ClightLocal.step_skip_seq | apply done] | apply done].
Qed.

Definition task_numeric_frame fb keyword id typ p v ep err R :=
  (ConfigTask.task_fields_at Tsh (Vptr fb Ptrofs.zero) keyword id typ p v *
   ConfigTask.word_at Tsh p * ConfigTask.word_at Tsh v * errno_at ep err * R)%logic.
Definition task_numeric_word is_producer (p v : ConfigTask.Word) := if is_producer : bool then p else v.
Definition task_numeric_index is_producer := if is_producer : bool then 3 else 4.
Definition task_number_event pid := ProcessInput.InputMemory pid ProcessInput.ParseDecimal.

Local Lemma fair_task_number points program call run ep opened log ids jm k ve te result tail
    source fb keyword id typ p v is_producer out lo hi previous err R n :
  let w := task_numeric_word is_producer p v in
  let kont := Clight.Kcall (Some result) linked_task ve te (task_number_k result tail k) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  heap_matches ids jm -> DecimalPrefix.token_has_no_space (ConfigTask.chars w) -> int_range lo -> int_range hi ->
  (isptr (ConfigTask.address w) ->
    Mem.load Mptr (m_dry jm) fb (8 * task_numeric_index is_producer) = Some (ConfigTask.address w) ->
    ClightStackInit.ordinary_steps (Clight.globalenv program) source
      (number_entry (ConfigTask.address w) lo hi (Vptr out Ptrofs.zero) kont (m_dry jm))) ->
  (task_cell out previous * task_numeric_frame fb keyword id typ p v ep err R)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n source ->
  exists j answer after next_err,
    reader_number_current call run ep opened log ids j (task_number_exit result tail k ve te (m_dry after) answer) /\
    reader_number_segment run n [task_number_event (root_pid call)] j /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\ number_outcome (ConfigTask.chars w) lo hi answer /\
    (task_cell out (number_written previous answer) * task_numeric_frame fb keyword id typ p v ep next_err R)%logic (m_phi after).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Heap Space Low High Prefix Own AtSource.
  set (w := task_numeric_word is_producer p v) in *.
  set (other := task_numeric_word (negb is_producer) p v).
  set (i := task_numeric_index is_producer) in *.
  set (kont := Clight.Kcall (Some result) linked_task ve te (task_number_k result tail k)) in *.
  set (frame := (ConfigTask.task_fields_at Tsh (Vptr fb Ptrofs.zero) keyword id typ p v * ConfigTask.word_at Tsh other * R)%logic).
  assert (Expose : forall e val after, (task_cell out val * task_numeric_frame fb keyword id typ p v ep e R)%logic (m_phi after) <->
    number_caller_resources Tsh (ConfigTask.address w) (ConfigTask.chars w) ep e (Vptr out Ptrofs.zero) val frame (m_phi after)).
  { intros e val after. unfold task_cell, task_numeric_frame, number_caller_resources, frame, ConfigTask.word_at, ConfigTask.word_bytes, w, other.
    destruct is_producer; cbn [task_numeric_word negb]; split; intro H;
      eapply WritevMemory.use_derives; [|exact H | |exact H | |exact H | |exact H]; cancel. }
  pose proof (proj1 (Expose err previous jm) Own) as NumberFrame.
  pose proof (ConfigLibc.owned_cstring_load jm Tsh _ _ _ readable_share_top NumberFrame) as Dry.
  assert (Ptr : isptr (ConfigTask.address w)) by (destruct (ConfigTask.address w); exact I || exact Dry).
  assert (Load : Mem.load Mptr (m_dry jm) fb (8 * i) = Some (ConfigTask.address w)).
  { change (8 * i) with (Ptrofs.unsigned Ptrofs.zero + sizeof uchar_ptr * i).
    eapply (ScalarArray.load_owned_array_cell jm uchar_ptr Mptr 5
      [ConfigTask.address keyword; ConfigTask.address id; ConfigTask.address typ; ConfigTask.address p; ConfigTask.address v]
      fb Ptrofs.zero i (ConfigTask.address w) VST.msl.seplog.TT); try reflexivity.
    - split; [reflexivity | exact I].
    - destruct is_producer; cbv [i task_numeric_index]; lia.
    - destruct is_producer; apply JMeq_refl.
    - destruct (ConfigTask.address w); try contradiction; discriminate.
    - eapply WritevMemory.use_derives; [|exact Own]. unfold task_numeric_frame, ConfigTask.task_fields_at.
      cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  set (move := ProductionReaderDelay.reader_number_ordinary program (ProductionDiagnostics.linux_integration points) call run ep opened log ids).
  destruct (move _ _ n Linked Exec Fairly (Prefix Ptr Load) AtSource) as (entered & (AtNumber & Handle & Open & Log & Alloc) & Before).
  destruct (fair_reader_number points program call run ep opened log jm ids kont (ConfigTask.address w) lo hi
    (Vptr out Ptrofs.zero) Tsh (ConfigTask.chars w) err previous frame entered
    Linked Exec Fairly AtNumber Handle Open Owner Log Alloc Heap Ptr readable_share_top Space Low High NumberFrame)
    as (replied & returned & answer & final_err & after & Bounds & Seen & AtReturn & Open' & Log' & Alloc'
      & In & Out & Handle' & Image & AfterHeap & Outcome & Resources).
  assert (Middle : reader_number_segment run entered [task_number_event (root_pid call)] returned).
  { split; [lia |]. refine (conj In (conj Out _)). eapply ReaderEventsCons with (at_reply := replied); [exact Bounds | reflexivity | exact Seen | constructor]. }
  pose proof (task_number_uses_reply ve te (m_dry after) result tail k (Clight.globalenv program) answer) as Resume.
  destruct (move _ _ returned Linked Exec Fairly Resume (conj AtReturn (conj Handle' (conj Open' (conj Log' Alloc')))))
    as (j & End & Suffix).
  exists j, answer, after, final_err. refine (conj End (conj _ (conj Image (conj AfterHeap (conj Outcome _))))).
  - refine (ProductionReaderDelay.reader_number_append run n entered j [] _ Before _).
    exact (ProductionReaderDelay.reader_number_append run entered returned j [task_number_event (root_pid call)] [] Middle Suffix).
  - exact (proj2 (Expose _ _ _) Resources).
Qed.

Definition task_numbers_exit k ve te m (pans vans : option Z) :=
  match pans, vans with
  | None, _ => Clight.State linked_task (task_diagnostic ConfigTask.BadNumbers 26) (Clight.Kseq task_value_tail k) ve te m
  | Some _, None => Clight.State linked_task (task_diagnostic ConfigTask.BadNumbers 26) (Clight.Kseq task_id_tail k) ve te m
  | Some _, Some _ => Clight.State linked_task task_id_tail k ve te m
  end.

(* The supplied execution chooses both numeric replies. The value call is
   only reached if the producer ordinal is within its lane's actual bound. *)
Theorem fair_reader_task_numbers points program call run ep opened log ids jm k te producer value b ofs fb
    keyword id typ p v pa pb ca cb lane err R n :
  let cfg := Vptr b ofs in
  let ve := task_env producer value in
  let count := ConfigTask.producer_count pa pb lane in
  let frame e := task_numeric_frame fb keyword id typ p v ep e (ConfigTask.group_counts pa pb ca cb cfg * R)%logic in
  let decimal := task_number_event (root_pid call) in
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  fairly_scheduled program (ProductionDiagnostics.linux_integration points) call run -> stream_owner opened = root_pid call ->
  1 <= pa <= 8 -> 1 <= pb <= 8 -> heap_matches ids jm ->
  DecimalPrefix.token_has_no_space (ConfigTask.chars p) -> DecimalPrefix.token_has_no_space (ConfigTask.chars v) ->
  PTree.get _config te = Some cfg -> PTree.get _fields te = Some (Vptr fb Ptrofs.zero) ->
  PTree.get _type te = Some (ConfigTask.vord (ConfigTask.lane_index lane)) ->
  (task_cells producer value Vundef Vundef * frame err)%logic (m_phi jm) ->
  reader_number_current call run ep opened log ids n (Clight.State linked_task task_number_tail k ve te (m_dry jm)) ->
  exists j pans vans te' after final_err,
    reader_number_current call run ep opened log ids j (task_numbers_exit k ve te' (m_dry after) pans vans) /\
    reader_number_segment run n (if pans then [decimal; decimal] else [decimal]) j /\
    number_outcome (ConfigTask.chars p) 1 count pans /\
    (if pans then number_outcome (ConfigTask.chars v) (-1000) 1000 vans else vans = None) /\
    image_frame (m_dry jm) (m_dry after) /\ heap_matches ids after /\
    (task_cells producer value (number_written Vundef pans) (number_written Vundef vans) * frame final_err)%logic (m_phi after) /\
    PTree.get _config te' = Some cfg /\ PTree.get _fields te' = Some (Vptr fb Ptrofs.zero) /\
    PTree.get _type te' = Some (ConfigTask.vord (ConfigTask.lane_index lane)).
Proof.
  cbn zeta. intros Linked Exec Fairly Owner Pa Pb Heap PSpace VSpace Cfg Fields Lane Own Root.
  set (cfg := Vptr b ofs) in *. set (ve := task_env producer value) in *.
  set (count := ConfigTask.producer_count pa pb lane) in *.
  set (base := (ConfigTask.group_counts pa pb ca cb cfg * R)%logic) in *.
  set (frame := fun e => task_numeric_frame fb keyword id typ p v ep e base) in *.
  set (decimal := task_number_event (root_pid call)).
  assert (Limits : 1 <= count <= 8) by (destruct lane; assumption).
  assert (NoShadow : PTree.get record_number_symbol ve = None) by reflexivity.
  assert (ProducerLocal : PTree.get _producer ve = Some (producer, tint)) by reflexivity.
  assert (ValueLocal : PTree.get _value ve = Some (value, tint)) by reflexivity.
  assert (Count : Mem.loadv Mint32 (m_dry jm) (Vptr b (task_group_offset ofs lane)) = Some (ConfigTask.vord count)).
  { apply (task_load_owned_producer_count jm pa pb ca cb b ofs lane VST.msl.seplog.TT).
    eapply WritevMemory.use_derives; [|exact Own]. unfold frame, task_numeric_frame, base, cfg.
    cancel; exact (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (PRes : (task_cell producer Vundef * task_numeric_frame fb keyword id typ p v ep err (task_cell value Vundef * base)%logic)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. unfold task_cells, frame, task_numeric_frame. cancel. }
  set (preamble := producer_temps (ConfigTask.address p) count te).
  destruct (fair_task_number points program call run ep opened log ids jm k ve preamble _t'3 task_value_tail _ fb
    keyword id typ p v true producer 1 count Vundef err _ n Linked Exec Fairly Owner Heap PSpace
    ltac:(unfold int_range; rep_lia) ltac:(unfold int_range; rep_lia)
    (fun Ptr Load => task_producer_requests_number program ve te k _ b ofs fb lane count _ producer
      Linked Ptr Cfg Lane Fields Load Count NoShadow ProducerLocal) PRes Root)
    as (p_at & pans & p_mem & p_err & AtProducer & PEvents & PImage & PHeap & POutcome & PAfter).
  set (tp := PTree.set _t'3 (number_status pans) preamble) in *.
  assert (PConfig : PTree.get _config tp = Some cfg) by (unfold tp, preamble, producer_temps; now rewrite !PTree.gso by discriminate).
  assert (PFields : PTree.get _fields tp = Some (Vptr fb Ptrofs.zero)) by (unfold tp, preamble, producer_temps; now rewrite !PTree.gso by discriminate).
  assert (PLane : PTree.get _type tp = Some (ConfigTask.vord (ConfigTask.lane_index lane))) by
    (unfold tp, preamble, producer_temps; now rewrite !PTree.gso by discriminate).
  destruct pans as [ordinal|].
  - set (pv := number_written Vundef (Some ordinal)) in *.
    assert (VRes : (task_cell value Vundef * task_numeric_frame fb keyword id typ p v ep p_err (task_cell producer pv * base)%logic)%logic (m_phi p_mem)).
    { eapply WritevMemory.use_derives; [|exact PAfter]. unfold task_numeric_frame. cancel. }
    set (vpreamble := PTree.set _t'17 (ConfigTask.address v) tp).
    destruct (fair_task_number points program call run ep opened log ids p_mem k ve vpreamble _t'4 task_id_tail _ fb
      keyword id typ p v false value (-1000) 1000 Vundef p_err _ p_at Linked Exec Fairly Owner PHeap VSpace
      ltac:(unfold int_range; rep_lia) ltac:(unfold int_range; rep_lia)
      (fun Ptr Load => task_value_requests_number program ve tp k _ fb _ value Linked Ptr PFields Load NoShadow ValueLocal)
      VRes AtProducer) as (j & vans & after & final_err & End & VEvents & VImage & EndHeap & VOutcome & VAfter).
    set (tv := PTree.set _t'4 (number_status vans) vpreamble) in *.
    exists j, (Some ordinal), vans, tv, after, final_err. split; [destruct vans; exact End |].
    split; [exact (ProductionReaderDelay.reader_number_append run n p_at j [decimal] [decimal] PEvents VEvents) |].
    refine (conj POutcome (conj VOutcome (conj (image_join _ _ _ PImage VImage) (conj EndHeap (conj _ _))))).
    + eapply WritevMemory.use_derives; [|exact VAfter]. unfold task_cells, frame, task_numeric_frame, pv. cancel.
    + unfold tv, vpreamble. split; [|split]; rewrite !PTree.gso by discriminate; [exact PConfig | exact PFields | exact PLane].
  - exists p_at, None, None, tp, p_mem, p_err. refine (conj AtProducer (conj PEvents (conj POutcome (conj eq_refl (conj PImage (conj PHeap _)))))).
    split; [|exact (conj PConfig (conj PFields PLane))].
    eapply WritevMemory.use_derives; [|exact PAfter]. unfold task_cells, frame, task_numeric_frame. cbn [number_written]. cancel.
Qed.
