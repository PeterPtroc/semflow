From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Cop Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProductionBufferAppend ProductionBufferCheck
  ProductionBufferOps ProductionSharedPath ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer ClightLocal ProductionProducerBuffer ProgramLink.
Local Open Scope Z_scope.
Local Notation addr b z := (Vptr b (Ptrofs.repr z)).
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation vi n := (Vint (Int.repr n)).
Local Notation put := ProductionProducerBuffer.buffer_put_fn.

Local Lemma eval_decrement ge te m reg cap :
  2 <= cap <= 32 -> PTree.get reg te = Some (vi cap) ->
  @Clight.eval_expr ge empty_env te m (Ebinop Osub (Etempvar reg tuint) (Econst_int Int.one tint) tuint) (vi (cap-1)).
Proof.
  intros Bounds Reg. eapply eval_Ebinop with (v1 := vi cap) (v2 := Vint Int.one);
    [now apply eval_Etempvar|constructor|].
  change (Some (Vint (Int.sub (Int.repr cap) Int.one)) = Some (vi (cap-1))).
  unfold Int.sub. rewrite Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Local Lemma count_increment ge te k m b n id lane na nb after :
  buffer_layout ge -> PTree.get _buffer te = Some (ptr b) -> PTree.get _t'2 te = Some (Buffer.lane_value lane) ->
  PTree.get _t'4 te = Some (vi (lane_count lane na nb)) -> 12 <= n ->
  Mem.store Mint32 m b (lane_pos lane) (incremented lane na nb) = Some after ->
  mapped_path ge b n (copy_values id) (State put (Sassign (lane_ref _t'2)
    (Ebinop Oadd (Etempvar _t'4 tuint) (Econst_int Int.one tint) tuint)) k empty_env te m)
    (State put Sskip k empty_env te after).
Proof.
  intros Layout Buf Ix Count N Store. eapply rt1n_trans; [|apply rt1n_refl]. split.
  - eapply ClightLocal.step_assign with (v2 := incremented lane na nb) (v := incremented lane na nb) (bf := Full).
    + exact (lane_address _ _ _ _ _ _ Layout Buf Ix).
    + eapply eval_Ebinop with (v1 := vi (lane_count lane na nb)) (v2 := vi 1);
        [now apply eval_Etempvar|constructor|].
      change (Some (Vint (Int.add (Int.repr (lane_count lane na nb)) (Int.repr 1))) = Some (incremented lane na nb)).
      now rewrite add_repr.
    + reflexivity.
    + eapply assign_loc_value with (chunk := Mint32); [reflexivity|]. destruct lane; exact Store.
  - right. exists Mint32, (lane_pos lane), (incremented lane na nb).
    split; [destruct lane; [change (0 <= 8)|change (0 <= 4)]; lia|]. split.
    + destruct lane; [change (8+4 <= Z.min n 788)|change (4+4 <= Z.min n 788)]; lia.
    + split; [right; left; eexists; reflexivity|exact Store].
Qed.

Local Ltac buf_control := repeat first [mapped_seq|mapped_skip].
Local Ltac buf_set datum read := mapped_read ltac:(eapply ClightLocal.step_set with (v := datum); read).
Local Ltac buf_temp := apply eval_Etempvar; buffer_register.
Local Ltac buf_assert comparison lhs rhs left_eval right_eval :=
  mapped_read ltac:(eapply BufferCheckExecution.positive_unsigned_guard with (cmp := comparison) (x := lhs) (y := rhs);
    [reflexivity|(left; reflexivity) || (right; reflexivity)|left_eval|right_eval|
     cbn [Int.cmpu]; unfold Int.ltu; repeat rewrite Int.unsigned_repr by rep_lia;
     destruct (zlt _ _); first [reflexivity|lia]]).
Local Ltac task_read source base layout datum load :=
  buf_set datum ltac:(eapply eval_task_field with (b := source) (z := base);
    [exact layout|buffer_register|reflexivity|lia|exact load]).

Theorem mapped_buffer_put program k m b n src x id lane value owner digit cap na nb after :
  ProgramLink.linked = Some program -> is_call_cont k -> src <> b -> 0 <= x -> x+24 <= Ptrofs.max_unsigned ->
  784 <= n -> Buffer.legal_counts cap na nb -> buffer_words m b cap na nb ->
  na+nb < cap -> lane_count lane na nb < cap-1 ->
  task_image m src x id (Buffer.lane_index lane) value owner ->
  Mem.load Mint8unsigned m id 0 = Some (vi digit) -> 49 <= digit <= 57 ->
  appended m b na nb id lane value owner after ->
  mapped_path (globalenv program) b n (copy_values id)
    (Callstate (Ctypes.Internal put) [ptr b; addr src x] k m) (Returnstate Vundef k after).
Proof.
  intros Linked Caller Apart X Xe N Counts Words Room Lane Image Digit Range Stores.
  pose proof linked_copy_layout as Layout. pose proof linked_buffer_check_symbols as Symbols.
  rewrite Linked in Layout, Symbols. destruct Symbols as (Buf & _).
  destruct (append_effect _ _ _ _ _ _ _ _ _ _ Counts Words Room Lane Stores) as (Safe & Updated & _).
  destruct Stores as (copied & Copy & Store). pose proof (copy_keeps_words _ _ _ _ _ _ _ _ _ _ Counts Words Copy) as Kept.
  pose proof Layout as (_ & _ & _ & Id & Kind & _).
  pose proof Image as (GetId & GetType & _).
  pose proof Counts as (Cap & Na & Nb & Sum). pose proof (proj1 Words) as LoadCap.
  assert (Ix : 0 <= Buffer.lane_index lane < 2) by (destruct lane; simpl; lia).
  assert (Occupancy : 0 <= lane_count lane na nb) by (destruct lane; simpl; lia).
  mapped_read ltac:(apply ClightLocal.step_internal_function; buffer_entry_proof).
  mapped_seq. eapply mapped_trans; [eapply mapped_check; [exact Linked|exact Counts|exact Words|buffer_register]|].
  buf_control. task_read src x Kind (Buffer.lane_value lane) GetType. buf_control.
  buf_assert Clt (Buffer.lane_index lane) 2 ltac:(eapply eval_Ecast with (v1 := Buffer.lane_value lane);
    [buf_temp|reflexivity]) ltac:(constructor).
  buf_control. task_read src x Id (ptr id) GetId. buf_control.
  mapped_read ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vtrue);
    [eapply eval_id_nonnull; [exact Digit|buffer_register]|reflexivity]).
  buf_control. task_read src x Id (ptr id) GetId. buf_control.
  buf_set (vi digit) ltac:(eapply eval_Elvalue with (bf := Full) (loc := id) (ofs := Ptrofs.zero);
    [apply eval_Ederef; buf_temp|eapply deref_loc_value with (chunk := Mint8unsigned); [reflexivity|exact Digit]]).
  buf_control. buf_set (vi digit) ltac:(eapply eval_Ecast with (v1 := vi digit); [buf_temp|reflexivity]).
  buf_control. buf_assert Cge digit 49 ltac:(buf_temp) ltac:(constructor).
  buf_control. buf_assert Cle digit 57 ltac:(buf_temp) ltac:(constructor).
  buf_control. eapply mapped_trans; [eapply mapped_size; [exact Linked|exact Counts|exact Words|buffer_register]|].
  buf_control. buf_set (vi (na+nb)) ltac:(buf_temp).
  buf_control. buf_set (vi cap) ltac:(eapply BufferCheckExecution.eval_capacity; [exact Buf|buffer_register|exact LoadCap]).
  buf_control. buf_assert Clt (na+nb) cap ltac:(buf_temp) ltac:(buf_temp).
  buf_control. task_read src x Kind (Buffer.lane_value lane) GetType.
  buf_control. buf_set (vi (lane_count lane na nb)) ltac:(eapply eval_lane_reg; [exact Buf|exact Words|buffer_register|buffer_register]).
  buf_control. buf_set (vi cap) ltac:(eapply BufferCheckExecution.eval_capacity; [exact Buf|buffer_register|exact LoadCap]).
  buf_control. buf_assert Clt (lane_count lane na nb) (cap-1) ltac:(buf_temp)
    ltac:(eapply eval_decrement; [exact Cap|buffer_register]).
  buf_control. eapply mapped_trans.
  - eapply mapped_copy_call with (src := src) (x := x) (y := slot_pos (na+nb));
      [exact Layout|exact X|exact Xe|unfold slot_pos; lia|unfold slot_pos; rep_lia|unfold slot_pos; lia
      |now left|exact Image|exact Copy|reflexivity|reflexivity| |buf_temp].
    eapply eval_slot; [exact Layout|buffer_register|reflexivity|lia|buf_temp].
  - assert (ReadType : Mem.load Mint32 copied src (x+8) = Some (Buffer.lane_value lane)).
    { eapply Mem.load_unchanged_on; [exact (proj1 (proj2 (task_stores_effect _ _ _ _ _ _ _ _ Copy)))
      |intros; now left|exact GetType]. }
    buf_control. task_read src x Kind (Buffer.lane_value lane) ReadType.
    buf_control. task_read src x Kind (Buffer.lane_value lane) ReadType.
    buf_control. buf_set (vi (lane_count lane na nb)) ltac:(eapply eval_lane_reg; [exact Buf|exact Kept|buffer_register|buffer_register]).
    buf_control. eapply mapped_trans; [eapply count_increment with (lane := lane) (na := na) (nb := nb);
      [exact Buf|buffer_register|buffer_register|buffer_register|lia|exact Store]|].
    mapped_skip. eapply mapped_trans; [eapply mapped_check; [exact Linked|exact Safe|exact Updated|buffer_register]|].
    mapped_read ltac:(eapply ClightLocal.step_skip_call; [exact Caller|reflexivity]). constructor.
Qed.
