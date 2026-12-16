From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Cop Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProductionBufferAppend ProductionBufferCheck
  ProductionBufferGap ProductionBufferGet ProductionBufferOps ProductionBufferScan ProductionBufferShift
  ProductionSharedPath ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer BufferLists BufferPut ClightLocal ProgramLink WorkerGet.

#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation vi n := (Vint (Int.repr n)).
Local Notation get := WorkerGet.scoped_get.
Definition reduced n lane side := n - Buffer.count_delta lane side.
Definition decremented lane na nb := vi (lane_count lane na nb - 1).

Local Lemma decrement ge te k m b n rest lane na nb after :
  buffer_layout ge -> PTree.get _buffer te = Some (Vptr b Ptrofs.zero) -> PTree.get _type te = Some (Buffer.lane_value lane) ->
  PTree.get _t'2 te = Some (vi (lane_count lane na nb)) -> 12 <= n -> 0 <= lane_count lane na nb <= 32 ->
  Mem.store Mint32 m b (lane_pos lane) (decremented lane na nb) = Some after ->
  mapped_path ge b n (queue_values rest) (State get (Sassign (lane_ref _type)
    (Ebinop Osub (Etempvar _t'2 tuint) (Econst_int Int.one tint) tuint)) k empty_env te m)
    (State get Sskip k empty_env te after).
Proof.
  intros Layout Buf Ix Count N Range Store. eapply rt1n_trans; [|apply rt1n_refl]. split.
  - eapply ClightLocal.step_assign with (v2 := decremented lane na nb) (v := decremented lane na nb) (bf := Full).
    + exact (lane_address _ _ _ _ _ _ Layout Buf Ix).
    + eapply eval_Ebinop with (v1 := vi (lane_count lane na nb)) (v2 := vi 1);
        [now apply eval_Etempvar|constructor|].
      change (Some (Vint (Int.sub (Int.repr (lane_count lane na nb)) Int.one)) = Some (decremented lane na nb)).
      unfold Int.sub. rewrite Int.unsigned_repr by rep_lia. reflexivity.
    + reflexivity.
    + eapply assign_loc_value with (chunk := Mint32); [reflexivity|]. destruct lane; exact Store.
  - right. exists Mint32, (lane_pos lane), (decremented lane na nb).
    split; [destruct lane; [change (0 <= 8)|change (0 <= 4)]; lia|]. split.
    + destruct lane; [change (8+4 <= Z.min n 788)|change (4+4 <= Z.min n 788)]; lia.
    + split; [right; left; eexists; reflexivity|exact Store].
Qed.

Lemma decrement_effect m b cap na nb lane rest :
  buffer_words m b cap na nb -> live_image m b rest -> Mem.range_perm m b 0 784 Cur Writable ->
  exists after, Mem.store Mint32 m b (lane_pos lane) (decremented lane na nb) = Some after /\
    buffer_words after b cap (reduced na lane false) (reduced nb lane true) /\ live_image after b rest /\
    Mem.unchanged_on (away_from b 4 8) m after.
Proof.
  intros (K & A & B) Image Perm.
  assert (W : Mem.valid_access m Mint32 b (lane_pos lane) Writable).
  { split; [intros p Bounds; apply Perm; destruct lane;
      [change (8 <= p < 12) in Bounds|change (4 <= p < 8) in Bounds]; lia|].
    exists (1+Buffer.lane_index lane). unfold lane_pos. cbn [align_chunk]. lia. }
  destruct (Mem.valid_access_store _ _ _ _ (decremented lane na nb) W) as (after & Store).
  assert (Kept : Mem.unchanged_on (away_from b 4 8) m after).
  { eapply Mem.store_unchanged_on; [exact Store|]. destruct lane; [change (lane_pos true) with 8|change (lane_pos false) with 4];
      unfold away_from; cbn [size_chunk]; intros; lia. }
  exists after. split; [exact Store|]. split.
  - unfold reduced, Buffer.count_delta. destruct lane; cbn [Bool.eqb]; rewrite Z.sub_0_r;
      change (lane_pos true) with 8 in *; change (lane_pos false) with 4 in *;
      repeat split; first [rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity
        |rewrite (Mem.load_store_other _ _ _ _ _ _ Store) by (cbn [size_chunk]; lia); assumption].
  - split; [|exact Kept]. intros i Range. destruct (Image i Range) as (id & Id & Cells).
    exists id. split; [exact Id|]. eapply keep_task_image; [exact Kept| |exact Cells].
    unfold away_from, slot_pos. intros; lia.
Qed.

Theorem mapped_remove program k te m b n lane x cap na nb live i :
  ProgramLink.linked = Some program -> is_call_cont k -> scan_regs te b lane x (na+nb) i ->
  Buffer.buffer_ok cap na nb live -> Buffer.first_in_lane lane live i -> buffer_words m b cap na nb ->
  live_image m b live -> 784 <= n -> Mem.range_perm m b 0 784 Cur Writable ->
  let rest := remove_Znth i live in let a := reduced na lane false in let d := reduced nb lane true in
  exists after, Buffer.buffer_ok cap a d rest /\ buffer_words after b cap a d /\ live_image after b rest /\
    Mem.unchanged_on (away_from b 4 780) m after /\
    mapped_path (globalenv program) b n (queue_values rest) (get_copied k te m) (Returnstate (Vint Int.one) k after).
Proof.
  intros Linked Caller Regs Ok First Words Slots N Perm rest a d.
  pose proof (BufferLists.ok_remove _ _ _ _ _ _ Ok First) as Safe. pose proof (BufferPut.counts_sum _ _ _ _ Ok) as Len.
  pose proof (proj1 Ok) as Counts. pose proof Counts as (Cap & Na & Nb & Sum).
  pose proof linked_copy_layout as Layout. pose proof linked_buffer_check_symbols as Symbols. rewrite Linked in Layout, Symbols.
  destruct Symbols as (Buf & _). rewrite <- Len in Regs.
  destruct (mapped_shift _ k _ _ _ n _ _ _ _ Layout Regs N Slots (proj1 First) ltac:(lia) Perm)
    as (out & mid & (Base & Typ & Task) & Moved & W & Keep & Path).
  assert (Read : buffer_words mid b cap na nb).
  { destruct Words as (K & A & B). repeat split; (eapply Mem.load_unchanged_on; [exact Keep| |assumption]);
      intros; unfold away_from; cbn [size_chunk] in *; lia. }
  destruct (decrement_effect _ _ _ _ _ lane _ Read Moved W) as (after & Store & Updated & Final & Outside).
  exists after. refine (conj Safe (conj Updated (conj Final _))). split.
  - eapply Mem.unchanged_on_trans; eapply Mem.unchanged_on_implies; [exact Keep| |exact Outside|]; unfold away_from; intros; lia.
  - eapply mapped_trans; [exact Path|]. unfold shifted. get_control.
    mapped_read ltac:(eapply ClightLocal.step_set with (v := vi (lane_count lane na nb));
      eapply eval_lane_reg; [exact Buf|exact Read|exact Base|exact Typ]).
    mapped_skip. eapply mapped_trans; [eapply decrement with (lane := lane) (na := na) (nb := nb);
      [exact Buf|now rewrite PTree.gso by discriminate|now rewrite PTree.gso by discriminate|apply PTree.gss|lia
      |destruct lane; cbn [lane_count]; lia|exact Store]|].
    get_control. eapply mapped_trans; [eapply mapped_check; [exact Linked|exact (proj1 Safe)|exact Updated|
      now rewrite PTree.gso by discriminate]|].
    mapped_skip. mapped_read ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.one); [constructor|reflexivity|reflexivity]).
    assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity). rewrite Call. apply rt1n_refl.
Qed.
