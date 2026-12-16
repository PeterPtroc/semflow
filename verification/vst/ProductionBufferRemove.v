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

(* The marker and the final count are ordinary, distinct mapped writes.
   Neither write depends on an external-call specification. *)
Local Lemma write_count ge te k m b n rest lane value rhs after :
  buffer_layout ge -> PTree.get _buffer te = Some (Vptr b Ptrofs.zero) -> PTree.get _type te = Some (Buffer.lane_value lane) ->
  (typeof rhs = tint \/ typeof rhs = tuint) -> @Clight.eval_expr ge empty_env te m rhs (vi value) -> 12 <= n ->
  Mem.store Mint32 m b (lane_pos lane) (vi value) = Some after ->
  mapped_path ge b n (queue_values rest) (State get (Sassign (lane_ref _type) rhs) k empty_env te m)
    (State get Sskip k empty_env te after).
Proof.
  intros Layout Buf Ix Ty Value N Store. eapply rt1n_trans; [|apply rt1n_refl]. split.
  - eapply ClightLocal.step_assign with (v2 := vi value) (v := vi value) (bf := Full).
    + exact (lane_address _ _ _ _ _ _ Layout Buf Ix).
    + exact Value.
    + destruct Ty as [-> | ->]; reflexivity.
    + eapply assign_loc_value with (chunk := Mint32); [reflexivity|]. destruct lane; exact Store.
  - right. exists Mint32, (lane_pos lane), (vi value).
    split; [destruct lane; [change (0 <= 8)|change (0 <= 4)]; lia|]. split.
    + destruct lane; [change (8+4 <= Z.min n 788)|change (4+4 <= Z.min n 788)]; lia.
    + split; [right; left; eexists; reflexivity|exact Store].
Qed.

Local Lemma lane_effect m b cap na nb (lane : bool) rest value :
  buffer_words m b cap na nb -> live_image m b rest -> Mem.range_perm m b 0 784 Cur Writable ->
  exists after, Mem.store Mint32 m b (lane_pos lane) (vi value) = Some after /\
    buffer_words after b cap (if lane then na else value) (if lane then value else nb) /\ live_image after b rest /\
    Mem.unchanged_on (away_from b 4 8) m after.
Proof.
  intros (K & A & B) Image Perm.
  assert (W : Mem.valid_access m Mint32 b (lane_pos lane) Writable).
  { split; [intros p Bounds; apply Perm; destruct lane;
      [change (8 <= p < 12) in Bounds|change (4 <= p < 8) in Bounds]; lia|].
    exists (1+Buffer.lane_index lane). unfold lane_pos. cbn [align_chunk]. lia. }
  destruct (Mem.valid_access_store _ _ _ _ (vi value) W) as (after & Store).
  assert (Kept : Mem.unchanged_on (away_from b 4 8) m after).
  { eapply Mem.store_unchanged_on; [exact Store|]. destruct lane; [change (lane_pos true) with 8|change (lane_pos false) with 4];
      unfold away_from; cbn [size_chunk]; intros; lia. }
  exists after. split; [exact Store|]. split.
  - destruct lane;
      change (lane_pos true) with 8 in *; change (lane_pos false) with 4 in *;
      repeat split; first [rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity
        |rewrite (Mem.load_store_other _ _ _ _ _ _ Store) by (cbn [size_chunk]; lia); assumption].
  - split; [|exact Kept]. intros i Range. destruct (Image i Range) as (id & Id & Cells).
    exists id. split; [exact Id|]. eapply keep_task_image; [exact Kept| |exact Cells].
    unfold away_from, slot_pos. intros; lia.
Qed.

Lemma decrement_effect m b cap na nb lane rest :
  buffer_words m b cap na nb -> live_image m b rest -> Mem.range_perm m b 0 784 Cur Writable ->
  exists after, Mem.store Mint32 m b (lane_pos lane) (decremented lane na nb) = Some after /\
    buffer_words after b cap (reduced na lane false) (reduced nb lane true) /\ live_image after b rest /\
    Mem.unchanged_on (away_from b 4 8) m after.
Proof.
  intros Words Image Perm. unfold reduced, Buffer.count_delta, decremented.
  pose proof (lane_effect _ _ _ _ _ lane _ (lane_count lane na nb - 1) Words Image Perm) as Store.
  destruct lane; cbn [Bool.eqb]; rewrite Z.sub_0_r; exact Store.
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
  set (count := lane_count lane na nb).
  set (saved := PTree.set _remaining (vi (count-1)) (PTree.set _t'2 (vi count) te)).
  assert (Range : 0 <= count <= 32) by (unfold count; destruct lane; cbn [lane_count]; lia).
  assert (SavedRegs : scan_regs saved b lane x (Zlength live) i).
  { destruct Regs as ((Base & Typ & Task) & Total & Index). unfold saved.
    repeat split; repeat rewrite PTree.gso by discriminate; assumption. }
  destruct (lane_effect _ _ _ _ _ lane _ 32 Words Slots Perm) as (dirty & Mark & Header & Same & Frame).
  assert (Writable : Mem.range_perm dirty b 0 784 Cur Writable).
  { intros p P. eapply Mem.perm_store_1; [exact Mark|now apply Perm]. }
  assert (Begin : mapped_path (globalenv program) b n (queue_values rest)
    (get_copied k te m) (marked k saved dirty)).
  { destruct Regs as ((Base & Typ & Task) & Total & Index).
    unfold get_copied. get_control.
    mapped_read ltac:(eapply ClightLocal.step_set with (v := vi count);
      eapply eval_lane_reg; [exact Buf|exact Words|exact Base|exact Typ]).
    mapped_skip. mapped_read ltac:(eapply ClightLocal.step_set with (v := vi (count-1));
      eapply eval_Ebinop with (v1 := vi count) (v2 := vi 1);
      [apply eval_Etempvar, PTree.gss|constructor|
       change (Some (Vint (Int.sub (Int.repr count) Int.one)) = Some (vi (count-1)));
       unfold Int.sub; rewrite Int.unsigned_repr by rep_lia; reflexivity]).
    get_control. eapply write_count with (lane := lane) (value := 32);
      [exact Buf|unfold saved; repeat rewrite PTree.gso by discriminate; exact Base
      |unfold saved; repeat rewrite PTree.gso by discriminate; exact Typ|left; reflexivity|constructor|lia|exact Mark]. }
  destruct (mapped_shift _ k _ _ _ n _ _ _ _ Layout SavedRegs N Same (proj1 First) ltac:(lia) Writable)
    as (out & mid & (Base & Typ & Task) & Moved & W & Keep & Saved & Path).
  assert (Read : buffer_words mid b cap (if lane then na else 32) (if lane then 32 else nb)).
  { destruct Header as (K & A & B). repeat split; (eapply Mem.load_unchanged_on; [exact Keep| |assumption]);
      intros; unfold away_from; cbn [size_chunk] in *; lia. }
  destruct (lane_effect _ _ _ _ _ lane _ (count-1) Read Moved W) as (after & Store & Updated & Final & Outside).
  assert (Committed : buffer_words after b cap a d).
  { unfold a, d, reduced, Buffer.count_delta. unfold count in Updated.
    destruct lane; cbn [Bool.eqb]; rewrite Z.sub_0_r; exact Updated. }
  exists after. refine (conj Safe (conj Committed (conj Final _))). split.
  - eapply Mem.unchanged_on_trans.
    + eapply Mem.unchanged_on_implies; [exact Frame|]. unfold away_from; intros; lia.
    + eapply Mem.unchanged_on_trans; eapply Mem.unchanged_on_implies; [exact Keep| |exact Outside|]; unfold away_from; intros; lia.
  - eapply mapped_trans; [exact Begin|]. eapply mapped_trans; [exact Path|]. unfold shifted. get_control.
    eapply mapped_trans; [eapply write_count with (lane := lane) (value := count-1);
      [exact Buf|exact Base|exact Typ|right; reflexivity|apply eval_Etempvar; rewrite Saved; apply PTree.gss|lia|exact Store]|].
    get_control. eapply mapped_trans; [eapply mapped_check; [exact Linked|exact (proj1 Safe)|exact Committed|exact Base]|].
    mapped_skip. mapped_read ltac:(eapply ClightLocal.step_return_1 with (v := Vint Int.one); [constructor|reflexivity|reflexivity]).
    assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity). rewrite Call. apply rt1n_refl.
Qed.
