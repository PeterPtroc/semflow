From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Cop Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProductionBufferAppend ProductionBufferCheck
  ProductionBufferGet ProductionBufferOps ProductionSharedPath ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer BufferLists BufferPut ClightLocal ProgramLink TraceRecordWrite WorkerGet.

#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation vi n := (Vint (Int.repr n)).
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation get := WorkerGet.scoped_get.
Local Notation kind := Buffer.item_b.

Definition item_image m b z j := exists id, Buffer.item_id j = ptr id /\
  task_image m b z id (Buffer.lane_index (kind j)) (Int.signed (Buffer.item_value j)) (Int64.unsigned (Buffer.item_owner j)).
Definition live_image m b live := forall i, 0 <= i < Zlength live -> item_image m b (slot_pos i) (Znth i live).
Definition get_after_copy := ProductionBufferGet.tail (ProductionBufferGet.tail scan_rest).
Definition get_copy k te := State get (copy_call (Etempvar _task (tptr Buffer.t_task))
  (slot_expr (Etempvar _index tuint))) (Kseq get_after_copy k) empty_env te.
Definition get_copied k te := State get Sskip (Kseq get_after_copy k) empty_env te.

Local Lemma slot_kind ge te m b i j :
  copy_layout ge -> PTree.get _buffer te = Some (ptr b) -> PTree.get _index te = Some (vi i) ->
  0 <= i < 32 -> item_image m b (slot_pos i) j ->
  @Clight.eval_expr ge empty_env te m
    (Efield (Ederef (slot_expr (Etempvar _index tuint)) Buffer.t_task) _type tint) (Buffer.lane_value (kind j)).
Proof.
  intros Layout Buf Ix Range (id & _ & _ & Load & _). pose proof Layout as (_ & _ & _ & _ & Field & _).
  unfold TraceRecordWrite.member_at in Field.
  destruct (PTree.get _Task (genv_cenv ge)) as [co|] eqn:Composite; [|contradiction].
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.add (Ptrofs.repr (slot_pos i)) (Ptrofs.repr 8)) (bf := Full).
  - eapply eval_Efield_struct with (co := co) (delta := 8); [|reflexivity|exact Composite|exact Field].
    eapply eval_Elvalue with (bf := Full); [apply eval_Ederef|now apply deref_loc_copy].
    eapply eval_slot; [exact Layout|exact Buf|reflexivity|exact Range|now apply eval_Etempvar].
  - eapply deref_loc_value with (chunk := Mint32); [reflexivity|]. cbn [Mem.loadv].
    rewrite ptrofs_add_repr, Ptrofs.unsigned_repr by (unfold slot_pos; rep_lia). exact Load.
Qed.

Lemma mapped_scan_step ge k te m b n allowed lane x total i j :
  copy_layout ge -> scan_regs te b lane x total i -> 0 <= i < total -> total <= 32 ->
  item_image m b (slot_pos i) j -> exists out,
  if Bool.eqb (kind j) lane then scan_regs out b lane x total i /\
    mapped_path ge b n allowed (scanning k te m) (get_copy k out m)
  else scan_regs out b lane x total (i+1) /\ mapped_path ge b n allowed (scanning k te m) (scanning k out m).
Proof.
  intros Layout ((Buf & Typ & Task) & Total & Ix) Range Bound Image.
  set (regs := PTree.set _t'3 (Buffer.lane_value (kind j)) te).
  exists (if Bool.eqb (kind j) lane then regs else PTree.set _index (vi (i+1)) regs).
  assert (Test : Int.eq (Int.repr (Buffer.lane_index (kind j))) (Int.repr (Buffer.lane_index lane)) = Bool.eqb (kind j) lane)
    by now destruct (kind j), lane.
  assert (Step : mapped_path ge b n allowed (scanning k te m)
    (State get (if Bool.eqb (kind j) lane then Sbreak else Sskip)
      (Kloop1 (match scan_loop with Sloop body _ => body | _ => Sskip end)
        (match scan_loop with Sloop _ incr => incr | _ => Sskip end) (Kseq scan_rest k)) empty_env regs m)).
  { unfold scanning. mapped_read ltac:(apply ClightLocal.step_loop). mapped_seq.
    get_lt i total ltac:(now apply eval_Etempvar) ltac:(now apply eval_Etempvar).
    mapped_skip. mapped_seq.
    mapped_read ltac:(eapply ClightLocal.step_set with (v := Buffer.lane_value (kind j));
      eapply slot_kind; [exact Layout|exact Buf|exact Ix|lia|exact Image]).
    mapped_skip. mapped_read ltac:(eapply ClightLocal.step_ifthenelse with (b := Bool.eqb (kind j) lane)
      (v1 := Val.of_bool (Bool.eqb (kind j) lane));
      [eapply eval_Ebinop with (v1 := Buffer.lane_value (kind j)) (v2 := Buffer.lane_value lane);
        [apply eval_Etempvar, PTree.gss|apply eval_Etempvar; now rewrite PTree.gso by discriminate|now rewrite <- Test]
      |now destruct (Bool.eqb (kind j) lane)]). apply rt1n_refl. }
  destruct (Bool.eqb (kind j) lane); split; try (unfold regs; repeat split;
    repeat first [rewrite PTree.gss|rewrite PTree.gso by discriminate]; auto).
  - eapply mapped_trans; [exact Step|]. mapped_read ltac:(apply ClightLocal.step_break_loop1).
    mapped_skip. mapped_seq.
    (* We just broke on a matching slot, so the defensive exit is unreachable. *)
    mapped_read ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
      [eapply eval_Ebinop with (v1 := vi i) (v2 := vi total);
        [apply eval_Etempvar; unfold regs; now rewrite PTree.gso by discriminate
        |apply eval_Etempvar; unfold regs; now rewrite PTree.gso by discriminate
        |change (Some (Val.of_bool (Int.cmpu Cge (Int.repr i) (Int.repr total))) = Some Vfalse);
         cbn [Int.cmpu]; unfold Int.ltu; repeat rewrite Int.unsigned_repr by rep_lia;
         destruct (zlt _ _); [reflexivity|lia]]
      |reflexivity]).
    mapped_skip. mapped_seq. apply rt1n_refl.
  - eapply mapped_trans; [exact Step|]. mapped_read ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
    mapped_read ltac:(eapply ClightLocal.step_set with (v := vi (i+1)); eapply eval_Ebinop with (v1 := vi i) (v2 := vi 1);
      [apply eval_Etempvar; unfold regs; now rewrite PTree.gso by discriminate|constructor|
       change (Some (Vint (Int.add (Int.repr i) (Int.repr 1))) = Some (vi (i+1))); now rewrite add_repr]).
    mapped_read ltac:(apply ClightLocal.step_skip_loop2). apply rt1n_refl.
Qed.

(* A nonzero lane count supplies a witness. Every failed comparison extends
   the excluded prefix, so the loop cannot run past that witness. *)
Theorem mapped_scan program k m b n allowed lane x cap na nb live :
  ProgramLink.linked = Some program -> Buffer.buffer_ok cap na nb live -> buffer_words m b cap na nb ->
  live_image m b live -> 0 < lane_count lane na nb ->
  exists i te, Buffer.first_in_lane lane live i /\ scan_regs te b lane x (na+nb) i /\
    mapped_path (globalenv program) b n allowed (get_call k b lane x m) (get_copy k te m).
Proof.
  intros Linked Ok Words Slots Positive. pose proof (BufferPut.counts_sum _ _ _ _ Ok) as Len.
  pose proof Ok as (Counts & A & B & _). pose proof Counts as (Cap & Na & Nb & Sum).
  pose proof linked_copy_layout as Layout. rewrite Linked in Layout.
  assert (SomeItem : Buffer.occupancy lane live <> 0) by (destruct lane; cbn [lane_count] in Positive; lia).
  destruct (BufferLists.lane_item_index _ _ SomeItem) as (w & W & Match).
  destruct (mapped_start_scan _ k _ _ n allowed _ x _ _ _ Linked Counts Words Positive) as (regs & Init & Start).
  assert (Walk : forall fuel j te, 0 <= j -> w < j + Z.of_nat fuel ->
    (forall p, 0 <= p < j -> kind (Znth p live) <> lane) -> scan_regs te b lane x (na+nb) j ->
    exists i out, Buffer.first_in_lane lane live i /\ scan_regs out b lane x (na+nb) i /\
      mapped_path (globalenv program) b n allowed (scanning k te m) (get_copy k out m)).
  { induction fuel as [|fuel IH]; intros j te J Bound Before Regs.
    - exfalso. exact (Before w ltac:(lia) Match).
    - assert (Current : j <= w) by (destruct (Z_le_gt_dec j w); [assumption|exfalso; exact (Before w ltac:(lia) Match)]).
      destruct (mapped_scan_step _ k _ _ _ n allowed _ _ _ _ _ Layout Regs ltac:(lia) ltac:(lia) (Slots j ltac:(lia)))
        as (out & Step).
      destruct (Bool.eqb (kind (Znth j live)) lane) eqn:Test.
      + rewrite Bool.eqb_true_iff in Test. exists j, out. split; [split; [lia|exact (conj Test Before)]|exact Step].
      + rewrite Bool.eqb_false_iff in Test. destruct Step as (Next & Path).
        assert (Earlier : forall p, 0 <= p < j+1 -> kind (Znth p live) <> lane).
        { intros p P. destruct (Z.eq_dec p j) as [->|Ne]; [exact Test|apply Before; lia]. }
        destruct (IH (j+1) out ltac:(lia) ltac:(lia) Earlier Next) as (i & last & First & Final & More).
        exists i, last. exact (conj First (conj Final (mapped_trans _ _ _ _ _ _ Path _ More))). }
  destruct (Walk (Z.to_nat (w+1)) 0 regs ltac:(lia) ltac:(lia) ltac:(intros; lia) Init) as (i & out & First & Final & More).
  exists i, out. exact (conj First (conj Final (mapped_trans _ _ _ _ _ _ Start _ More))).
Qed.
