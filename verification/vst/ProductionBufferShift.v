From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Cop Integers Maps Memdata Memory Values.
From SemFlow Require Import BufferClight BufferCheckExecution ProductionBufferAppend ProductionBufferCheck
  ProductionBufferGap ProductionBufferGet ProductionBufferOps ProductionBufferScan ProductionSharedPath
  ProductionTaskCopy ProductionTaskImage.
From SemFlow Require Buffer ClightLocal WorkerGet.

#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation vi n := (Vint (Int.repr n)).
Local Notation get := WorkerGet.scoped_get.

(* The marker has been stored. The final count lives only in the caller's
   _remaining temporary throughout all calls to task_copy. *)
Definition shift_code := ProductionBufferGet.tail (ProductionBufferGet.tail get_after_copy).
Definition marked k te := State get Sskip (Kseq shift_code k) empty_env te.
Definition shift_loop := match shift_code with Ssequence (Ssequence _ loop) _ => loop | _ => Sskip end.
Definition count_code := ProductionBufferGet.tail shift_code.
Definition shifting k te := State get shift_loop (Kseq count_code k) empty_env te.
Definition shifted k te := State get Sskip (Kseq count_code k) empty_env te.
Definition shift_regs te b lane x total gap := get_params te b lane x /\
  PTree.get _total te = Some (vi total) /\ PTree.get _next te = Some (vi (gap+1)).

Local Ltac inc_reg reg z Read := mapped_read ltac:(eapply ClightLocal.step_set with (v := vi (z+1));
  eapply eval_Ebinop with (v1 := vi z) (v2 := vi 1);
  [apply eval_Etempvar; exact Read|constructor|
   change (Some (Vint (Int.add (Int.repr z) (Int.repr 1))) = Some (vi (z+1))); now rewrite add_repr]).

Lemma mapped_shift_step ge k te m b n lane x rest gap :
  copy_layout ge -> shift_regs te b lane x (Zlength rest+1) gap -> 784 <= n -> gap_image m b rest gap ->
  0 <= gap < Zlength rest -> Zlength rest < 32 -> Mem.range_perm m b 0 784 Cur Writable ->
  exists out after, shift_regs out b lane x (Zlength rest+1) (gap+1) /\ gap_image after b rest (gap+1) /\
    Mem.range_perm after b 0 784 Cur Writable /\ Mem.unchanged_on (away_from b 16 768) m after /\
    PTree.get _remaining out = PTree.get _remaining te /\
    mapped_path ge b n (queue_values rest) (shifting k te m) (shifting k out after).
Proof.
  intros Layout ((Buf & Typ & Task) & Total & Next) N Image Range Limit Perm.
  destruct (move_gap _ _ _ _ Image Range Limit Perm) as (id & after & Id & Cells & Copy & Moved & Writable & Keep).
  exists (PTree.set _next (vi (gap+1+1)) te), after. split.
  { repeat split; repeat first [rewrite PTree.gss|rewrite PTree.gso by discriminate]; auto. }
  refine (conj Moved (conj Writable (conj Keep _))). split; [now rewrite PTree.gso by discriminate|]. unfold shifting.
  mapped_read ltac:(apply ClightLocal.step_loop). mapped_seq.
  get_lt (gap+1) (Zlength rest+1) ltac:(now apply eval_Etempvar) ltac:(now apply eval_Etempvar).
  mapped_skip. eapply mapped_trans.
  - eapply mapped_allow; [|exact (copy_in_queue _ _ _ Range Id)].
    eapply mapped_copy_call with (src := b) (x := slot_pos (gap+1)) (y := slot_pos gap);
      [exact Layout|unfold slot_pos; lia|unfold slot_pos; rep_lia|unfold slot_pos; lia|unfold slot_pos; rep_lia
      |unfold slot_pos; lia|right; right; unfold slot_pos; lia|exact Cells|exact Copy|reflexivity|reflexivity| |].
    + eapply eval_slot; [exact Layout|exact Buf|reflexivity|lia|].
      eapply eval_Ebinop with (v1 := vi (gap+1)) (v2 := vi 1); [now apply eval_Etempvar|constructor|].
      change (Some (Vint (Int.sub (Int.repr (gap+1)) Int.one)) = Some (vi gap)).
      unfold Int.sub. rewrite Int.unsigned_repr by rep_lia. change (Int.unsigned Int.one) with 1.
      now replace (gap+1-1) with gap by lia.
    + eapply eval_slot; [exact Layout|exact Buf|reflexivity|lia|now apply eval_Etempvar].
  - mapped_read ltac:(apply ClightLocal.step_skip_or_continue_loop1; now left).
    inc_reg _next (gap+1) Next. mapped_read ltac:(apply ClightLocal.step_skip_loop2). apply rt1n_refl.
Qed.

Theorem mapped_shift ge k te m b n lane x live i :
  copy_layout ge -> scan_regs te b lane x (Zlength live) i -> 784 <= n -> live_image m b live ->
  0 <= i < Zlength live -> Zlength live <= 32 -> Mem.range_perm m b 0 784 Cur Writable ->
  let rest := remove_Znth i live in exists out after, get_params out b lane x /\ live_image after b rest /\
    Mem.range_perm after b 0 784 Cur Writable /\ Mem.unchanged_on (away_from b 16 768) m after /\
    PTree.get _remaining out = PTree.get _remaining te /\
    mapped_path ge b n (queue_values rest) (marked k te m) (shifted k out after).
Proof.
  intros Layout (Params & Total & Ix) N Slots Range Limit Perm rest.
  assert (Len : Zlength rest = Zlength live - 1) by (unfold rest; now apply Zlength_remove_Znth).
  assert (Walk : forall fuel gap regs mem, 0 <= gap <= Zlength rest -> Zlength rest < gap + Z.of_nat fuel ->
    gap_image mem b rest gap -> shift_regs regs b lane x (Zlength rest+1) gap -> Mem.range_perm mem b 0 784 Cur Writable ->
    exists out after, get_params out b lane x /\ live_image after b rest /\ Mem.range_perm after b 0 784 Cur Writable /\
      Mem.unchanged_on (away_from b 16 768) mem after /\
      PTree.get _remaining out = PTree.get _remaining regs /\
      mapped_path ge b n (queue_values rest) (shifting k regs mem) (shifted k out after)).
  { induction fuel as [|fuel IH]; intros gap regs mem Bound Fuel Image Regs Writable; [lia|].
    destruct (Z.eq_dec gap (Zlength rest)) as [->|Earlier].
    - destruct Regs as (Args & Size & Next). exists regs, mem.
      refine (conj Args (conj (gap_end _ _ _ Image) (conj Writable (conj (Mem.unchanged_on_refl _ _) _)))).
      split; [reflexivity|]. unfold shifting. mapped_read ltac:(apply ClightLocal.step_loop). mapped_seq.
      mapped_read ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
        [eapply eval_Ebinop with (v1 := vi (Zlength rest+1)) (v2 := vi (Zlength rest+1));
          [now apply eval_Etempvar|now apply eval_Etempvar|
           change (Some (Val.of_bool (Int.ltu (Int.repr (Zlength rest+1)) (Int.repr (Zlength rest+1)))) = Some Vfalse);
           unfold Int.ltu; destruct (zlt _ _); [lia|reflexivity]]|reflexivity]).
      mapped_read ltac:(apply ClightLocal.step_break_seq). mapped_read ltac:(apply ClightLocal.step_break_loop1). apply rt1n_refl.
    - destruct (mapped_shift_step _ k _ _ _ _ _ _ _ _ Layout Regs N Image ltac:(lia) ltac:(lia) Writable)
        as (out & mid & More & Gap & W & Keep & Temp & Path).
      destruct (IH (gap+1) out mid ltac:(lia) ltac:(lia) Gap More W) as (last & after & Args & Final & WA & Preserve & Saved & Steps).
      exists last, after. refine (conj Args (conj Final (conj WA (conj _ (conj (eq_trans Saved Temp) (mapped_trans _ _ _ _ _ _ Path _ Steps)))))).
      eapply Mem.unchanged_on_trans; eassumption. }
  assert (Init : shift_regs (PTree.set _next (vi (i+1)) te) b lane x (Zlength rest+1) i).
  { replace (Zlength rest+1) with (Zlength live) by lia. destruct Params as (Buf & Typ & Task).
    repeat split; repeat first [rewrite PTree.gss|rewrite PTree.gso by discriminate]; auto. }
  destruct (Walk (Z.to_nat (Zlength live)) i _ _ ltac:(lia) ltac:(lia) (gap_start _ _ _ _ Slots Range) Init Perm)
    as (out & after & Args & Final & W & Keep & Saved & Path).
  exists out, after. refine (conj Args (conj Final (conj W (conj Keep _)))).
  split; [rewrite Saved; now rewrite PTree.gso by discriminate|].
  unfold marked. get_control. inc_reg _index i Ix. mapped_skip. exact Path.
Qed.
