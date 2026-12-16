From Coq Require Import List.
From compcert Require Import Clight Cop Memory Values.
From SemFlow Require Import ProcessCore.
From SemFlow Require ClightLocal ClightProjection.

Local Lemma stack_keeps_blocks ranges m after b :
  Mem.free_list m ranges = Some after -> Mem.valid_block m b -> Mem.valid_block after b.
Proof.
  revert m. induction ranges as [|[[slot lo] hi] rest IH]; intros m Free Live; cbn in Free.
  - now injection Free as <-.
  - destruct (Mem.free m slot lo hi) as [mid|] eqn:One; [|discriminate].
    eapply IH; [exact Free|eapply Mem.valid_block_free_1; eassumption].
Qed.

(* Block identity survives release; access permissions need a separate frame. *)
Lemma ordinary_keeps_blocks ge c d : ClightLocal.ordinary_step ge c d ->
  forall b, Mem.valid_block (state_mem c) b -> Mem.valid_block (state_mem d) b.
Proof.
  destruct 1; intros target Live; cbn [state_mem] in *; try exact Live;
    try solve [eapply stack_keeps_blocks; eassumption].
  - match goal with Assign : assign_loc _ _ _ _ _ _ _ _ |- _ => destruct Assign end;
      try match goal with Store : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion Store; subst end;
      unfold Mem.valid_block; match goal with
      | Store : Mem.storev _ _ (Vptr _ _) _ = _ |- _ =>
        cbn [Mem.storev] in Store; now rewrite (Mem.nextblock_store _ _ _ _ _ _ Store)
      | Store : Mem.storebytes _ _ _ _ = _ |- _ => now rewrite (Mem.nextblock_storebytes _ _ _ _ _ Store)
      end.
  - eapply Mem.valid_block_unchanged_on with (P := fun _ _ => True);
      [eapply ClightProjection.entry_keeps_old_bytes; eassumption|exact Live].
Qed.
