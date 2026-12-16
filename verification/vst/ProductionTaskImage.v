From Coq Require Import Lia ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
Local Open Scope Z_scope.

(* The same four scalar transfers cover enqueue, dequeue and the in-place
   shift of two disjoint slots. Offsets here are byte offsets, before repr. *)
Definition task_image m b z id kind value owner :=
  Mem.load Mint64 m b (z+0) = Some (Vptr id Ptrofs.zero) /\
  Mem.load Mint32 m b (z+8) = Some (Vint (Int.repr kind)) /\
  Mem.load Mint32 m b (z+12) = Some (Vint (Int.repr value)) /\
  Mem.load Mint64 m b (z+16) = Some (Vlong (Int64.repr owner)).

Definition task_stores m b z id kind value owner after := exists a c d,
  Mem.store Mint64 m b (z+0) (Vptr id Ptrofs.zero) = Some a /\
  Mem.store Mint32 a b (z+8) (Vint (Int.repr kind)) = Some c /\
  Mem.store Mint32 c b (z+12) (Vint (Int.repr value)) = Some d /\
  Mem.store Mint64 d b (z+16) (Vlong (Int64.repr owner)) = Some after.

Definition away_from b z len (other : block) pos := other <> b \/ pos < z \/ z + len <= pos.

Lemma task_stores_exist m b z id kind value owner :
  Mem.range_perm m b z (z+24) Cur Writable -> (8 | z) ->
  exists after, task_stores m b z id kind value owner after.
Proof.
  intros Perm [q Eq].
  assert (W0 : Mem.valid_access m Mint64 b (z+0) Writable).
  { split; [intros p R; apply Perm; cbn in R; lia|exists q; cbn; lia]. }
  assert (W8 : Mem.valid_access m Mint32 b (z+8) Writable).
  { split; [intros p R; apply Perm; cbn in R; lia|exists (2*q+2); cbn [align_chunk]; lia]. }
  assert (W12 : Mem.valid_access m Mint32 b (z+12) Writable).
  { split; [intros p R; apply Perm; cbn in R; lia|exists (2*q+3); cbn [align_chunk]; lia]. }
  assert (W16 : Mem.valid_access m Mint64 b (z+16) Writable).
  { split; [intros p R; apply Perm; cbn in R; lia|exists (q+2); cbn [align_chunk]; lia]. }
  destruct (Mem.valid_access_store _ _ _ _ (Vptr id Ptrofs.zero) W0) as (a & A).
  pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ A) as KeepA.
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr kind)) (KeepA _ _ _ _ W8)) as (c & C).
  pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ C) as KeepC.
  destruct (Mem.valid_access_store _ _ _ _ (Vint (Int.repr value)) (KeepC _ _ _ _ (KeepA _ _ _ _ W12))) as (d & D).
  pose proof (Mem.store_valid_access_1 _ _ _ _ _ _ D) as KeepD.
  destruct (Mem.valid_access_store _ _ _ _ (Vlong (Int64.repr owner))
    (KeepD _ _ _ _ (KeepC _ _ _ _ (KeepA _ _ _ _ W16)))) as (last & Last).
  exists last, a, c, d. auto.
Qed.

Theorem task_stores_effect m b z id kind value owner after :
  task_stores m b z id kind value owner after ->
  task_image after b z id kind value owner /\ Mem.unchanged_on (away_from b z 24) m after /\
  (forall ch x p r, Mem.valid_access m ch x p r -> Mem.valid_access after ch x p r).
Proof.
  intros (a & c & d & A & C & D & Last). split.
  - repeat split;
      repeat first [rewrite (Mem.load_store_same _ _ _ _ _ _ Last) | rewrite (Mem.load_store_same _ _ _ _ _ _ D)
        | rewrite (Mem.load_store_same _ _ _ _ _ _ C) | rewrite (Mem.load_store_same _ _ _ _ _ _ A)
        | rewrite (Mem.load_store_other _ _ _ _ _ _ Last) by (cbn [size_chunk]; lia)
        | rewrite (Mem.load_store_other _ _ _ _ _ _ D) by (cbn [size_chunk]; lia)
        | rewrite (Mem.load_store_other _ _ _ _ _ _ C) by (cbn [size_chunk]; lia)]; reflexivity.
  - split.
    + eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact A|]|];
        [unfold away_from; cbn [size_chunk]; intros; lia|].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact C|]|];
        [unfold away_from; cbn [size_chunk]; intros; lia|].
      eapply Mem.unchanged_on_trans; [eapply Mem.store_unchanged_on; [exact D|]|];
        [unfold away_from; cbn [size_chunk]; intros; lia|].
      eapply Mem.store_unchanged_on; [exact Last|unfold away_from; cbn [size_chunk]; intros; lia].
    + intros ch x p r W. eapply Mem.store_valid_access_1; [exact Last|]. eapply Mem.store_valid_access_1; [exact D|].
      eapply Mem.store_valid_access_1; [exact C|]. eapply Mem.store_valid_access_1; eassumption.
Qed.

Lemma keep_task_image m m' b z id kind value owner P :
  Mem.unchanged_on P m m' -> (forall p, z <= p < z+24 -> P b p) ->
  task_image m b z id kind value owner -> task_image m' b z id kind value owner.
Proof.
  intros Kept Range (Id & Kind & Value & Owner). repeat split;
    (eapply Mem.load_unchanged_on; [exact Kept|intros; apply Range; cbn [size_chunk] in *; lia|assumption]).
Qed.
