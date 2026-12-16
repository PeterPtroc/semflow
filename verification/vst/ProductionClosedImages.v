From Coq Require Import Bool List Lia PArith ZArith.
From compcert Require Import Coqlib Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightProjection ScalarImage.

Local Open Scope Z_scope.

(* Closure is needed only for readable bytes of represented blocks.
   In particular the loader's unrelated blocks need not self-inject. *)
Definition closed_block (d : block -> bool) m b := Mem.valid_block m b /\
  forall z a ofs q i, Mem.perm m b z Cur Readable ->
    ZMap.get z (PMap.get b (Mem.mem_contents m)) = Fragment (Vptr a ofs) q i -> d a = true.

Lemma scalar_closed_block d m b : scalar_image m b -> closed_block d m b.
Proof.
  intros (Valid & Contents). split; [exact Valid|]. intros z a ofs q i _ At.
  specialize (Contents z). cbn zeta in Contents. rewrite At in Contents. inversion Contents; subst.
  match goal with V : Val.inject _ (Vptr _ _) _ |- _ => inversion V; discriminate end.
Qed.

Lemma closed_unchanged d m b after P : Mem.unchanged_on P m after ->
  (forall z, P b z) -> closed_block d m b -> closed_block d after b.
Proof.
  intros Same All (Valid & Contents). split.
  - unfold Mem.valid_block in *. eapply Pos.lt_le_trans; [exact Valid|exact (Mem.unchanged_on_nextblock _ _ _ Same)].
  - intros z a ofs q i Read Cell. apply (Mem.unchanged_on_perm _ _ _ Same _ _ _ _ (All z) Valid) in Read.
    rewrite (Mem.unchanged_on_contents _ _ _ Same _ _ (All z) Read) in Cell. eapply Contents; eassumption.
Qed.

Lemma image_blockwise d : blockwise (image_injection d).
Proof.
  unfold blockwise, image_injection. split.
  - intros b t delta At. destruct (d b); congruence.
  - intros b a t At Other. destruct (d b), (d a); congruence.
Qed.

Lemma image_pointer d a ofs : d a = true -> Val.inject (image_injection d) (Vptr a ofs) (Vptr a ofs).
Proof.
  intro Selected. eapply Val.inject_ptr with (delta:=0); [unfold image_injection; now rewrite Selected|].
  symmetry. apply Ptrofs.add_zero.
Qed.

Theorem closed_images_inject d m :
  (forall b, d b = true -> closed_block d m b) -> Mem.inject (image_injection d) m m.
Proof.
  intro Image. constructor.
  - constructor.
    + intros b t delta z k p At Perm. unfold image_injection in At. destruct (d b); inversion At; subst. now rewrite Z.add_0_r.
    + intros b t delta ch z p At _. unfold image_injection in At. destruct (d b); inversion At; subst. apply Z.divide_0_r.
    + intros b z t delta At Read. unfold image_injection in At. destruct (d b) eqn:Selected; inversion At; subst t delta.
      rewrite Z.add_0_r. destruct (ZMap.get z (PMap.get b (Mem.mem_contents m))) as [|byte|v q i] eqn:Cell; constructor.
      destruct v; try constructor. apply image_pointer. eapply (proj2 (Image b Selected)); eassumption.
  - intros b Invalid. unfold image_injection. destruct (d b) eqn:Selected; [|reflexivity].
    contradiction (Invalid (proj1 (Image b Selected))).
  - intros b t delta At. unfold image_injection in At. destruct (d b) eqn:Selected; inversion At; subst. exact (proj1 (Image _ Selected)).
  - intros b t delta x y e i j Apart At Ax. unfold image_injection in At, Ax.
    destruct (d b), (d x); inversion At; inversion Ax; subst; auto.
  - intros b t delta ofs At _. unfold image_injection in At. destruct (d b); inversion At; subst.
    pose proof (Ptrofs.unsigned_range_2 ofs). lia.
  - intros b z t delta k p At Perm. unfold image_injection in At. destruct (d b); inversion At; subst.
    left. now rewrite Z.add_0_r in Perm.
Qed.
