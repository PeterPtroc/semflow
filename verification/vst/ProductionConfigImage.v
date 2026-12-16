From Coq Require Import Bool List PArith ZArith.
From compcert Require Import Clight Coqlib Integers Maps Memdata Memory Values.
From SemFlow Require Import ProductionClosedImages ScalarImage.

Local Open Scope Z_scope.

(* An effect describes only new pointer fragments. A freed byte no longer
   has a read permission and need not be included in the image. *)
Definition image_frame m after := forall d b, closed_block d m b -> closed_block d after b.

Lemma image_enlarge (d d' : block -> bool) m b :
  (forall a, d a = true -> d' a = true) -> closed_block d m b -> closed_block d' m b.
Proof.
  intros More (Live & Cells). split; [exact Live|]. intros. apply More. eapply Cells; eassumption.
Qed.

Lemma image_join m mid after : image_frame m mid -> image_frame mid after -> image_frame m after.
Proof. intros Left Right d b Before. now apply Right, Left. Qed.

Lemma image_allocate m lo hi after a : Mem.alloc m lo hi = (after,a) -> image_frame m after.
Proof.
  intros Alloc d b Before. eapply closed_unchanged with (P:=fun _ _ => True);
    [eapply Mem.alloc_unchanged_on; exact Alloc|now intros|exact Before].
Qed.

Lemma image_stack ge e m vars e' after : alloc_variables ge e m vars e' after -> image_frame m after.
Proof.
  induction 1 as [|e m id ty vars mid b e' after Alloc _ IH]; [intros d b H; exact H|].
  eapply image_join; [eapply image_allocate; exact Alloc|exact IH].
Qed.

Lemma image_free m a lo hi after : Mem.free m a lo hi = Some after -> image_frame m after.
Proof.
  intros Free d b (Live & Cells). split; [eapply Mem.valid_block_free_1; eassumption|].
  intros z x ofs q i Read Cell. rewrite (Mem.free_result _ _ _ _ _ Free) in Cell.
  eapply Cells; [eapply Mem.perm_free_3; eassumption|exact Cell].
Qed.

Lemma image_release ranges m after : Mem.free_list m ranges = Some after -> image_frame m after.
Proof.
  revert m. induction ranges as [|[[a lo] hi] rest IH]; intros m Free; cbn [Mem.free_list] in Free.
  - injection Free as <-. intros d b H; exact H.
  - destruct (Mem.free m a lo hi) as [mid|] eqn:One; [|discriminate Free].
    eapply image_join; [eapply image_free; exact One|now apply IH].
Qed.

Local Lemma image_patch d m b bytes start z :
  closed_block d m b -> list_forall2 (memval_inject (image_injection d)) bytes bytes ->
  Mem.perm m b z Cur Readable ->
  let v := ZMap.get z (Mem.setN bytes start (PMap.get b (Mem.mem_contents m))) in
  forall a ofs q i, v = Fragment (Vptr a ofs) q i -> d a = true.
Proof.
  intros (_ & Cells) Values Read. set (c := PMap.get b (Mem.mem_contents m)) in *.
  assert (Before : forall w, Mem.perm m b w Cur Readable ->
      memval_inject (image_injection d) (ZMap.get w c) (ZMap.get (w+0) c)).
  { intros w Perm. rewrite Z.add_0_r. destruct (ZMap.get w c) as [|byte|v q i] eqn:Cell; constructor.
    destruct v; try constructor. apply image_pointer. eapply Cells; eassumption. }
  pose proof (Mem.setN_inj (fun w => Mem.perm m b w Cur Readable) 0 _ _ _ Values start c c Before z Read) as Patch.
  rewrite !Z.add_0_r in Patch. cbn zeta. intros a ofs q i Cell. rewrite Cell in Patch. inversion Patch; subst.
  match goal with V : Val.inject _ (Vptr _ _) _ |- _ => inversion V; subst end.
  unfold image_injection in *. destruct (d a); congruence.
Qed.

Lemma image_store d ch m a start v after b : Mem.store ch m a start v = Some after ->
  (b = a -> Val.inject (image_injection d) v v) -> closed_block d m b -> closed_block d after b.
Proof.
  intros Store Value Before. split.
  - unfold Mem.valid_block. rewrite (Mem.nextblock_store _ _ _ _ _ _ Store). exact (proj1 Before).
  - intros z x ofs q i Read Cell. apply (Mem.perm_store_2 _ _ _ _ _ _ Store) in Read.
    rewrite (Mem.store_mem_contents _ _ _ _ _ _ Store), PMap.gsspec in Cell.
    destruct (peq b a) as [->|]; [|eapply (proj2 Before); eassumption].
    eapply (image_patch _ _ _ _ start _ Before); [apply encode_val_inject, Value; reflexivity|exact Read|exact Cell].
Qed.

Lemma image_scalar_store ch m a start v after : Mem.store ch m a start v = Some after ->
  Val.inject (fun _ => None) v v -> image_frame m after.
Proof.
  intros Store Scalar d b Before. eapply image_store; [exact Store| |exact Before].
  intro. destruct v; try constructor. inversion Scalar; discriminate.
Qed.

Lemma image_storebytes m a start bytes after : Mem.storebytes m a start bytes = Some after ->
  list_forall2 (memval_inject (fun _ => None)) bytes bytes -> image_frame m after.
Proof.
  intros Store Values d b Before. split.
  - unfold Mem.valid_block. rewrite (Mem.nextblock_storebytes _ _ _ _ _ Store). exact (proj1 Before).
  - intros z x ofs q i Read Cell. apply (Mem.perm_storebytes_2 _ _ _ _ _ Store) in Read.
    rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Store), PMap.gsspec in Cell.
    destruct (peq b a) as [->|]; [|eapply (proj2 Before); eassumption].
    eapply (image_patch _ _ _ bytes start _ Before); [|exact Read|exact Cell].
    eapply list_forall2_imply; [exact Values|]. intros u v _ _ H. eapply memval_inject_incr; [exact H|].
    intros u' v' delta Map. discriminate Map.
Qed.

(* Committing one task may introduce the copied identifier into cfg.
   This also protects every old text block different from cfg. *)
Definition image_publish cfg id m after := forall d b,
  (b = cfg -> d id = true) -> closed_block d m b -> closed_block d after b.

Lemma image_publish_store cfg id ch m start ofs after :
  Mem.store ch m cfg start (Vptr id ofs) = Some after -> image_publish cfg id m after.
Proof.
  intros Store d b Allowed Before. eapply image_store; [exact Store| |exact Before].
  intro Eq. apply image_pointer. now apply Allowed.
Qed.

Lemma image_publish_join cfg id m mid after :
  image_publish cfg id m mid -> image_frame mid after -> image_publish cfg id m after.
Proof. intros Left Right d b Allowed Before. apply Right. now apply Left. Qed.
