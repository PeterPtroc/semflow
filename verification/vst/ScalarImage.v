From Coq Require Import Lia List ZArith.
From compcert Require Import Coqlib Clight Maps Memory Values Integers Memdata.

Local Open Scope Z_scope.
Local Transparent Mem.alloc.

(* The empty injection rejects even partial pointer fragments.  This test
   includes padding and never constrains unrelated loader blocks. *)
Definition scalar_image (m : mem) b :=
  Mem.valid_block m b /\ forall ofs,
    let v := ZMap.get ofs (PMap.get b (Mem.mem_contents m)) in
    memval_inject (fun _ => None) v v.

Definition scalar_frame m after := forall b, scalar_image m b -> scalar_image after b.

Lemma fresh_scalar_image m lo hi after b :
  Mem.alloc m lo hi = (after,b) -> scalar_image after b /\ scalar_frame m after.
Proof.
  intro Alloc. split.
  - split; [eapply Mem.valid_new_block; exact Alloc|].
    unfold Mem.alloc in Alloc. inversion Alloc; subst. intro ofs. cbn [Mem.mem_contents].
    rewrite PMap.gss, ZMap.gi. constructor.
  - intros x (Valid & Contents). split; [eapply Mem.valid_block_alloc; eassumption|].
    assert (x <> b) as Apart by (intro E; subst x; exact (Mem.fresh_block_alloc _ _ _ _ _ Alloc Valid)).
    unfold Mem.alloc in Alloc. inversion Alloc; subst. intro ofs. cbn [Mem.mem_contents].
    now rewrite PMap.gso by exact Apart.
Qed.

Lemma stack_scalar_frame ge e m vars e' after :
  alloc_variables ge e m vars e' after -> scalar_frame m after.
Proof.
  induction 1 as [|e m id ty vars middle b e' after Alloc _ IH]; [intros x H; exact H|].
  intros x H. apply IH. exact (proj2 (fresh_scalar_image _ _ _ _ _ Alloc) x H).
Qed.

Lemma release_scalar_frame ranges m after : Mem.free_list m ranges = Some after -> scalar_frame m after.
Proof.
  revert m. induction ranges as [|[[b lo] hi] rest IH]; intros m Free x (Valid & Cells).
  - cbn [Mem.free_list] in Free. injection Free as <-. now split.
  - cbn [Mem.free_list] in Free. destruct (Mem.free m b lo hi) as [mid|] eqn:One; [|discriminate].
    apply (IH mid Free). split; [eapply Mem.valid_block_free_1; eassumption|].
    rewrite (Mem.free_result _ _ _ _ _ One). exact Cells.
Qed.

Local Lemma scalar_patch (c : ZMap.t memval) bytes start :
  list_forall2 (memval_inject (fun _ => None)) bytes bytes ->
  (forall ofs, memval_inject (fun _ => None) (ZMap.get ofs c) (ZMap.get ofs c)) ->
  forall ofs, let v := ZMap.get ofs (Mem.setN bytes start c) in memval_inject (fun _ => None) v v.
Proof.
  intros Values Cells ofs.
  pose proof (Mem.setN_inj (fun _ => True) 0 _ _ _ Values start c c
    ltac:(intros q _; rewrite Z.add_0_r; apply Cells) ofs I) as Patched.
  now rewrite !Z.add_0_r in Patched.
Qed.

Lemma bytes_scalar_frame m b ofs bytes after :
  Mem.storebytes m b ofs bytes = Some after ->
  list_forall2 (memval_inject (fun _ => None)) bytes bytes -> scalar_frame m after.
Proof.
  intros Store Values x (Valid & Cells). split.
  - unfold Mem.valid_block. now rewrite (Mem.nextblock_storebytes _ _ _ _ _ Store).
  - rewrite (Mem.storebytes_mem_contents _ _ _ _ _ Store), PMap.gsspec.
    destruct (peq x b) as [->|]; [now apply scalar_patch|exact Cells].
Qed.

Lemma store_scalar_image ch m b ofs v after x :
  Mem.store ch m b ofs v = Some after ->
  (x = b -> Val.inject (fun _ => None) v v) -> scalar_image m x -> scalar_image after x.
Proof.
  intros Store Value (Valid & Cells). split.
  - unfold Mem.valid_block. now rewrite (Mem.nextblock_store _ _ _ _ _ _ Store).
  - rewrite (Mem.store_mem_contents _ _ _ _ _ _ Store), PMap.gsspec.
    destruct (peq x b) as [->|]; [|exact Cells].
    apply scalar_patch; [apply encode_val_inject, Value; reflexivity|exact Cells].
Qed.

Lemma store_scalar_frame ch m b ofs v after :
  Mem.store ch m b ofs v = Some after -> Val.inject (fun _ => None) v v -> scalar_frame m after.
Proof. intros Store Value x. eapply store_scalar_image; [exact Store|now intros]. Qed.

Definition image_injection (domain : block -> bool) : meminj :=
  fun b => if domain b then Some (b,0) else None.

Theorem scalar_images_inject domain m :
  (forall b, domain b = true -> scalar_image m b) -> Mem.inject (image_injection domain) m m.
Proof.
  intro Image. unfold image_injection. constructor.
  - constructor.
    + intros b t d ofs k p At Perm. destruct (domain b); inversion At; subst. now rewrite Z.add_0_r.
    + intros b t d ch ofs p At _. destruct (domain b); inversion At; subst. apply Z.divide_0_r.
    + intros b ofs t d At _. destruct (domain b) eqn:Selected; inversion At; subst.
      rewrite Z.add_0_r. eapply memval_inject_incr; [exact (proj2 (Image _ Selected) ofs)|].
      intros x y delta Map. discriminate.
  - intros b Invalid. destruct (domain b) eqn:Selected; [|reflexivity].
    contradiction (Invalid (proj1 (Image b Selected))).
  - intros b t d At. destruct (domain b) eqn:Selected; inversion At; subst. exact (proj1 (Image _ Selected)).
  - intros b t d x y z i j Apart At Ax. destruct (domain b), (domain x); inversion At; inversion Ax; subst; auto.
  - intros b t d ofs At _. destruct (domain b); inversion At; subst. pose proof (Ptrofs.unsigned_range_2 ofs). lia.
  - intros b ofs t d k p At Perm. destruct (domain b); inversion At; subst. left. now rewrite Z.add_0_r in Perm.
Qed.
