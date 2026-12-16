From Coq Require Import List PArith ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values Memdata Memory.

Local Open Scope Z_scope.

(* The child keeps references to inherited common objects. This condition
   excludes pointers from retained blocks into the child's private copies. *)
Definition retained_pointers_closed (private : block -> bool) (snapshot : mem) : Prop :=
  forall b ofs dest idx q i,
    private b = false -> Mem.perm snapshot b ofs Cur Readable ->
    ZMap.get ofs (PMap.get b (Mem.mem_contents snapshot)) = Fragment (Vptr dest idx) q i ->
    private dest = false.

Definition mapped_private (private : block -> bool) (snapshot : mem) (parent : meminj) :=
  forall b, private b = true -> Mem.valid_block snapshot b -> parent b <> None.

Definition retained_images_closed (private : block -> bool) (snapshot : mem) (parent : meminj) :=
  forall b ofs dest idx q i,
    parent b <> None -> private b = false -> Mem.perm snapshot b ofs Cur Readable ->
    ZMap.get ofs (PMap.get b (Mem.mem_contents snapshot)) = Fragment (Vptr dest idx) q i ->
    private dest = false.

Definition fresh_child_block (common : mem) (b : block) : block :=
  (Mem.nextblock common + b)%positive.

Definition child_injection snapshot common (private : block -> bool) (parent : meminj) : meminj :=
  fun b =>
    if private b then
      if plt b (Mem.nextblock snapshot) then Some (fresh_child_block common b, 0) else None
    else parent b.

Local Lemma allocated_blocks_spec (m : mem) b :
  In b (map Pos.of_succ_nat (seq 0 (Nat.pred (Pos.to_nat (Mem.nextblock m))))) <->
  Mem.valid_block m b.
Proof.
  unfold Mem.valid_block, Plt. rewrite Pos2Nat.inj_lt, in_map_iff.
  split.
  - intros (n & <- & Inside). apply in_seq in Inside. rewrite SuccNat2Pos.id_succ.
    pose proof (Pos2Nat.is_pos (Mem.nextblock m)). lia.
  - intros Before. exists (Nat.pred (Pos.to_nat b)).
    pose proof (Pos2Nat.is_pos b). pose proof (Pos2Nat.is_pos (Mem.nextblock m)).
    split.
    + apply Pos2Nat.inj. rewrite SuccNat2Pos.id_succ. lia.
    + apply in_seq. lia.
Qed.

Local Definition rename_fragment (j : meminj) (v : memval) : memval :=
  match v with
  | Fragment (Vptr b ofs) q i =>
      match j b with
      | Some (target, delta) => Fragment (Vptr target (Ptrofs.add ofs (Ptrofs.repr delta))) q i
      | None => Undef
      end
  | _ => v
  end.

Local Lemma rename_fragment_inject j v :
  (forall b ofs q i, v = Fragment (Vptr b ofs) q i -> j b <> None) ->
  memval_inject j v (rename_fragment j v).
Proof.
  intro Mapped. destruct v as [|n|w q i]; try solve [constructor].
  destruct w as [| | | | |b ofs]; cbn [rename_fragment]; try solve [constructor; constructor].
  destruct (j b) as [[dst delta]|] eqn:Block.
  - constructor. eapply Val.inject_ptr; [exact Block | reflexivity].
  - exfalso. exact (Mapped b ofs q i eq_refl Block).
Qed.

Local Lemma retain_fragment_inject j j' v w :
  memval_inject j v w ->
  (forall b ofs q i, v = Fragment (Vptr b ofs) q i -> j' b = j b) ->
  memval_inject j' v w.
Proof.
  intros Injected Keep.
  destruct Injected as [|v1 v2 q i Val|]; [constructor | | constructor].
  constructor. destruct Val as [| | | |b ofs b' ofs' delta Mapped Offset|]; try solve [constructor].
  eapply Val.inject_ptr with (delta := delta).
  - rewrite (Keep b ofs q i eq_refl). exact Mapped.
  - exact Offset.
Qed.

Local Definition install_blocks {A} common (private : block -> bool) (copy : block -> A)
    (blocks : list block) (original : PMap.t A) :=
  fold_right (fun b t => if private b then PMap.set (fresh_child_block common b) (copy b) t else t)
    original blocks.

Local Lemma install_blocks_get {A} common private (copy : block -> A) blocks table dst :
  PMap.get dst (install_blocks common private copy blocks table) = PMap.get dst table \/
  exists b, In b blocks /\ private b = true /\ dst = fresh_child_block common b /\
    PMap.get dst (install_blocks common private copy blocks table) = copy b.
Proof.
  induction blocks as [|b rest IH]; [now left |].
  cbn [install_blocks fold_right]. destruct (private b) eqn:Copy.
  - rewrite PMap.gsspec. destruct (peq dst (fresh_child_block common b)) as [Here|There].
    + right. exists b. split; [now left |]. split; [exact Copy |]. split; [exact Here | reflexivity].
    + destruct IH as [Same | (src & Inside & Selected & Target & Cell)]; [now left |].
      right. exists src. split; [now right |]. auto.
  - destruct IH as [Same | (src & Inside & Selected & Target & Cell)]; [now left |].
    right. exists src. split; [now right |]. auto.
Qed.

Local Lemma install_blocks_selected {A} common private (copy : block -> A) blocks table b :
  In b blocks -> private b = true ->
  PMap.get (fresh_child_block common b) (install_blocks common private copy blocks table) = copy b.
Proof.
  induction blocks as [|a rest IH]; [contradiction |].
  cbn [install_blocks fold_right]. intros [->|Inside] Selected.
  - rewrite Selected, PMap.gss. reflexivity.
  - destruct (private a) eqn:Copy; [|exact (IH Inside Selected)].
    rewrite PMap.gsspec. destruct (peq (fresh_child_block common b) (fresh_child_block common a)) as [Same|Other].
    + unfold fresh_child_block in Same. now apply Pos.add_reg_l in Same as ->.
    + exact (IH Inside Selected).
Qed.

Local Lemma fresh_child_block_after common b : Plt (Mem.nextblock common) (fresh_child_block common b).
Proof. apply Pos.lt_add_r. Qed.

Local Lemma install_blocks_old {A} common private (copy : block -> A) blocks table dst :
  Mem.valid_block common dst ->
  PMap.get dst (install_blocks common private copy blocks table) = PMap.get dst table.
Proof.
  intro Old. destruct (install_blocks_get common private copy blocks table dst) as [Same | (b & _ & _ & -> & _)]; [exact Same |].
  exfalso. exact (Pos.lt_irrefl _ (Pos.lt_trans _ _ _ (fresh_child_block_after common b) Old)).
Qed.

Local Lemma extend_with_private_blocks snapshot common private j :
  exists enlarged,
    Ple (Mem.nextblock common) (Mem.nextblock enlarged) /\
    (forall b, Mem.valid_block common b ->
      PMap.get b (Mem.mem_access enlarged) = PMap.get b (Mem.mem_access common) /\
      PMap.get b (Mem.mem_contents enlarged) = PMap.get b (Mem.mem_contents common)) /\
    forall b, private b = true -> Mem.valid_block snapshot b ->
      Mem.valid_block enlarged (fresh_child_block common b) /\
      PMap.get (fresh_child_block common b) (Mem.mem_access enlarged) = PMap.get b (Mem.mem_access snapshot) /\
      PMap.get (fresh_child_block common b) (Mem.mem_contents enlarged) =
        ZMap.map (rename_fragment j) (PMap.get b (Mem.mem_contents snapshot)).
Proof.
  set (blocks := map Pos.of_succ_nat (seq 0 (Nat.pred (Pos.to_nat (Mem.nextblock snapshot))))).
  set (cut := fresh_child_block common (Mem.nextblock snapshot)).
  set (read_access := fun b => PMap.get b (Mem.mem_access snapshot)).
  set (read_contents := fun b => ZMap.map (rename_fragment j) (PMap.get b (Mem.mem_contents snapshot))).
  assert (forall b, In b blocks -> Plt (fresh_child_block common b) cut) as InCut.
  { intros b InBlocks. unfold cut, fresh_child_block, Plt. apply Pos.add_lt_mono_l.
    apply (allocated_blocks_spec snapshot b). exact InBlocks. }
  assert (forall b ofs, Mem.perm_order''
    (PMap.get b (install_blocks common private read_access blocks (Mem.mem_access common)) ofs Max)
    (PMap.get b (install_blocks common private read_access blocks (Mem.mem_access common)) ofs Cur)) as Access.
  { intros b ofs. destruct (install_blocks_get common private read_access blocks (Mem.mem_access common) b)
      as [Same | (src & _ & _ & _ & Cell)].
    - rewrite Same. apply Mem.access_max.
    - rewrite Cell. apply Mem.access_max. }
  assert (forall b ofs k, ~Plt b cut ->
    PMap.get b (install_blocks common private read_access blocks (Mem.mem_access common)) ofs k = None) as NoAccess.
  { intros b ofs k Outside. destruct (install_blocks_get common private read_access blocks (Mem.mem_access common) b)
      as [Same | (src & Inside & _ & -> & _)]; [|now contradiction (InCut src Inside)].
    rewrite Same. apply Mem.nextblock_noaccess. intro Before. apply Outside.
    eapply Pos.lt_trans; [exact Before | apply fresh_child_block_after]. }
  assert (forall b, fst (PMap.get b (install_blocks common private read_contents blocks (Mem.mem_contents common))) = Undef) as Default.
  { intro b. destruct (install_blocks_get common private read_contents blocks (Mem.mem_contents common) b)
      as [Same | (src & _ & _ & _ & Cell)].
    - rewrite Same. apply Mem.contents_default.
    - rewrite Cell. unfold read_contents. change (rename_fragment j (fst (PMap.get src (Mem.mem_contents snapshot))) = Undef).
      rewrite Mem.contents_default. reflexivity. }
  exists (Mem.mkmem (install_blocks common private read_contents blocks (Mem.mem_contents common))
    (install_blocks common private read_access blocks (Mem.mem_access common)) cut Access NoAccess Default).
  split; [apply Pos.lt_le_incl, fresh_child_block_after |]. split.
  - intros b Old. split; now apply install_blocks_old.
  - intros b Selected Valid. assert (In b blocks) as Inside by now apply allocated_blocks_spec.
    split; [exact (InCut b Inside) |]. split.
    + exact (install_blocks_selected common private read_access blocks (Mem.mem_access common) b Inside Selected).
    + exact (install_blocks_selected common private read_contents blocks (Mem.mem_contents common) b Inside Selected).
Qed.

Local Lemma preserved_target_memory m m' :
  Ple (Mem.nextblock m) (Mem.nextblock m') ->
  (forall b, Mem.valid_block m b ->
    PMap.get b (Mem.mem_access m') = PMap.get b (Mem.mem_access m) /\
    PMap.get b (Mem.mem_contents m') = PMap.get b (Mem.mem_contents m)) ->
  forall j source, Mem.inject j source m -> Mem.inject j source m'.
Proof.
  intros Next Keep j source Injected.
  destruct Injected as [Memory Unmapped Valid NoOverlap Representable Inverse].
  constructor; try assumption.
  - constructor.
    + intros b t delta ofs k p Map Perm. unfold Mem.perm in *.
      rewrite (proj1 (Keep t (Valid _ _ _ Map))). eapply Mem.mi_perm; eassumption.
    + eapply Mem.mi_align; exact Memory.
    + intros b ofs t delta Map At. rewrite (proj2 (Keep t (Valid _ _ _ Map))).
      eapply Mem.mi_memval; eassumption.
  - intros b t delta Map. eapply Pos.lt_le_trans; [exact (Valid _ _ _ Map) | exact Next].
  - intros b ofs t delta k p Map Perm. unfold Mem.perm in Perm.
    rewrite (proj1 (Keep t (Valid _ _ _ Map))) in Perm. exact (Inverse _ _ _ _ _ _ Map Perm).
Qed.

(* Unmapped loader storage need not be well-defined. Only the selected
   blocks and the pointers from retained images matter to this copy. *)
Theorem copy_mapped_private_blocks_inject snapshot common (private : block -> bool) parent :
  Mem.inject parent snapshot common ->
  mapped_private private snapshot parent -> retained_images_closed private snapshot parent ->
  exists enlarged,
    (forall f m, Mem.inject f m common -> Mem.inject f m enlarged) /\
    Mem.inject (child_injection snapshot common private parent) snapshot enlarged.
Proof.
  intros Parent Total Closed.
  set (child := child_injection snapshot common private parent).
  destruct (extend_with_private_blocks snapshot common private child) as (enlarged & Next & Keep & Copied).
  exists enlarged. split; [now apply preserved_target_memory |].
  assert (forall b, private b = false -> child b = parent b) as Retained.
  { intros b Select. unfold child, child_injection. now rewrite Select. }
  assert (forall b, private b = true -> Mem.valid_block snapshot b ->
    child b = Some (fresh_child_block common b, 0)) as Private.
  { intros b Select Valid. unfold child, child_injection. rewrite Select. now apply pred_dec_true. }
  assert (forall b, ~Mem.valid_block snapshot b -> child b = None) as Unmapped.
  { intros b NotValid. unfold child, child_injection. destruct (private b);
      [now apply pred_dec_false | exact (Mem.mi_freeblocks _ _ _ Parent b NotValid)]. }
  assert (forall b dst delta, parent b = Some (dst, delta) -> child b <> None) as ChildMapped.
  { intros b dst delta At. destruct (private b) eqn:Select.
    - rewrite (Private b Select (Mem.valid_block_inject_1 _ _ _ _ _ _ At Parent)). discriminate.
    - rewrite (Retained b Select), At. discriminate. }
  assert (forall b t delta, child b = Some (t, delta) ->
    (private b = false /\ parent b = Some (t, delta)) \/
    (private b = true /\ Mem.valid_block snapshot b /\ t = fresh_child_block common b /\ delta = 0)) as Image.
  { intros b t delta Map. destruct (private b) eqn:Select.
    - destruct (plt b (Mem.nextblock snapshot)) as [Valid|Invalid]; [|rewrite (Unmapped b Invalid) in Map; discriminate].
      rewrite (Private b Select Valid) in Map. inversion Map. auto.
    - rewrite (Retained b Select) in Map. auto. }
  pose proof (preserved_target_memory _ _ Next Keep _ _ Parent) as Parent'.
  constructor.
  - constructor.
    + intros b t delta ofs k p Map Perm. destruct (Image _ _ _ Map) as [(_ & InParent) | (Selected & Valid & -> & ->)].
      * eapply Mem.perm_inject; eassumption.
      * unfold Mem.perm in *. rewrite Z.add_0_r, (proj1 (proj2 (Copied b Selected Valid))). exact Perm.
    + intros b t delta chunk ofs p Map Range. destruct (Image _ _ _ Map) as [(_ & InParent) | (_ & _ & _ & ->)].
      * eapply Mem.mi_align; [exact (Mem.mi_inj _ _ _ Parent') | exact InParent | exact Range].
      * apply Z.divide_0_r.
    + intros b ofs t delta Map Access. destruct (Image _ _ _ Map) as [(Selected & InParent) | (Selected & Valid & -> & ->)].
      * eapply retain_fragment_inject.
        -- eapply Mem.mi_memval; [exact (Mem.mi_inj _ _ _ Parent') | exact InParent | exact Access].
        -- intros dest idx q i At. apply Retained. exact (Closed b ofs dest idx q i ltac:(congruence) Selected Access At).
      * rewrite Z.add_0_r, (proj2 (proj2 (Copied b Selected Valid))), ZMap.gmap.
        apply rename_fragment_inject. intros dest idx q i At.
        (* The parent injection already maps each pointer in a readable cell. *)
        destruct (parent b) as [[image disp]|] eqn:Mapped; [|contradiction (Total b Selected Valid Mapped)].
        pose proof (Mem.mi_memval _ _ _ (Mem.mi_inj _ _ _ Parent) _ _ _ _ Mapped Access) as Cell.
        rewrite At in Cell. inversion Cell; subst.
        match goal with V : Val.inject parent (Vptr dest idx) _ |- _ =>
          inversion V; subst; eapply ChildMapped; eassumption
        end.
  - exact Unmapped.
  - intros b t delta Map. destruct (Image _ _ _ Map) as [(_ & InParent) | (Selected & Valid & -> & ->)].
    + eapply Mem.mi_mappedblocks; eassumption.
    + exact (proj1 (Copied b Selected Valid)).
  - intros b1 t1 d1 b2 t2 d2 ofs1 ofs2 Different M1 M2 Perm1 Perm2.
    destruct (Image _ _ _ M1) as [(_ & A) | (_ & _ & -> & ->)];
      destruct (Image _ _ _ M2) as [(_ & B) | (_ & _ & -> & ->)].
    + eapply Mem.mi_no_overlap; eassumption.
    + left. intro Eq. subst t1.
      pose proof (Mem.mi_mappedblocks _ _ _ Parent _ _ _ A) as Old.
      exact (Pos.lt_irrefl _ (Pos.lt_trans _ _ _ (fresh_child_block_after common b2) Old)).
    + left. intro Eq. subst t2.
      pose proof (Mem.mi_mappedblocks _ _ _ Parent _ _ _ B) as Old.
      exact (Pos.lt_irrefl _ (Pos.lt_trans _ _ _ (fresh_child_block_after common b1) Old)).
    + left. intro Eq. apply Different. unfold fresh_child_block in Eq. now apply Pos.add_reg_l in Eq.
  - intros b t delta ofs Map Range. destruct (Image _ _ _ Map) as [(_ & InParent) | (_ & _ & _ & ->)].
    + eapply Mem.mi_representable; eassumption.
    + rewrite Z.add_0_r. split; [lia | apply Ptrofs.unsigned_range_2].
  - intros b ofs t delta k p Map Perm. destruct (Image _ _ _ Map) as [(_ & InParent) | (Selected & Valid & -> & ->)].
    + eapply Mem.mi_perm_inv; eassumption.
    + left. unfold Mem.perm in *. rewrite Z.add_0_r, (proj1 (proj2 (Copied b Selected Valid))) in Perm. exact Perm.
Qed.

Theorem copy_private_blocks_inject snapshot common (private : block -> bool) parent :
  Mem.inject parent snapshot common ->
  (forall b, Mem.valid_block snapshot b -> parent b <> None) ->
  retained_pointers_closed private snapshot ->
  exists enlarged,
    (forall f m, Mem.inject f m common -> Mem.inject f m enlarged) /\
    Mem.inject (child_injection snapshot common private parent) snapshot enlarged.
Proof.
  intros Parent Total Closed. apply copy_mapped_private_blocks_inject; [exact Parent| |].
  - intros b _. apply Total.
  - intros b ofs dest idx q i _. apply Closed.
Qed.

Theorem child_private_image_is_fresh snapshot common private parent b :
  private b = true -> Mem.valid_block snapshot b ->
  child_injection snapshot common private parent b = Some (fresh_child_block common b, 0) /\
  forall f m src delta, Mem.inject f m common -> f src <> Some (fresh_child_block common b, delta).
Proof.
  intros Selected Valid. split.
  - unfold child_injection. rewrite Selected. now apply pred_dec_true.
  - intros f m src delta Injected At.
    pose proof (Mem.mi_mappedblocks _ _ _ Injected _ _ _ At) as Old.
    exact (Pos.lt_irrefl _ (Pos.lt_trans _ _ _ (fresh_child_block_after common b) Old)).
Qed.
