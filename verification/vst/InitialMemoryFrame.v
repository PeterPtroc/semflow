From Coq Require Import Lia List.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import initial_world juicy_base juicy_mem juicy_mem_lemmas
  mapsto_memory_block own res_predicates rmaps_lemmas.
From compcert Require Import Memdata Maps.
From SemFlow Require Import ConfigAllocation.
From SemFlow Require ConfigLibc WritevMemory.

Import ListNotations.
Local Transparent mpred Nveric Sveric memory_block.
Local Transparent Mem.loadbytes.

(* Separate the bytes of a real CompCert memory from the ghost state. *)
Definition value_resource sh value :=
  match readable_share_dec sh with
  | left Read => YES sh Read (VAL value) NoneP
  | right Unread => NO sh Unread
  end.

Local Lemma value_resource_approx n sh value :
  resource_fmap (approx n) (approx n) (value_resource sh value) = value_resource sh value.
Proof. unfold value_resource. destruct (readable_share_dec sh); reflexivity. Qed.

Local Lemma value_resource_join a b c value :
  join a b c -> join (value_resource a value) (value_resource b value) (value_resource c value).
Proof.
  intro Joined.
  assert (Neither : ~ readable_share a -> ~ readable_share b -> ~ readable_share c).
  { intros A B C. apply C. unfold readable_share, nonempty_share, nonidentity.
    apply VST.veric.shares.not_readable_Rsh_part in A, B.
    destruct Joined as [_ <-]. rewrite Share.distrib1, A, B, Share.lub_bot. apply bot_identity. }
  unfold value_resource.
  destruct (readable_share_dec a), (readable_share_dec b), (readable_share_dec c);
    try solve [constructor; exact Joined]; exfalso;
    try solve [eauto using VST.veric.shares.readable_share_join].
  eapply Neither; eassumption.
Qed.

Definition dry_slice m sh start size :=
  allp (jam (adr_range_dec start size) (fun loc => yesat NoneP (VAL (contents_at m loc)) sh loc) noat).

Theorem dry_slice_split m sh b ofs left right :
  0 <= left -> 0 <= right ->
  dry_slice m sh (b, ofs) (left + right) =
    (dry_slice m sh (b, ofs) left * dry_slice m sh (b, ofs + left) right)%logic.
Proof.
  intros Left Right. unfold dry_slice. apply allp_jam_split2.
  - eexists; apply is_resource_pred_YES_VAL'.
  - eexists; apply is_resource_pred_YES_VAL'.
  - eexists; apply is_resource_pred_YES_VAL'.
  - split; intros [peer pos]; unfold adr_range, adr_add; simpl.
    + assert (ofs <= pos < ofs + (left + right) <->
        ofs <= pos < ofs + left \/ ofs + left <= pos < ofs + left + right) by lia.
      tauto.
    + lia.
  - reflexivity.
  - reflexivity.
  - intros loc rm part k _ [read Cell] Resource.
    rewrite Cell in Resource. inversion Resource. simpl; auto.
Qed.

Lemma dry_slice_empty m sh b ofs : dry_slice m sh (b, ofs) 0 = emp.
Proof.
  unfold dry_slice. rewrite emp_no. apply pred_ext; intros w Owned loc.
  all: assert (Outside : ~ adr_range (b, ofs) 0 loc)
    by (destruct loc as [peer pos]; intros [_ Range]; cbn in Range; lia).
  - specialize (Owned loc). simpl in *. now rewrite if_false in Owned by exact Outside.
  - simpl. rewrite if_false by exact Outside. apply Owned.
Qed.

Definition owns_slice m w sh start size :=
  forall loc, adr_range start size loc ->
    exists full, join_sub sh full /\ w @ loc = value_resource full (contents_at m loc).

Local Lemma slice_complement sh full : join_sub sh full ->
  join sh (Share.glb full (Share.comp sh)) full.
Proof.
  rewrite <- leq_join_sub. intro Below. split.
  - rewrite (Share.glb_commute full (Share.comp sh)), <- Share.glb_assoc, Share.comp2.
    rewrite Share.glb_commute. apply Share.glb_bot.
  - rewrite Share.distrib2, Share.comp1, Share.glb_top. now rewrite <- Share.ord_spec2.
Qed.

Theorem split_dry_slice m w sh start size :
  readable_share sh -> owns_slice m w sh start size ->
  exists part frame, join part frame w /\ dry_slice m sh start size part /\
    ghost_of frame = ghost_of w /\
    (forall loc, ~ adr_range start size loc -> frame @ loc = w @ loc).
Proof.
  intros Read Owned.
  pose (cells := fun loc => if adr_range_dec start size loc
    then value_resource sh (contents_at m loc) else core w @ loc).
  pose (rest := fun loc => if adr_range_dec start size loc
    then match w @ loc with
      | YES full _ _ _ => value_resource (Share.glb full (Share.comp sh)) (contents_at m loc)
      | _ => NO Share.bot bot_unreadable
      end else w @ loc).
  destruct (make_rmap'' (level w) cells []) as (part & LevelPart & Cells & GhostPart).
  destruct (make_rmap'' (level w) rest (ghost_of w)) as (frame & LevelFrame & Rest & GhostFrame).
  assert (Part : resource_at part = cells).
  { rewrite Cells. extensionality loc. unfold compose, cells. destruct (adr_range_dec start size loc).
    - apply value_resource_approx.
    - rewrite <- (level_core w). apply resource_at_approx. }
  assert (Frame : resource_at frame = rest).
  { rewrite Rest. extensionality loc. unfold compose, rest. destruct (adr_range_dec start size loc).
    - destruct (w @ loc); [reflexivity | apply value_resource_approx | reflexivity].
    - apply resource_at_approx. }
  rewrite ghost_of_approx in GhostFrame. exists part, frame. split.
  - apply resource_at_join2; [exact LevelPart|exact LevelFrame| |now rewrite GhostPart, GhostFrame; constructor].
    intro loc. rewrite Part, Frame. unfold cells, rest. destruct (adr_range_dec start size loc) as [Inside|Outside].
    + destruct (Owned loc Inside) as (full & Below & Value). rewrite Value.
      assert (FullRead : readable_share full).
      { destruct Below as [other Join]. eapply VST.veric.shares.readable_share_join_left; eassumption. }
      pose proof (value_resource_join _ _ _ (contents_at m loc) (slice_complement _ _ Below)) as Join.
      unfold value_resource in Join |- *.
      destruct (readable_share_dec full); [exact Join | contradiction].
    + rewrite <- core_resource_at. apply core_unit.
  - split.
    + intro loc. unfold dry_slice, jam. simpl. rewrite Part. unfold cells.
      destruct (adr_range_dec start size loc); [|apply resource_at_core_identity].
      unfold value_resource. destruct (readable_share_dec sh); [eexists; reflexivity | contradiction].
    + split; [exact GhostFrame|]. intros loc Outside. rewrite Frame. unfold rest.
      destruct (adr_range_dec start size loc); [contradiction | reflexivity].
Qed.

Record memory_slice := {
  slice_share : share;
  slice_start : address;
  slice_size : Z
}.

Definition disjoint_slices a b :=
  forall loc, adr_range (slice_start a) (slice_size a) loc ->
    ~ adr_range (slice_start b) (slice_size b) loc.

Definition slice_predicate m s := dry_slice m (slice_share s) (slice_start s) (slice_size s).

Theorem split_dry_slices m w slices :
  Forall (fun s => readable_share (slice_share s) /\
    owns_slice m w (slice_share s) (slice_start s) (slice_size s)) slices ->
  ForallOrdPairs disjoint_slices slices ->
  exists part frame, join part frame w /\
    fold_right_sepcon (map (slice_predicate m) slices) part /\ ghost_of frame = ghost_of w.
Proof.
  revert w. induction slices as [|s rest IH]; intros w Owned Disjoint.
  - exists (core w), w. split; [apply core_unit|]. split; [|reflexivity].
    change (emp (core w)). rewrite emp_no. intro loc. apply resource_at_core_identity.
  - inversion Owned as [|? ? [Read One] Remaining]; subst.
    inversion Disjoint as [|? ? Apart Tail]; subst.
    destruct (split_dry_slice _ _ _ _ _ Read One) as (first & left & Join & First & Ghost & Unchanged).
    assert (Rest : Forall (fun t => readable_share (slice_share t) /\
      owns_slice m left (slice_share t) (slice_start t) (slice_size t)) rest).
    { apply Forall_forall. intros t Inside.
      apply Forall_forall with (x := t) in Apart, Remaining; try exact Inside.
      destruct Remaining as [CanRead Cells]. split; [exact CanRead|]. intros loc At.
      rewrite Unchanged; [now apply Cells |]. intro Overlap. exact (Apart loc Overlap At). }
    destruct (IH left Rest Tail) as (middle & frame & JoinTail & Middle & FinalGhost).
    destruct (join_assoc (join_comm JoinTail) (join_comm Join)) as (part & Joined & Whole).
    exists part, frame. split; [now apply join_comm|]. split; [|congruence].
    change ((slice_predicate m s * fold_right_sepcon (map (slice_predicate m) rest))%logic part).
    exists first, middle.
    exact (conj (join_comm Joined) (conj First Middle)).
Qed.

(* Permissions in a dry memory give at least the corresponding VST
   share at every byte of an inflated initial memory. *)
Local Lemma readable_in_writable_share : join_sub Ers Ews.
Proof.
  apply leq_join_sub. unfold Ers, Ews.
  apply Share.lub_least.
  - apply Share.lub_upper1.
  - eapply Share.ord_trans; [|apply Share.lub_upper2]. apply leq_join_sub.
    destruct (Share.split Share.Rsh) as [a b] eqn:Split. cbn. exists b. now apply split_join.
Qed.

Inductive slice_permission : permission -> share -> Prop :=
| SliceFreeable : slice_permission Freeable Tsh
| SliceWritable : slice_permission Writable Ews
| SliceReadable : slice_permission Readable Ers.

Theorem initial_memory_owns_slice m base sh p b ofs size :
  slice_permission p sh -> Mem.range_perm m b ofs (ofs + size) Cur p ->
  owns_slice m (inflate_initial_mem m base) sh (b, ofs) size.
Proof.
  intros Permission Range [peer pos] [Same Inside]. cbn in Same, Inside. subst peer.
  specialize (Range pos Inside).
  change (Mem.perm_order'' (access_at m (b, pos) Cur) (Some p)) in Range.
  unfold inflate_initial_mem. rewrite resource_at_make_rmap. unfold inflate_initial_mem'.
  destruct Permission; destruct (access_at m (b, pos) Cur) as [[| | |]|];
    cbn [Mem.perm_order''] in Range; try solve [inversion Range].
  all: match goal with |- context[YES ?full _ _ _] => exists full end.
  all: split; [first [apply join_sub_refl | apply top_correct' | apply readable_in_writable_share] |].
  all: unfold value_resource; destruct (readable_share_dec _) as [Read|Unread];
    [f_equal; apply proof_irr | exfalso; apply Unread;
     first [exact readable_share_top | exact (VST.veric.shares.writable_readable writable_Ews) |
            exact readable_Ers]].
Qed.

Theorem initial_memory_with_ghost m n g :
  ghost_fmap (approx n) (approx n) g = g ->
  exists jm, m_dry jm = m /\ level (m_phi jm) = n /\ ghost_of (m_phi jm) = g /\
    forall sh p b ofs size, slice_permission p sh ->
      Mem.range_perm m b ofs (ofs + size) Cur p -> owns_slice m (m_phi jm) sh (b, ofs) size.
Proof.
  intro Fixed.
  set (base := proj1_sig (make_rmap (fun _ => NO Share.bot bot_unreadable) g n eq_refl Fixed)).
  assert (Empty : forall loc, base @ loc = NO Share.bot bot_unreadable).
  { intro loc. unfold base. rewrite resource_at_make_rmap. reflexivity. }
  assert (Ok : initial_rmap_ok m base).
  { intro loc. split.
    - intro Outside. rewrite <- core_resource_at, Empty. apply core_NO.
    - now rewrite Empty. }
  exists (initial_mem m base Ok). split; [reflexivity|].
  split.
  - change (level (inflate_initial_mem m base) = n).
    rewrite inflate_initial_mem_level. unfold base. apply level_make_rmap.
  - split; [|intros; now apply initial_memory_owns_slice with (p := p)].
    change (ghost_of (inflate_initial_mem m base) = g).
    unfold inflate_initial_mem, base. now rewrite !ghost_of_make_rmap.
Qed.

Theorem split_ghost_resources w :
  exists part frame, join part frame w /\ Own (ghost_of w) part.
Proof.
  assert (Fixed : ghost_fmap (approx (level (core w))) (approx (level (core w))) (ghost_of w) = ghost_of w).
  { rewrite level_core. apply ghost_of_approx. }
  pose (part := set_ghost (core w) (ghost_of w) Fixed).
  pose (frame := set_ghost w [] eq_refl).
  exists part, frame. split.
  - apply resource_at_join2; unfold part, frame, set_ghost;
      try rewrite level_make_rmap; try apply level_core; try reflexivity.
    + intro loc. rewrite !resource_at_make_rmap, <- core_resource_at. apply core_unit.
    + rewrite !ghost_of_make_rmap. constructor.
  - unfold Own. split.
    + intro loc. change (identity (part @ loc)). unfold part, set_ghost.
      rewrite resource_at_make_rmap. apply resource_at_core_identity.
    + change (join_sub (ghost_fmap (approx (level part)) (approx (level part)) (ghost_of w)) (ghost_of part)).
      unfold part, set_ghost. rewrite level_make_rmap, ghost_of_make_rmap, Fixed.
      apply join_sub_refl.
Qed.

Local Lemma dry_slice_loadbytes m sh b ofs n bytes w :
  0 <= n -> Mem.loadbytes m b ofs n = Some bytes -> dry_slice m sh (b, ofs) n w ->
  allp (jam (adr_range_dec (b, ofs) n)
    (fun loc => yesat NoneP (VAL (nth (Z.to_nat (snd loc - ofs)) bytes Undef)) sh loc) noat) w.
Proof.
  intros Nonnegative Load Owned loc. specialize (Owned loc). unfold jam in *.
  simpl in *. destruct (adr_range_dec (b, ofs) n loc) as [Inside|Outside]; [|exact Owned].
  destruct loc as [peer pos]. destruct Inside as [Same Bound]. cbn in Same, Bound. subst peer.
  rewrite (nth_getN _ _ _ _ _ Bound ltac:(lia)) in Owned.
  unfold Mem.loadbytes in Load. destruct (Mem.range_perm_dec _ _ _ _ _ _); [now injection Load as <- | discriminate].
Qed.

Theorem dry_slice_scalar m sh t ch b ofs v w :
  access_mode t = By_value ch -> type_is_volatile t = false -> readable_share sh -> tc_val t v ->
  Mem.load ch m b (Ptrofs.unsigned ofs) = Some v ->
  dry_slice m sh (b, Ptrofs.unsigned ofs) (size_chunk ch) w -> mapsto sh t (Vptr b ofs) v w.
Proof.
  intros ByValue Plain Read Typed Load Owned.
  pose proof (Mem.load_valid_access _ _ _ _ _ Load) as [_ Align].
  apply Mem.load_loadbytes in Load as (bytes & Bytes & Decoded).
  unfold mapsto. rewrite ByValue, Plain. destruct (readable_share_dec sh); [|contradiction].
  left. split; [exact Typed|]. exists bytes. split.
  - split; [|now split; [symmetry|]].
    apply Mem.loadbytes_length in Bytes. now rewrite Bytes, size_chunk_conv, Nat2Z.id.
  - eapply dry_slice_loadbytes; [pose proof (size_chunk_pos ch); lia | exact Bytes | exact Owned].
Qed.

Theorem dry_slice_memory_block m sh b ofs n w :
  readable_share sh -> 0 <= n -> Ptrofs.unsigned ofs + n < Ptrofs.modulus ->
  dry_slice m sh (b, Ptrofs.unsigned ofs) n w -> memory_block sh n (Vptr b ofs) w.
Proof.
  intros Read Nonnegative Bounds Owned. unfold memory_block. split; [exact Bounds|].
  rewrite memory_block'_eq by (rewrite ?Z2Nat.id by lia; pose proof (Ptrofs.unsigned_range ofs); lia).
  unfold memory_block'_alt. rewrite if_true by exact Read. rewrite Z2Nat.id by lia.
  intro loc. specialize (Owned loc). unfold dry_slice, VALspec_range, jam in *.
  simpl in *. destruct (adr_range_dec (b, Ptrofs.unsigned ofs) n loc); [|exact Owned].
  exists (contents_at m loc). exact Owned.
Qed.

Local Lemma full_cell_agrees jm w loc byte :
  join_sub w (m_phi jm) -> yesat NoneP (VAL byte) Tsh loc w ->
  access_at (m_dry jm) loc Cur = Some Freeable /\ contents_at (m_dry jm) loc = byte.
Proof.
  intros Smaller Cell.
  assert (At : exists read, w @ loc = YES Tsh read (VAL byte) NoneP) by exact Cell.
  destruct At as (read & At).
  pose proof (proj1 (perm_of_res_sub_rmap _ _ loc Smaller)) as Perm.
  rewrite At, <- (juicy_mem_access jm loc) in Perm.
  change (Mem.perm_order'' (access_at (m_dry jm) loc Cur) (perm_of_sh Share.top)) in Perm.
  rewrite perm_of_freeable in Perm.
  assert (Access : access_at (m_dry jm) loc Cur = Some Freeable).
  { destruct (access_at (m_dry jm) loc Cur) as [[| | |]|]; try reflexivity; inversion Perm. }
  split; [exact Access|].
  destruct (yesat_join_sub _ _ _ _ _ _ Smaller Cell) as (sh & Larger).
  change (exists proof, m_phi jm @ loc = YES sh proof (VAL byte) NoneP) in Larger.
  destruct Larger as (can_read & Contents).
  exact (proj1 (juicy_mem_contents jm _ _ _ _ _ Contents)).
Qed.

Theorem full_memory_block_range_perm jm w b ofs n :
  join_sub w (m_phi jm) -> 0 <= n ->
  memory_block Tsh n (Vptr b ofs) w ->
  Mem.range_perm (m_dry jm) b (Ptrofs.unsigned ofs) (Ptrofs.unsigned ofs + n) Cur Freeable.
Proof.
  intros Smaller Size [Limit Block] i Inside.
  change (Ptrofs.unsigned ofs + n < Ptrofs.modulus) in Limit.
  rewrite memory_block'_eq in Block
    by (rewrite ?Z2Nat.id by lia; pose proof (Ptrofs.unsigned_range ofs); lia).
  unfold memory_block'_alt in Block. rewrite if_true in Block by apply readable_share_top.
  rewrite Z2Nat.id in Block by lia.
  unfold VALspec_range in Block. specialize (Block (b, i)).
  unfold jam in Block. simpl in Block.
  destruct (adr_range_dec (b, Ptrofs.unsigned ofs) n (b, i)) as [At|Outside].
  2: exfalso; apply Outside; split; [reflexivity|exact Inside].
  destruct Block as (byte & Cell).
  change (Mem.perm_order'' (access_at (m_dry jm) (b, i) Cur) (Some Freeable)).
  rewrite (proj1 (full_cell_agrees _ _ _ _ Smaller Cell)). constructor.
Qed.

Theorem full_dry_slice_agrees m jm w b ofs n :
  join_sub w (m_phi jm) -> dry_slice m Tsh (b, ofs) n w ->
  Mem.range_perm (m_dry jm) b ofs (ofs + n) Cur Freeable /\
  forall i, ofs <= i < ofs + n -> contents_at (m_dry jm) (b, i) = contents_at m (b, i).
Proof.
  intros Smaller Owned.
  assert (Byte : forall i, ofs <= i < ofs + n ->
    access_at (m_dry jm) (b, i) Cur = Some Freeable /\
    contents_at (m_dry jm) (b, i) = contents_at m (b, i)).
  { intros i Inside. specialize (Owned (b, i)). unfold jam in Owned. simpl in Owned.
    destruct (adr_range_dec (b, ofs) n (b, i)) as [At|Outside].
    2: exfalso; apply Outside; split; [reflexivity|exact Inside].
    now apply full_cell_agrees with (w := w). }
  split; [|intros i Range; exact (proj2 (Byte i Range))].
  intros i Range. change (Mem.perm_order'' (access_at (m_dry jm) (b, i) Cur) (Some Freeable)).
  rewrite (proj1 (Byte i Range)). constructor.
Qed.

Theorem full_dry_slice_load m jm w b ofs n ch pos value :
  join_sub w (m_phi jm) -> dry_slice m Tsh (b, ofs) n w ->
  ofs <= pos -> pos + size_chunk ch <= ofs + n ->
  Mem.load ch m b pos = Some value -> Mem.load ch (m_dry jm) b pos = Some value.
Proof.
  intros Smaller Owned Lower Upper Old.
  destruct (full_dry_slice_agrees _ _ _ _ _ _ Smaller Owned) as (Range & Contents).
  destruct (Mem.load_valid_access _ _ _ _ _ Old) as [_ Align].
  destruct (Mem.load_loadbytes _ _ _ _ _ Old) as (bytes & Loaded & Decode).
  rewrite Decode. apply Mem.loadbytes_load; [|exact Align].
  assert (ReadRange : Mem.range_perm (m_dry jm) b pos (pos + size_chunk ch) Cur Readable).
  { intros i Inside. eapply Mem.perm_implies; [apply Range; lia | constructor]. }
  unfold Mem.loadbytes in Loaded |- *.
  destruct (Mem.range_perm_dec m b pos (pos + size_chunk ch) Cur Readable); [|discriminate].
  destruct (Mem.range_perm_dec (m_dry jm) b pos (pos + size_chunk ch) Cur Readable); [|contradiction].
  injection Loaded as <-. f_equal. apply Mem.getN_exten. intros i Inside.
  apply (Contents i). lia.
Qed.

Theorem readable_dry_slice_loadbytes m jm w b ofs n bytes :
  join_sub w (m_phi jm) -> dry_slice m Ers (b, ofs) n w ->
  Mem.loadbytes m b ofs n = Some bytes -> Mem.loadbytes (m_dry jm) b ofs n = Some bytes.
Proof.
  intros Sub Slice Load.
  assert (Agrees : forall i, ofs <= i < ofs + n ->
    Mem.perm (m_dry jm) b i Cur Readable /\ contents_at (m_dry jm) (b, i) = contents_at m (b, i)).
  { intros i Bounds. pose proof (Slice (b, i)) as Cell. unfold jam in Cell. simpl in Cell.
    destruct (adr_range_dec (b, ofs) n (b, i)) as [Inside|Outside].
    2: { exfalso. apply Outside. split; [reflexivity|exact Bounds]. }
    change (yesat NoneP (VAL (contents_at m (b, i))) Ers (b, i) w) in Cell.
    pose proof (yesat_join_sub _ _ _ _ _ _ Sub Cell) as (full & read & At).
    split; [|exact (proj1 (juicy_mem_contents jm _ _ _ _ _ At))].
    destruct Cell as (can_read & Here).
    pose proof (proj1 (perm_of_res_sub_rmap _ _ (b, i) Sub)) as Perm.
    rewrite Here, <- (juicy_mem_access jm (b, i)) in Perm.
    change (Mem.perm_order'' (access_at (m_dry jm) (b, i) Cur) (perm_of_sh Ers)) in Perm.
    now rewrite perm_of_Ers in Perm. }
  unfold Mem.loadbytes in Load |- *.
  destruct (Mem.range_perm_dec m b ofs (ofs + n) Cur Readable); [|discriminate].
  destruct (Mem.range_perm_dec (m_dry jm) b ofs (ofs + n) Cur Readable) as [Perm|Denied].
  2: { exfalso. apply Denied. intros i Bounds. exact (proj1 (Agrees i Bounds)). }
  injection Load as <-. f_equal. apply Mem.getN_exten. intros i Bounds.
  apply (proj2 (Agrees i ltac:(lia))).
Qed.

Local Lemma loadbytes_contains_at m b ofs n bytes i :
  Mem.loadbytes m b ofs n = Some bytes -> ofs <= i < ofs + n -> In (contents_at m (b, i)) bytes.
Proof.
  intros Load Bounds. pose proof (Mem.loadbytes_length _ _ _ _ _ Load) as Length.
  unfold Mem.loadbytes in Load. destruct (Mem.range_perm_dec _ _ _ _ _ _); [|discriminate].
  injection Load as <-. rewrite (nth_getN m b ofs i n Bounds) by lia.
  apply nth_In. rewrite Length. apply Z2Nat.inj_lt; lia.
Qed.

Theorem pointer_and_bytes_disjoint m table slot target ptr data start n bytes :
  Mem.load Mptr m table slot = Some (Vptr target ptr) ->
  Mem.loadbytes m data start n = Some (map Byte bytes) ->
  disjoint_slices {| slice_share := Ers; slice_start := (table, slot); slice_size := size_chunk Mptr |}
    {| slice_share := Ers; slice_start := (data, start); slice_size := n |}.
Proof.
  intros Pointer Bytes [b i] [AtPointer InPointer] [AtBytes InBytes].
  cbn in AtPointer, AtBytes, InPointer, InBytes. subst table data.
  destruct (Mem.load_loadbytes _ _ _ _ _ Pointer) as (encoded & Load & Decode).
  pose proof (loadbytes_contains_at _ _ _ _ _ _ Load InPointer) as PointerByte.
  pose proof (loadbytes_contains_at _ _ _ _ _ _ Bytes InBytes) as StringByte.
  apply in_map_iff in StringByte as (a & At & _). rewrite <- At in PointerByte.
  destruct encoded as [|first rest]; [contradiction|].
  pose proof (decode_val_shape Mptr first rest) as Shape. rewrite <- Decode in Shape.
  inversion Shape as [v q j suffix Kind Quantity Number Rest | a' suffix v NotPointer | suffix]; subst.
  - destruct PointerByte as [Impossible|Member]; [discriminate|].
    destruct (Rest _ Member) as (k & Impossible & _). discriminate.
  - exact NotPointer.
Qed.

Theorem dry_slice_byte_array {cs : compspecs} m sh b ofs bytes w :
  readable_share sh -> Ptrofs.unsigned ofs + Zlength bytes < Ptrofs.modulus ->
  Mem.loadbytes m b (Ptrofs.unsigned ofs) (Zlength bytes) = Some (map Byte bytes) ->
  dry_slice m sh (b, Ptrofs.unsigned ofs) (Zlength bytes) w ->
  @WritevMemory.byte_array cs sh bytes (Vptr b ofs) w.
Proof.
  intros Read Bounds Loaded Owned.
  apply (byte_span_data_at sh b ofs bytes Read Bounds).
  eapply dry_slice_loadbytes; [apply Zlength_nonneg|exact Loaded|exact Owned].
Qed.

Theorem dry_slice_cstring {cs : compspecs} m sh b ofs bytes w :
  readable_share sh -> Ptrofs.unsigned ofs + ConfigLibc.cstring_size bytes < Ptrofs.modulus ->
  ConfigLibc.dry_cstring m (Vptr b ofs) bytes ->
  dry_slice m sh (b, Ptrofs.unsigned ofs) (Zlength (bytes ++ [Byte.zero])) w ->
  @cstring cs sh bytes (Vptr b ofs) w.
Proof.
  intros Read Bounds (Nonzero & _ & Loaded) Owned.
  assert (Length : Zlength (bytes ++ [Byte.zero]) = ConfigLibc.cstring_size bytes)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil; reflexivity).
  unfold ConfigLibc.terminated_bytes in Loaded. rewrite <- Length in Loaded, Bounds.
  unfold cstring. rewrite data_at_tarray_tschar_tuchar.
  split; [exact Nonzero|].
  replace (Zlength bytes + 1) with (Zlength (bytes ++ [Byte.zero]))
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil; reflexivity).
  change (@WritevMemory.byte_array cs sh (bytes ++ [Byte.zero]) (Vptr b ofs) w).
  eapply dry_slice_byte_array; [exact Read|exact Bounds|exact Loaded|exact Owned].
Qed.
