From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops juicy_mem_lemmas semax_call res_predicates rmaps rmaps_lemmas.
From compcert Require Import Memdata Maps.
From SemFlow Require Import ConfigLibc ConfigOwned.
From SemFlow Require WritevMemory.
Import JuicyMemOps.

Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Lemma contents_of_storebytes m b bytes m' pos :
  Mem.storebytes m b 0 bytes = Some m' -> 0 <= pos < Zlength bytes ->
  contents_at m' (b, pos) = nth (Z.to_nat pos) bytes Undef.
Proof.
  intros Store Bounds. rewrite (nth_getN m' b 0 pos (Zlength bytes)) by lia.
  rewrite Z.sub_0_r, (Mem.storebytes_mem_contents _ _ _ _ _ Store), PMap.gss.
  rewrite Zlength_correct, Nat2Z.id, Mem.getN_setN_same. reflexivity.
Qed.

Lemma stored_alloc_at jm ja b bytes m' (Store : Mem.storebytes (m_dry ja) b 0 bytes = Some m') :
  juicy_mem_alloc jm 0 (Zlength bytes) = (ja, b) ->
  let target := m_phi (storebytes_juicy_mem ja m' b 0 bytes Store) in
  forall loc, resource_at target loc =
    if adr_range_dec (b, 0) (Zlength bytes) loc
    then YES Tsh readable_share_top (VAL (nth (Z.to_nat (snd loc)) bytes Undef)) NoneP
    else resource_at (m_phi jm) loc.
Proof.
  intros Alloc target loc. unfold target. simpl m_phi. unfold inflate_store.
  rewrite resource_at_make_rmap, (juicy_mem_alloc_at _ _ _ _ _ Alloc), Z.sub_0_r.
  destruct (adr_range_dec (b, 0) (Zlength bytes) loc) as [Inside | Outside].
  - destruct loc as [other pos]. destruct Inside as [Same Range]. simpl in *. subst other.
    rewrite (contents_of_storebytes _ _ _ _ _ Store) by lia. reflexivity.
  - destruct (resource_at (m_phi jm) loc) as [sh Hsh | sh Hsh k pp | k pp] eqn:Cell; try reflexivity.
    assert (Levels : level (m_phi ja) = level (m_phi jm)).
    { rewrite <- !level_juice_level_phi. symmetry. eapply juicy_mem_alloc_level; exact Alloc. }
    destruct k as [value | |]; try solve [
      rewrite Levels; pose proof (resource_at_approx (m_phi jm) loc) as Approx;
      rewrite Cell in Approx; exact Approx].
    pose proof (juicy_mem_contents jm _ _ _ _ _ Cell) as [_ ->].
    erewrite storebytes_phi_elsewhere_eq; [reflexivity | exact Store | exact Outside |].
    rewrite (juicy_mem_alloc_at _ _ _ _ _ Alloc), Z.sub_0_r.
    destruct (adr_range_dec (b, 0) (Zlength bytes) loc); [contradiction | exact Cell].
Qed.

Lemma alloc_preserves_ghost jm ja b lo hi :
  juicy_mem_alloc jm lo hi = (ja, b) -> ghost_of (m_phi ja) = ghost_of (m_phi jm).
Proof.
  unfold juicy_mem_alloc. intro Alloc. inversion Alloc. subst ja.
  simpl m_phi. unfold after_alloc. apply ghost_of_make_rmap.
Qed.

Lemma storebytes_preserves_ghost jm bytes m' b ofs
    (Store : Mem.storebytes (m_dry jm) b ofs bytes = Some m') :
  ghost_of (m_phi (storebytes_juicy_mem jm m' b ofs bytes Store)) = ghost_of (m_phi jm).
Proof. simpl m_phi. unfold inflate_store. apply ghost_of_make_rmap. Qed.

Lemma join_fresh_stored_bytes jm ja b bytes m' (Store : Mem.storebytes (m_dry ja) b 0 bytes = Some m') :
  juicy_mem_alloc jm 0 (Zlength bytes) = (ja, b) ->
  let target := m_phi (storebytes_juicy_mem ja m' b 0 bytes Store) in
  exists part,
    join (m_phi jm) part target /\
    forall loc, resource_at part loc =
      if adr_range_dec (b, 0) (Zlength bytes) loc
      then YES Tsh readable_share_top (VAL (nth (Z.to_nat (snd loc)) bytes Undef)) NoneP
      else core (resource_at (m_phi jm) loc).
Proof.
  intro Alloc. cbn zeta. set (target := m_phi (storebytes_juicy_mem ja m' b 0 bytes Store)).
  pose proof (juicy_mem_alloc_succeeds _ _ _ _ _ Alloc) as AllocDry.
  symmetry in AllocDry.
  pose proof (juicy_mem_alloc_aux1 _ _ _ _ _ AllocDry) as Unused.
  set (part_at := fun loc => if adr_range_dec (b, 0) (Zlength bytes) loc
       then YES Tsh readable_share_top (VAL (nth (Z.to_nat (snd loc)) bytes Undef)) NoneP
       else core (resource_at (m_phi jm) loc)).
  destruct (allocate (m_phi jm) part_at nil) as (part & combined & Join & Cells & Ghost).
  - extensionality loc. unfold part_at, compose.
    destruct (adr_range_dec (b, 0) (Zlength bytes) loc).
    + unfold resource_fmap. now rewrite preds_fmap_NoneP.
    + rewrite !core_resource_at, <- level_core. apply resource_at_approx.
  - intro loc. unfold part_at. destruct (adr_range_dec (b, 0) (Zlength bytes) loc) as [Inside | Outside].
    + destruct loc as [other pos]. destruct Inside as [Same Range]. simpl in *. subst other.
      rewrite Unused. exists (YES Tsh readable_share_top (VAL (nth (Z.to_nat pos) bytes Undef)) NoneP).
      constructor. apply VST.msl.shares.bot_join_eq.
    + exists (resource_at (m_phi jm) loc). apply join_comm, core_unit.
  - reflexivity.
  - exists (ghost_of (m_phi jm)). constructor.
  - exists part. split; [|now rewrite Cells].
    assert (combined = target) as ->; [|exact Join]. apply rmap_ext.
    + pose proof (join_level _ _ _ Join) as [OldLevel _].
      unfold target. rewrite <- !level_juice_level_phi, level_storebytes_juicy_mem.
      rewrite <- (juicy_mem_alloc_level _ _ _ _ _ Alloc), level_juice_level_phi.
      symmetry. exact OldLevel.
    + intro loc. pose proof (resource_at_join _ _ _ loc Join) as Pointwise.
      rewrite Cells in Pointwise. unfold target. rewrite (stored_alloc_at _ _ _ _ _ Store Alloc).
      unfold part_at in Pointwise. destruct (adr_range_dec (b, 0) (Zlength bytes) loc) as [Inside | Outside].
      * destruct loc as [other pos]. destruct Inside as [Same Range]. simpl in *. subst other.
        rewrite Unused in Pointwise.
        eapply join_eq; [exact Pointwise |]. constructor. apply VST.msl.shares.bot_join_eq.
      * apply join_comm in Pointwise. eapply join_eq; [exact Pointwise | apply core_unit].
    + pose proof (ghost_of_join _ _ _ Join) as JoinG. rewrite Ghost in JoinG.
      unfold target. rewrite storebytes_preserves_ghost, (alloc_preserves_ghost _ _ _ _ _ Alloc).
      symmetry. apply (ghost_identity1 _ _ (join_comm JoinG)).
Qed.

(* The byte span stores the actual contents. Its bounds are in CompCert
   address units, so a split at one byte can be used to recover data_at. *)
Definition byte_span sh b ofs (bs : list byte) : mpred :=
  allp (jam (adr_range_dec (b, ofs) (Zlength bs))
    (fun loc => yesat NoneP
      (VAL (nth (Z.to_nat (snd loc - ofs)) (map Byte bs) Undef)) sh loc) noat).

Definition stored_byte_span := byte_span Tsh.

Lemma byte_span_cons sh b ofs x xs :
  byte_span sh b ofs (x :: xs) =
  (byte_span sh b ofs [x] * byte_span sh b (ofs + 1) xs)%logic.
Proof.
  unfold byte_span. rewrite Zlength_cons, Zlength_cons, Zlength_nil.
  apply allp_jam_split2.
  - eexists; apply is_resource_pred_YES_VAL'.
  - eexists; apply is_resource_pred_YES_VAL'.
  - eexists; apply is_resource_pred_YES_VAL'.
  - split; intros [peer pos]; unfold adr_range, adr_add; simpl.
    + pose proof (Zlength_nonneg xs).
      assert (ofs <= pos < ofs + Z.succ (Zlength xs) <->
          ofs <= pos < ofs + 1 \/ ofs + 1 <= pos < ofs + 1 + Zlength xs) by lia.
      tauto.
    + lia.
  - intros [peer pos] [_ Bounds]. change (ofs <= pos < ofs + 1) in Bounds.
    cbn [snd]. replace (pos - ofs) with 0 by lia. reflexivity.
  - intros [peer pos] [_ Bounds]. change (ofs + 1 <= pos < ofs + 1 + Zlength xs) in Bounds.
    change (yesat NoneP (VAL (nth (Z.to_nat (pos - ofs)) (Byte x :: map Byte xs) Undef)) sh (peer, pos) =
            yesat NoneP (VAL (nth (Z.to_nat (pos - (ofs + 1))) (map Byte xs) Undef)) sh (peer, pos)).
    replace (Z.to_nat (pos - ofs)) with (S (Z.to_nat (pos - (ofs + 1))))
      by (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
    reflexivity.
  - intros loc rm part k _ [read Cell] Resource.
    rewrite Cell in Resource. inversion Resource. simpl; auto.
Qed.

Lemma byte_span_nil sh b ofs : byte_span sh b ofs [] = emp.
Proof.
  unfold byte_span. rewrite Zlength_nil, emp_no.
  assert (Outside : forall loc, ~ adr_range (b, ofs) 0 loc).
  { intros [peer pos] [_ Bounds]. simpl in Bounds. lia. }
  apply pred_ext.
  - intros rm Owned loc. specialize (Owned loc). simpl in *. rewrite if_false in Owned by apply Outside.
    exact Owned.
  - intros rm Empty loc. simpl. rewrite if_false by apply Outside. apply Empty.
Qed.

Lemma byte_span_mapsto sh b ofs x : readable_share sh ->
  byte_span sh b (Ptrofs.unsigned ofs) [x] |--
  mapsto sh tuchar (Vptr b ofs) (WritevMemory.uchar_value x).
Proof.
  intro Readable. rewrite SeparationLogic.derives_eq. intros rm Owned.
  change (mapsto_memory_block.mapsto sh tuchar (Vptr b ofs) (WritevMemory.uchar_value x) rm).
  unfold mapsto_memory_block.mapsto.
  cbn [access_mode type_is_volatile].
  destruct (readable_share_dec sh) as [Read | NoRead]; [|contradiction].
  left. split.
  - unfold WritevMemory.uchar_value. simpl. rewrite Int.unsigned_repr;
      pose proof (Byte.unsigned_range x); rep_lia.
  - unfold address_mapsto. exists [Byte x]. split.
    + split; [reflexivity |]. split.
      * change (Vint (Int.zero_ext 8 (Int.repr (Byte.unsigned x + 0))) = WritevMemory.uchar_value x).
        unfold WritevMemory.uchar_value. rewrite Z.add_0_r.
        f_equal. apply Int.same_if_eq. unfold Int.eq.
        rewrite Int.zero_ext_mod by (change (0 <= 8 < 32); lia).
        rewrite Int.unsigned_repr by (pose proof (Byte.unsigned_range x); rep_lia).
        rewrite Z.mod_small by apply Byte.unsigned_range. apply zeq_true.
      * change (1 | Ptrofs.unsigned ofs). apply Z.divide_1_l.
    + exact Owned.
Qed.

Lemma byte_array_compatible {cs : compspecs} b ofs n :
  0 <= n -> Ptrofs.unsigned ofs + n < Ptrofs.modulus ->
  @field_compatible cs (tarray tuchar n) [] (Vptr b ofs).
Proof.
  intros Nonnegative Fits. repeat split; try reflexivity.
  - unfold size_compatible. change (Ptrofs.unsigned ofs + 1 * Z.max 0 n < Ptrofs.modulus). lia.
  - unfold align_compatible. apply align_compatible_rec_Tarray. intros i Range.
    eapply align_compatible_rec_by_value; [reflexivity |].
    change (1 | Ptrofs.unsigned ofs + 1 * i). apply Z.divide_1_l.
Qed.

Lemma byte_span_data_at {cs : compspecs} sh b ofs bs : readable_share sh ->
  Ptrofs.unsigned ofs + Zlength bs < Ptrofs.modulus ->
  byte_span sh b (Ptrofs.unsigned ofs) bs |--
    @WritevMemory.byte_array cs sh bs (Vptr b ofs).
Proof.
  intro Readable. revert ofs. induction bs as [|x xs IH]; intros ofs Bounds.
  - rewrite byte_span_nil. unfold WritevMemory.byte_array.
    rewrite Zlength_nil, data_at_tuchar_zero_array_eq by exact I. apply VST.msl.seplog.derives_refl.
  - pose proof (byte_array_compatible b ofs (Zlength (x :: xs)) (Zlength_nonneg _) Bounds) as Fit.
    rewrite byte_span_cons. unfold WritevMemory.byte_array.
    change (map WritevMemory.uchar_value (x :: xs)) with
      ([WritevMemory.uchar_value x] ++ map WritevMemory.uchar_value xs).
    rewrite Zlength_cons in Fit |- *.
    rewrite (split2_data_at_Tarray_app 1) by (autorewrite with sublist; lia).
    rewrite data_at_tuchar_singleton_array_eq.
    replace (Z.succ (Zlength xs) - 1) with (Zlength xs) by lia.
    rewrite field_address0_offset.
    2: { eapply field_compatible0_cons_Tarray; try reflexivity.
         - exact Fit.
         - pose proof (Zlength_nonneg xs). lia. }
    change (nested_field_offset (tarray tuchar (Z.succ (Zlength xs))) [ArraySubsc 1]) with 1.
    rewrite <- (mapsto_data_at' sh tuchar (WritevMemory.uchar_value x)
      (WritevMemory.uchar_value x) (Vptr b ofs)); try reflexivity.
    + apply VST.msl.seplog.sepcon_derives; [now apply byte_span_mapsto |].
      unfold offset_val.
      rewrite <- (Ptrofs.repr_unsigned ofs) at 2. rewrite ptrofs_add_repr.
      generalize (IH (Ptrofs.repr (Ptrofs.unsigned ofs + 1))).
      rewrite Ptrofs.unsigned_repr by (rewrite Zlength_cons in Bounds; pose proof (Zlength_nonneg xs);
        pose proof (Ptrofs.unsigned_range ofs); unfold Ptrofs.max_unsigned; lia).
      intro Convert. apply Convert. rewrite Zlength_cons in Bounds. lia.
    + repeat split; try reflexivity.
      * unfold size_compatible. change (Ptrofs.unsigned ofs + 1 < Ptrofs.modulus).
        rewrite Zlength_cons in Bounds. pose proof (Zlength_nonneg xs). lia.
      * unfold align_compatible. eapply align_compatible_rec_by_value; [reflexivity |].
        change (1 | Ptrofs.unsigned ofs). apply Z.divide_1_l.
    + apply JMeq_refl.
Qed.

Lemma stored_bytes_data_at {cs : compspecs} b ofs bs :
  Ptrofs.unsigned ofs + Zlength bs < Ptrofs.modulus ->
  stored_byte_span b (Ptrofs.unsigned ofs) bs |-- @WritevMemory.byte_array cs Tsh bs (Vptr b ofs).
Proof. apply byte_span_data_at, readable_share_top. Qed.

Theorem fresh_bytes_preserve_frame {cs : compspecs} jm allocated b bytes m' (R : mpred) :
  Zlength bytes < Ptrofs.modulus ->
  Mem.alloc (m_dry jm) 0 (Zlength bytes) = (allocated, b) ->
  Mem.storebytes allocated b 0 (map Byte bytes) = Some m' ->
  R (m_phi jm) ->
  exists jm', m_dry jm' = m' /\ ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    (@WritevMemory.byte_array cs Tsh bytes (Vptr b Ptrofs.zero) * R)%logic (m_phi jm').
Proof.
  intros Fit Alloc Store Frame.
  rewrite <- Zlength_map with (f := Byte) in Alloc.
  destruct (juicy_mem_alloc jm 0 (Zlength (map Byte bytes))) as [ja fresh] eqn:Allocate.
  pose proof (juicy_mem_alloc_succeeds _ _ _ _ _ Allocate) as DryAllocate.
  rewrite Alloc in DryAllocate. inversion DryAllocate; subst fresh allocated.
  set (jm' := storebytes_juicy_mem ja m' b 0 (map Byte bytes) Store).
  destruct (join_fresh_stored_bytes _ _ _ _ _ Store Allocate) as (part & Joined & Cells).
  exists jm'. split; [reflexivity |]. split.
  { unfold jm'. rewrite storebytes_preserves_ghost. eapply alloc_preserves_ghost; exact Allocate. }
  exists part, (m_phi jm). split; [apply join_comm; exact Joined | split; [|exact Frame]].
  assert (Span : stored_byte_span b 0 bytes part).
  { unfold stored_byte_span. intro loc. simpl. rewrite Zlength_map in Cells.
    specialize (Cells loc). destruct (adr_range_dec (b, 0) (Zlength bytes) loc) as [Within | Outside].
    - exists readable_share_top. rewrite Cells, Z.sub_0_r. reflexivity.
    - rewrite Cells, core_resource_at. apply resource_at_core_identity. }
  eapply (stored_bytes_data_at (cs := cs) b Ptrofs.zero bytes).
  - rewrite Ptrofs.unsigned_zero. exact Fit.
  - rewrite Ptrofs.unsigned_zero. exact Span.
Qed.

(* The application is given a full share of the new string and retains
   both the source string and every resource framed around the call. *)
Theorem strdup_success_preserves_frame {cs : compspecs} pr jm sh src bytes a m' R :
  readable_share sh ->
  (@cstring cs sh bytes src * R)%logic (m_phi jm) ->
  libc_strdup pr src (m_dry jm) (Some a) m' ->
  exists jm', m_dry jm' = m' /\ ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    (@cstring cs Tsh bytes (id_pointer a) * (cstring sh bytes src * R))%logic (m_phi jm').
Proof.
  intros Read Owned Step. pose proof (owned_cstring_load jm sh src bytes R Read Owned) as Dry.
  inversion Step as [m xs allocated b ready ReadBytes Alloc Store |]; subst.
  assert (xs = bytes) as -> by (eapply dry_cstring_unique; eassumption).
  destruct src as [| | | | |src_block src_ofs]; try contradiction.
  destruct Dry as (NoNul & Fits & _).
  change (Mem.storebytes allocated b 0 (map Byte (bytes ++ [Byte.zero])) = Some m') in Store.
  assert (Len : Zlength (bytes ++ [Byte.zero]) = cstring_size bytes)
    by (unfold cstring_size; rewrite Zlength_app; reflexivity).
  rewrite <- Len in Alloc, Fits.
  destruct (@fresh_bytes_preserve_frame cs jm allocated b _ m' _ Fits Alloc Store Owned) as (jm' & NewDry & Ghost & Post).
  exists jm'. split; [exact NewDry | split; [exact Ghost |]].
  destruct Post as (new & old & J & Bytes & Original).
  exists new, old. split; [exact J | split; [|exact Original]].
  unfold cstring, id_pointer. rewrite data_at_tarray_tschar_tuchar.
  split; [exact NoNul |].
  unfold WritevMemory.byte_array in Bytes. rewrite Len in Bytes. exact Bytes.
Qed.
