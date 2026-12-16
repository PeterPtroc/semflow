From VST.msl Require Import predicates_hered.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem juicy_mem_lemmas assert_lemmas semax_straight.
From VST.veric Require juicy_base.
From compcert Require Import Memdata.
From SemFlow Require Import TraceClight TraceWriteAll ProcessCore ProcessWritev.

#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Lemma use_derives jm (P Q : mpred) : (P |-- Q) -> P (m_phi jm) -> Q (m_phi jm).
Proof. intros H Own. rewrite SeparationLogic.derives_eq in H. exact (H _ Own). Qed.

(* Turn a readable VST mapsto at a concrete address into the corresponding
   CompCert load in the same juicy memory's dry projection. *)
Lemma readable_mapsto_load jm sh t ch b ofs v :
  readable_share sh -> access_mode t = By_value ch -> type_is_volatile t = false -> v <> Vundef ->
  (mapsto sh t (Vptr b ofs) v * TT)%logic (m_phi jm) ->
  Mem.load ch (m_dry jm) b (Ptrofs.unsigned ofs) = Some v.
Proof.
  intros Read Mode Nonvolatile Defined Own.
  apply core_load_load'. apply (mapsto_core_load ch v sh (b, Ptrofs.unsigned ofs)).
  change ((res_predicates.address_mapsto ch v sh (b, Ptrofs.unsigned ofs) * TT)%logic (m_phi jm)).
  eapply use_derives; [|exact Own]. apply sepcon_derives; [|apply VST.msl.seplog.derives_refl].
  unfold mapsto. rewrite Mode, Nonvolatile. destruct (readable_share_dec sh); [|contradiction].
  apply orp_left; normalize; contradiction || auto.
Qed.

Lemma from_frame jm (P Q R : mpred) : (P |-- Q) ->
  (P * R)%logic (m_phi jm) -> (Q * TT)%logic (m_phi jm).
Proof. intros HP H; eapply use_derives; [|exact H]. apply sepcon_derives; [exact HP | apply TT_right]. Qed.

Definition uchar_value (b : byte) := Vint (Int.repr (Byte.unsigned b)).
Definition byte_array {cs : compspecs} sh bs p :=
  @data_at cs sh (tarray tuchar (Zlength bs)) (map uchar_value bs) p.

Lemma load_uchar_byte m b z x :
  Mem.load Mint8unsigned m b z = Some (uchar_value x) -> Mem.loadbytes m b z 1 = Some [Byte x].
Proof.
  intro Load. apply Mem.load_loadbytes in Load as (bs & Bytes & Decoded).
  pose proof (Mem.loadbytes_length _ _ _ _ _ Bytes) as One. change (List.length bs = 1%nat) in One.
  destruct bs as [|[|y|v q i] [|h tail]]; try discriminate One; try discriminate Decoded.
  change (Mem.loadbytes m b z 1 = Some [Byte y]) in Bytes.
  change (uchar_value x = Vint (Int.zero_ext 8 (Int.repr (Byte.unsigned y + 0)))) in Decoded.
  rewrite Z.add_0_r in Decoded.
  assert (Int.repr (Byte.unsigned x) = Int.zero_ext 8 (Int.repr (Byte.unsigned y))) as Eq
    by (unfold uchar_value in Decoded; congruence).
  apply (f_equal Int.unsigned) in Eq. pose proof (Byte.unsigned_range x). pose proof (Byte.unsigned_range y).
  rewrite Int.zero_ext_mod in Eq by (change (0 <= 8 < 32); lia).
  rewrite !Int.unsigned_repr in Eq by rep_lia.
  change (Byte.unsigned x = Byte.unsigned y mod 256) in Eq.
  rewrite Z.mod_small in Eq by exact H0.
  assert (x = y) as -> by (rewrite <- (Byte.repr_unsigned x), <- (Byte.repr_unsigned y), Eq; reflexivity).
  exact Bytes.
Qed.

Lemma data_at_facts_in_frame {cs : compspecs} jm sh t v p R :
  (@data_at cs sh t v p * R)%logic (m_phi jm) -> @field_compatible cs t [] p.
Proof.
  intro H. pose proof (from_frame jm _ _ R (data_at_local_facts sh t v p) H) as F.
  destruct F as (r1 & r2 & _ & [Compatible _] & _). exact Compatible.
Qed.

Lemma byte_array_load {cs : compspecs} jm sh bs b ofs : readable_share sh ->
  (@byte_array cs sh bs (Vptr b ofs) * TT)%logic (m_phi jm) ->
  Mem.loadbytes (m_dry jm) b (Ptrofs.unsigned ofs) (Zlength bs) = Some (map Byte bs).
Proof.
  intro Read. revert ofs. induction bs as [|x tail IH]; intros ofs Own.
  - rewrite Zlength_nil. apply Mem.loadbytes_empty; lia.
  - pose proof (data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
    unfold byte_array in Own. change (map uchar_value (x :: tail)) with ([uchar_value x] ++ map uchar_value tail) in Own.
    rewrite Zlength_cons in Own. rewrite (split2_data_at_Tarray_app 1) in Own
      by (autorewrite with sublist; lia).
    rewrite data_at_tuchar_singleton_array_eq in Own.
    replace (Z.succ (Zlength tail) - 1) with (Zlength tail) in Own by lia.
    rewrite field_address0_offset in Own.
    2: { eapply field_compatible0_cons_Tarray; try reflexivity.
         - rewrite Zlength_cons in Fit; exact Fit.
         - pose proof (Zlength_nonneg tail). lia. }
    change (nested_field_offset (tarray tuchar (Z.succ (Zlength tail))) [ArraySubsc 1]) with 1 in Own.
    assert (Ptrofs.unsigned ofs + 1 <= Ptrofs.max_unsigned) as Within.
    { destruct Fit as (_ & _ & Fit & _). unfold size_compatible in Fit.
      change (Ptrofs.unsigned ofs + 1 * Z.max 0 (Zlength (x :: tail)) < Ptrofs.modulus) in Fit.
      rewrite Zlength_cons in Fit. unfold Ptrofs.max_unsigned. pose proof (Zlength_nonneg tail). lia. }
    rewrite sepcon_assoc in Own.
    assert ((mapsto sh tuchar (Vptr b ofs) (uchar_value x) * TT)%logic (m_phi jm)) as Cell.
    { eapply from_frame; [|exact Own].
      rewrite (mapsto_data_at' sh tuchar (uchar_value x) (uchar_value x) (Vptr b ofs)); try reflexivity.
      - apply VST.msl.seplog.derives_refl.
      - eapply data_at_facts_in_frame. exact Own.
      - apply JMeq_refl. }
    pose proof (readable_mapsto_load jm sh tuchar Mint8unsigned b ofs (uchar_value x) Read eq_refl eq_refl ltac:(discriminate) Cell) as Loaded.
    apply load_uchar_byte in Loaded.
    assert ((byte_array sh tail (offset_val 1 (Vptr b ofs)) * TT)%logic (m_phi jm)) as Rest.
    { unfold byte_array.
      rewrite <- sepcon_assoc, (sepcon_comm (data_at sh tuchar _ _)), sepcon_assoc in Own.
      eapply from_frame; [apply VST.msl.seplog.derives_refl | exact Own]. }
    apply IH in Rest. unfold offset_val in Rest.
    rewrite <- (Ptrofs.repr_unsigned ofs), ptrofs_add_repr, Ptrofs.unsigned_repr in Rest
      by (pose proof (Ptrofs.unsigned_range ofs); lia).
    rewrite Zlength_cons. replace (Z.succ (Zlength tail)) with (1 + Zlength tail) by lia.
    change (Mem.loadbytes (m_dry jm) b (Ptrofs.unsigned ofs) (1 + Zlength tail) =
      Some ([Byte x] ++ map Byte tail)).
    apply (Mem.loadbytes_concat _ _ _ 1 (Zlength tail) [Byte x] (map Byte tail));
      try assumption; pose proof (Zlength_nonneg tail); lia.
Qed.

Lemma unsigned_offset b ofs n : 0 <= n -> Ptrofs.unsigned ofs + n <= Ptrofs.max_unsigned ->
  offset_val n (Vptr b ofs) = Vptr b (Ptrofs.repr (Ptrofs.unsigned ofs + n)).
Proof.
  intros _ _. unfold offset_val.
  rewrite <- (Ptrofs.repr_unsigned ofs) at 1. now rewrite ptrofs_add_repr.
Qed.

Lemma vector_load jm v b ofs : vector_ok v ->
  payload_address (vector_payload v) = Vptr b ofs ->
  (payload_at (vector_payload v) * TT)%logic (m_phi jm) ->
  exists start, vector_address v = Vptr b start /\
    Mem.loadbytes (m_dry jm) b (Ptrofs.unsigned start) (vector_size v) = Some (map Byte (vector_bytes v)).
Proof.
  intros (_ & Read & Within & _) Ptr Own.
  change ((byte_array (payload_share (vector_payload v)) (payload_bytes (vector_payload v))
              (payload_address (vector_payload v)) * TT)%logic (m_phi jm)) in Own.
  rewrite Ptr in Own.
  pose proof (data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  destruct Fit as (_ & _ & Space & _). unfold size_compatible in Space.
  set (bs := payload_bytes (vector_payload v)) in *.
  change (Ptrofs.unsigned ofs + 1 * Z.max 0 (Zlength bs) < Ptrofs.modulus) in Space.
  unfold vector_size, vector_bytes, vector_address. fold bs. rewrite Ptr.
  pose proof (byte_array_load jm _ _ _ _ Read Own) as Load.
  pose proof (Zlength_nonneg bs). rewrite Z.max_r in Space by lia.
  rewrite Zlength_correct in Space.
  replace (Zlength bs) with (Z.of_nat (vector_offset v) + Zlength (skipn (vector_offset v) bs)) in Load
    by (rewrite !Zlength_correct, length_skipn; lia).
  assert (Ptrofs.unsigned ofs + Z.of_nat (vector_offset v) <= Ptrofs.max_unsigned) as Offset.
  { unfold Ptrofs.max_unsigned. change (vector_offset v < List.length bs)%nat in Within. lia. }
  rewrite (unsigned_offset b ofs) by lia. eexists. split; [reflexivity |].
  rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range ofs); lia).
  apply Mem.loadbytes_split in Load as (first & rest & First & Last & Full);
    try (pose proof (Zlength_nonneg (skipn (vector_offset v) bs)); lia).
  rewrite Last. f_equal. rewrite <- skipn_map, Full, skipn_app.
  pose proof (Mem.loadbytes_length _ _ _ _ _ First) as PrefixLength.
  rewrite Nat2Z.id in PrefixLength. rewrite <- PrefixLength at 1 2.
  rewrite skipn_all, Nat.sub_diag. reflexivity.
Qed.

Lemma iovec_fields v p :
  data_at Tsh t_iovec (vector_repr v) p =
  (field_at Tsh t_iovec [StructField _iov_base] (vector_address v) p *
   field_at Tsh t_iovec [StructField _iov_len] (word64 (vector_size v)) p)%logic.
Proof.
  unfold_data_at (data_at Tsh t_iovec (vector_repr v) p).
  reflexivity.
Qed.

Lemma iovec_fits b ofs f :
  field_compatible t_iovec [] (Vptr b ofs) ->
  in_members f (co_members (get_co _iovec)) ->
  field_compatible t_iovec [StructField f] (Vptr b ofs).
Proof.
  rewrite field_compatible_cons.
  change (field_compatible t_iovec [] (Vptr b ofs) ->
          in_members f (co_members (get_co _iovec)) ->
          in_members f (co_members (get_co _iovec)) /\ field_compatible t_iovec [] (Vptr b ofs)).
  auto.
Qed.

Lemma iovec_load jm v b ofs R : vector_ok v ->
  (data_at Tsh t_iovec (vector_repr v) (Vptr b ofs) * R)%logic (m_phi jm) ->
  Ptrofs.unsigned ofs + 16 <= Ptrofs.max_unsigned /\
  Mem.load Mptr (m_dry jm) b (Ptrofs.unsigned ofs) = Some (vector_address v) /\
  Mem.load Mint64 (m_dry jm) b (Ptrofs.unsigned ofs + 8) = Some (word64 (vector_size v)).
Proof.
  intros Ok Own.
  pose proof (data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  assert (Ptrofs.unsigned ofs + 16 <= Ptrofs.max_unsigned) as Bounds.
  { destruct Fit as (_ & _ & Space & _). change (Ptrofs.unsigned ofs + 16 < Ptrofs.modulus) in Space.
    unfold Ptrofs.max_unsigned; lia. }
  rewrite iovec_fields, sepcon_assoc in Own.
  split; [exact Bounds |]. split.
  - eapply (readable_mapsto_load jm Tsh (tptr tvoid) Mptr); try reflexivity;
      try apply readable_share_top.
    + pose proof (vector_address_isptr _ Ok) as Ptr. intros E. rewrite E in Ptr. contradiction.
    + eapply from_frame; [|exact Own].
      assert (field_compatible t_iovec [StructField _iov_base] (Vptr b ofs)) as F
        by (apply iovec_fits; [exact Fit | vm_compute; auto]).
      rewrite <- (@mapsto_field_at TraceWriteAll.CompSpecs Tsh t_iovec [StructField _iov_base]
                    (vector_address v) (vector_address v) (Vptr b ofs) eq_refl eq_refl F (JMeq_refl _)).
      rewrite field_compatible_field_address by exact F.
      change (nested_field_offset t_iovec [StructField _iov_base]) with 0.
      rewrite isptr_offset_val_zero by exact I.
      apply VST.msl.seplog.derives_refl.
  - assert (Ptrofs.unsigned ofs + 8 <= Ptrofs.max_unsigned) as Inside by lia.
    rewrite <- (Ptrofs.unsigned_repr (Ptrofs.unsigned ofs + 8)) by (pose proof (Ptrofs.unsigned_range ofs); lia).
    eapply (readable_mapsto_load jm Tsh tulong Mint64); try reflexivity;
      try apply readable_share_top; try discriminate.
    rewrite <- sepcon_assoc, (sepcon_comm (field_at Tsh t_iovec [StructField _iov_base] _ _)), sepcon_assoc in Own.
    eapply from_frame; [|exact Own].
    assert (field_compatible t_iovec [StructField _iov_len] (Vptr b ofs)) as F
      by (apply iovec_fits; [exact Fit | vm_compute; auto]).
    rewrite <- (@mapsto_field_at TraceWriteAll.CompSpecs Tsh t_iovec [StructField _iov_len]
                  (word64 (vector_size v)) (word64 (vector_size v)) (Vptr b ofs) eq_refl eq_refl F (JMeq_refl _)).
    rewrite field_compatible_field_address by exact F.
    change (nested_field_offset t_iovec [StructField _iov_len]) with 8.
    rewrite unsigned_offset by lia.
    apply VST.msl.seplog.derives_refl.
Qed.

Lemma payload_member_frame entries p : In p entries ->
  payloads entries |-- (payload_at p * TT)%logic.
Proof.
  induction entries as [|h entries IH]; intro Member; [contradiction |].
  cbn [payloads map fold_right_sepcon]. destruct Member as [<- | Tail].
  - apply sepcon_derives; [apply VST.msl.seplog.derives_refl | apply TT_right].
  - rewrite sepcon_comm. eapply derives_trans; [apply sepcon_derives; [apply IH; exact Tail | apply TT_right] |].
    rewrite sepcon_assoc. apply sepcon_derives; [apply VST.msl.seplog.derives_refl | apply TT_right].
Qed.

Lemma plain_bytes_map bs : plain_bytes (map Byte bs) = Some bs.
Proof. induction bs; cbn [plain_bytes map]; [reflexivity | now rewrite IHbs]. Qed.

Theorem descriptors_decode jm rem original b ofs R :
  Forall vector_ok rem -> incl (map vector_payload rem) original ->
  (descriptors (Vptr b ofs) rem * (payloads original * R))%logic (m_phi jm) ->
  read_write_vectors (m_dry jm) b (Ptrofs.unsigned ofs) (List.length rem) = Some (map vector_bytes rem).
Proof.
  revert ofs R. induction rem as [|v rem IH]; intros ofs R Good Included Own; [reflexivity |].
  inversion Good as [|? ? Vgood Rgood]; subst.
  cbn [descriptors] in Own. rewrite sepcon_assoc in Own.
  destruct (iovec_load jm v b ofs _ Vgood Own) as (Bounds & Base & Len).
  assert (In (vector_payload v) original) as Member by (apply Included; cbn; auto).
  assert ((payload_at (vector_payload v) * TT)%logic (m_phi jm)) as Bytes.
  { eapply use_derives; [|exact Own].
    rewrite <- sepcon_assoc, (sepcon_comm _ (payloads original * R)%logic), sepcon_assoc.
    eapply derives_trans; [apply sepcon_derives; [apply payload_member_frame; exact Member | apply TT_right] |].
    rewrite sepcon_assoc. apply sepcon_derives; [apply VST.msl.seplog.derives_refl | apply TT_right]. }
  pose proof Vgood as (Ptr & _). destruct (payload_address (vector_payload v)) as [| | | | |p start] eqn:Addr;
    try contradiction.
  destruct (vector_load jm v p start Vgood Addr Bytes) as (start' & Vaddr & Vbytes).
  cbn [List.length read_write_vectors map]. rewrite Base, Vaddr, Len.
  unfold word64. rewrite Int64.unsigned_repr by (pose proof (vector_size_positive _ Vgood); rep_lia).
  rewrite Vbytes, plain_bytes_map.
  assert (Ptrofs.unsigned ofs + 16 = Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned ofs + 16))) as Unwrap
    by (symmetry; apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range ofs); lia).
  rewrite Unwrap at 1.
  rewrite (IH (Ptrofs.repr (Ptrofs.unsigned ofs + 16)) (R * data_at Tsh t_iovec (vector_repr v) (Vptr b ofs))%logic);
    [reflexivity | exact Rgood | |].
  - intros p' Tail. apply Included. cbn; auto.
  - rewrite <- unsigned_offset by lia.
    eapply use_derives; [|exact Own]. cancel.
Qed.

Definition vectors_frame table pre rem original ep old R :=
  (descriptors table pre * (descriptors (cursor table pre) rem *
    (payloads original * (errno_word ep old * R))))%logic.

(* The actual writev argument at the loop's current cursor decodes to the
   exact slice in the VST precondition, not merely a list of the right size. *)
Theorem decode_at_writev_call jm table pre rem original ep old R :
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original ep old R (m_phi jm) ->
  exists b ofs,
    cursor table pre = Vptr b ofs /\
    read_write_vectors (m_dry jm) b (Ptrofs.unsigned ofs)
      (Z.to_nat (Int.signed (Int.repr (Zlength rem)))) = Some (map vector_bytes rem).
Proof.
  intros Table Count (Retained & Good) Owned.
  pose proof (cursor_positive table pre Table) as Cursor.
  destruct (cursor table pre) as [| | | | |b ofs] eqn:At; try contradiction.
  exists b, ofs. split; [reflexivity |].
  rewrite Int.signed_repr by rep_lia. rewrite Zlength_correct, Nat2Z.id.
  unfold vectors_frame in Owned. rewrite At in Owned.
  eapply descriptors_decode with (original := original)
    (R := (descriptors table pre * (errno_word ep old * R))%logic); [exact Good | |].
  - rewrite <- Retained, map_app. intros p InTail. now apply in_or_app; right.
  - eapply use_derives; [|exact Owned]. cancel.
Qed.

Lemma errno_mapsto_address sh b ofs e : readable_share sh ->
  mapsto sh tint (Vptr b ofs) (Vint e) =
    res_predicates.address_mapsto Mint32 (Vint e) sh (b, Ptrofs.unsigned ofs).
Proof.
  intro Readable.
  unfold mapsto. cbn [access_mode type_is_volatile].
  destruct (readable_share_dec sh) as [Read|NoRead]; [|contradiction].
  apply pred_ext.
  - apply orp_left; normalize; try discriminate; auto.
  - apply orp_right1. normalize.
Qed.

Lemma errno_word_address {cs : compspecs} b ofs e : @field_compatible cs tint [] (Vptr b ofs) ->
  @data_at cs Tsh tint (Vint e) (Vptr b ofs) =
    res_predicates.address_mapsto Mint32 (Vint e) Tsh (b, Ptrofs.unsigned ofs).
Proof.
  intro Fit.
  rewrite <- (@mapsto_data_at' cs Tsh tint (Vint e) (Vint e) (Vptr b ofs)
                eq_refl eq_refl Fit (JMeq_refl _)).
  apply errno_mapsto_address, readable_share_top.
Qed.

Lemma errno_mapsto_load jm ep e R :
  (mapsto Ews tint ep (Vint e) * R)%logic (m_phi jm) -> Mem.loadv Mint32 (m_dry jm) ep = Some (Vint e).
Proof.
  intro Own. assert (Pointer : isptr ep).
  { destruct Own as (a & frame & Joined & CellOwn & FrameOwn).
    rewrite (mapsto_isptr Ews tint ep (Vint e)) in CellOwn. exact (proj1 CellOwn). }
  destruct ep as [| | | | |b ofs]; try contradiction.
  cbn [Mem.loadv]. apply (readable_mapsto_load jm Ews tint); try reflexivity; try discriminate.
  - apply writable_readable, writable_Ews.
  - eapply from_frame; [apply VST.msl.seplog.derives_refl|exact Own].
Qed.

Lemma writable_errno_share : writable0_share Tsh.
Proof. apply writable_writable0; apply writable_share_top. Qed.

Section ErrnoGhost.
Local Import juicy_base.

Lemma errno_mapsto_storev jm ep old new sh R :
  writable_share sh -> (mapsto sh tint ep (Vint old) * R)%logic (m_phi jm) ->
  exists jm', Mem.storev Mint32 (m_dry jm) ep (Vint new) = Some (m_dry jm') /\
    ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    (mapsto sh tint ep (Vint new) * R)%logic (m_phi jm').
Proof.
  intros Writable Own. assert (Readable : readable_share sh) by (now apply VST.veric.shares.writable_readable).
  assert (IsPtr : isptr ep).
  { destruct Own as (a & frame & Joined & CellOwn & FrameOwn).
    rewrite mapsto_isptr in CellOwn. exact (proj1 CellOwn). }
  destruct ep as [| | | | |b ofs]; try contradiction.
  rewrite errno_mapsto_address in Own by exact Readable.
  destruct Own as (a & frame & Joined & CellOwn & FrameOwn).
  assert (predicates_hered.exactly frame frame) as ExactFrame.
  { exists frame. split; [constructor 2 | reflexivity]. }
  assert ((res_predicates.address_mapsto Mint32 (Vint old) sh (b, Ptrofs.unsigned ofs) *
           predicates_hered.exactly frame)%logic (m_phi jm)) as Framed.
  { exists a, frame. auto. }
  assert (ByteWrite : writable0_share sh) by (now apply writable_writable0).
  destruct (address_mapsto_can_store jm Mint32 (Vint old) sh ByteWrite b ofs
    (Vint new) frame Framed (decode_encode_val_general (Vint new) Mint32 Mint32)) as (m' & Stored & After).
  exists (store_juicy_mem jm m' Mint32 b (Ptrofs.unsigned ofs) (Vint new) Stored).
  split; [exact Stored |]. split.
  { simpl m_phi. unfold inflate_store. apply ghost_of_make_rmap. }
  rewrite errno_mapsto_address by exact Readable.
  destruct After as (a' & frame' & Joined' & Cell' & y & Age & Ext).
  exists a', frame'. split; [exact Joined' |]. split; [exact Cell' |].
  eapply pred_upclosed; [exact Ext |]. eapply pred_nec_hereditary; eauto.
Qed.

Lemma errno_mapsto_store_frame_and_ghost jm pr old err R m' :
  (mapsto Ews tint (errno_cell pr) (Vint old) * R)%logic (m_phi jm) ->
  set_errno pr (m_dry jm) err = Some m' ->
  exists jm', m_dry jm' = m' /\ ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    (mapsto Ews tint (errno_cell pr) (int_arg err) * R)%logic (m_phi jm').
Proof.
  intros Own Store. destruct (errno_mapsto_storev _ _ _ (Int.repr err) _ _ writable_Ews Own)
    as (jm' & Stored & Ghost & After).
  unfold set_errno, int_arg in Store. exists jm'. split; [congruence|auto].
Qed.

Lemma errno_store_frame_and_ghost {cs : compspecs} jm pr old err R m' :
  (@data_at cs Tsh tint (Vint old) (errno_cell pr) * R)%logic (m_phi jm) ->
  set_errno pr (m_dry jm) err = Some m' ->
  exists jm', m_dry jm' = m' /\ ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
              (@data_at cs Tsh tint (int_arg err) (errno_cell pr) * R)%logic (m_phi jm').
Proof.
  intros Own Store. pose proof (data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  unfold set_errno, int_arg in Store |- *.
  pose proof (proj1 Fit) as IsPtr. destruct (errno_cell pr) as [| | | | |b ofs]; try contradiction.
  rewrite <- (@mapsto_data_at' cs Tsh tint _ _ _ eq_refl eq_refl Fit (JMeq_refl _)) in Own.
  destruct (errno_mapsto_storev _ _ _ (Int.repr err) _ _ writable_share_top Own) as (jm' & Stored & Ghost & After).
  exists jm'. split; [congruence|split; [exact Ghost|]].
  rewrite <- (@mapsto_data_at' cs Tsh tint _ _ _ eq_refl eq_refl Fit (JMeq_refl _)). exact After.
Qed.

End ErrnoGhost.

Lemma errno_store_frame {cs : compspecs} jm pr old err R m' :
  (@data_at cs Tsh tint (Vint old) (errno_cell pr) * R)%logic (m_phi jm) ->
  set_errno pr (m_dry jm) err = Some m' ->
  exists jm', m_dry jm' = m' /\
              (@data_at cs Tsh tint (int_arg err) (errno_cell pr) * R)%logic (m_phi jm').
Proof.
  intros Own Store.
  destruct (errno_store_frame_and_ghost jm pr old err R m' Own Store) as (jm' & Dry & _ & Owned).
  exists jm'. auto.
Qed.

Lemma vectors_errno_store_and_ghost jm pr table pre rem original old err R m' :
  vectors_frame table pre rem original (errno_cell pr) old R (m_phi jm) ->
  set_errno pr (m_dry jm) err = Some m' ->
  exists jm', m_dry jm' = m' /\ compcert_rmaps.R.ghost_of (m_phi jm') = compcert_rmaps.R.ghost_of (m_phi jm) /\
              vectors_frame table pre rem original (errno_cell pr) (Int.repr err) R (m_phi jm').
Proof.
  intros Own Store. unfold vectors_frame in *.
  set (unchanged := (descriptors table pre * (descriptors (cursor table pre) rem *
                        (payloads original * R)))%logic) in *.
  assert ((errno_word (errno_cell pr) old * unchanged)%logic (m_phi jm)) as AtErrno.
  { eapply use_derives; [|exact Own]. unfold unchanged. cancel. }
  destruct (errno_store_frame_and_ghost _ _ _ _ _ _ AtErrno Store) as (jm' & Dry & Ghost & After).
  exists jm'; split; [exact Dry |]. split; [exact Ghost |]. eapply use_derives; [|exact After]. unfold unchanged. cancel.
Qed.

Lemma vectors_errno_store jm pr table pre rem original old err R m' :
  vectors_frame table pre rem original (errno_cell pr) old R (m_phi jm) ->
  set_errno pr (m_dry jm) err = Some m' ->
  exists jm', m_dry jm' = m' /\
              vectors_frame table pre rem original (errno_cell pr) (Int.repr err) R (m_phi jm').
Proof.
  intros Own Store.
  destruct (vectors_errno_store_and_ghost _ _ _ _ _ _ _ _ _ _ Own Store) as (jm' & Dry & _ & After).
  exists jm'. auto.
Qed.

(* The application memory and output bytes follow the first-order call.
   Keep the ghost state available for the external oracle update. *)
Theorem writev_call_memory jm pr fd table pre rem original old out R sg args cc k result returned out' :
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell pr) old R (m_phi jm) ->
  regular_file_writev pr fd out
    (syscall "writev"%string sg args tlong cc [Vint fd; cursor table pre; count_val rem] k (m_dry jm))
    result returned out' ->
  exists n e jm',
    returned = Clight.Returnstate (word64 n) k (m_dry jm') /\
    (n = -1 \/ (0 <= n <= Int64.max_signed /\ n <= Zlength (flatten rem))) /\
    vectors_frame table pre rem original (errno_cell pr) e R (m_phi jm') /\
    compcert_rmaps.R.ghost_of (m_phi jm') = compcert_rmaps.R.ghost_of (m_phi jm) /\
    out' = out ++ firstn (Z.to_nat n) (flatten rem).
Proof.
  intros Table Count Good Own Call.
  destruct (decode_at_writev_call jm _ _ _ _ _ _ _ Table Count Good Own) as (b & ofs & At & Decoded).
  rewrite At in Call. unfold count_val in Call. inversion Call; subst.
  match goal with D : read_write_vectors _ _ _ _ = Some ?vs |- _ =>
    rewrite Decoded in D; inversion D; subst vs
  end.
  match goal with T : transfer _ _ _ _ _ _ _ _ |- _ => destruct T as [n Len Bound | m' Store | err m' Valid Err Store] end.
  - exists (Z.of_nat n), old, jm. split; [reflexivity |]. split.
    + right. rewrite Zlength_correct. unfold flatten. lia.
    + split; [exact Own |]. split; [reflexivity | now rewrite Nat2Z.id].
  - destruct (vectors_errno_store_and_ghost _ _ _ _ _ _ _ _ _ _ Own Store) as (jm' & Dry & Ghost & After).
    exists (-1), (Int.repr 4), jm'. rewrite Dry. repeat split; auto using app_nil_r.
  - destruct (vectors_errno_store_and_ghost _ _ _ _ _ _ _ _ _ _ Own Store) as (jm' & Dry & Ghost & After).
    exists (-1), (Int.repr err), jm'. rewrite Dry. repeat split; auto using app_nil_r.
Qed.

Theorem writev_call_post jm pr fd table pre rem original old out R sg args cc k result returned out' :
  isptr table -> 1 <= Zlength rem <= 1024 -> cursor_ok original pre rem ->
  vectors_frame table pre rem original (errno_cell pr) old R (m_phi jm) ->
  regular_file_writev pr fd out
    (syscall "writev"%string sg args tlong cc [Vint fd; cursor table pre; count_val rem] k (m_dry jm))
    result returned out' ->
  exists n e jm',
    returned = Clight.Returnstate (word64 n) k (m_dry jm') /\
    (n = -1 \/ (0 <= n <= Int64.max_signed /\ n <= Zlength (flatten rem))) /\
    vectors_frame table pre rem original (errno_cell pr) e R (m_phi jm') /\
    out' = out ++ firstn (Z.to_nat n) (flatten rem).
Proof.
  intros Table Count Good Own Call.
  destruct (writev_call_memory jm pr fd table pre rem original old out R sg args cc k result returned out'
      Table Count Good Own Call)
    as (n & e & jm' & Returned & Count' & Owned & _ & Bytes).
  exists n, e, jm'. auto.
Qed.
