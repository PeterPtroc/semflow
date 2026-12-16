From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Memdata Memory.
From SemFlow Require Import ProcessWritev TraceClight TraceWriteAll WritevMemory.
#[local] Existing Instance TraceWriteAll.CompSpecs.
Local Transparent mpred Nveric Sveric.

(* Several rows may reference the same ID. Only descriptors are mutated.
   Payload reads require no duplicated ownership of the underlying text. *)
Definition payload_image m table eb p := exists b ofs,
  payload_address p = Vptr b ofs /\ b <> table /\ b <> eb /\
  Ptrofs.unsigned ofs + Zlength (payload_bytes p) <= Ptrofs.max_unsigned /\
  Mem.loadbytes m b (Ptrofs.unsigned ofs) (Zlength (payload_bytes p)) = Some (map Byte (payload_bytes p)).
Definition payload_images m table eb original := forall p, In p original -> payload_image m table eb p.

Lemma payload_images_frame m m' table eb original :
  Mem.unchanged_on (fun b _ => b <> table /\ b <> eb) m m' ->
  payload_images m table eb original -> payload_images m' table eb original.
Proof.
  intros Keep Images p Inside. destruct (Images _ Inside) as (b & ofs & Addr & Bt & Be & Range & Load).
  exists b,ofs. refine (conj Addr (conj Bt (conj Be (conj Range _)))).
  eapply Mem.loadbytes_unchanged_on; [exact Keep|intros; now split|exact Load].
Qed.

Local Lemma vector_image_read m table eb v : vector_ok v -> payload_image m table eb (vector_payload v) ->
  exists b start, vector_address v = Vptr b start /\
    Mem.loadbytes m b (Ptrofs.unsigned start) (vector_size v) = Some (map Byte (vector_bytes v)).
Proof.
  intros (_ & _ & Within & _) (b & ofs & Ptr & _ & _ & Space & Load). exists b.
  set (bs := payload_bytes (vector_payload v)) in *.
  unfold vector_size, vector_bytes, vector_address. fold bs. rewrite Ptr.
  rewrite Zlength_correct in Space.
  replace (Zlength bs) with (Z.of_nat (vector_offset v) + Zlength (skipn (vector_offset v) bs)) in Load
    by (rewrite !Zlength_correct, length_skipn; lia).
  assert (Ptrofs.unsigned ofs + Z.of_nat (vector_offset v) <= Ptrofs.max_unsigned) as Offset by lia.
  rewrite (unsigned_offset b ofs) by lia. eexists. split; [reflexivity |].
  rewrite Ptrofs.unsigned_repr by (pose proof (Ptrofs.unsigned_range ofs); lia).
  apply Mem.loadbytes_split in Load as (first & rest & First & Last & Full);
    try (pose proof (Zlength_nonneg (skipn (vector_offset v) bs)); lia).
  rewrite Last. f_equal. rewrite <- skipn_map, Full, skipn_app.
  pose proof (Mem.loadbytes_length _ _ _ _ _ First) as PrefixLength.
  rewrite Nat2Z.id in PrefixLength. rewrite <- PrefixLength at 1 2.
  rewrite skipn_all, Nat.sub_diag. reflexivity.
Qed.

Lemma decode_images jm rem original b ofs eb R :
  Forall vector_ok rem -> incl (map vector_payload rem) original ->
  payload_images (m_dry jm) b eb original -> (descriptors (Vptr b ofs) rem * R)%logic (m_phi jm) ->
  read_write_vectors (m_dry jm) b (Ptrofs.unsigned ofs) (List.length rem) = Some (map vector_bytes rem).
Proof.
  revert ofs R. induction rem as [|v rem IH]; intros ofs R Good Included Images Own; [reflexivity |].
  inversion Good as [|? ? Vgood Rgood]; subst.
  cbn [descriptors] in Own. rewrite VST.msl.seplog.sepcon_assoc in Own.
  destruct (iovec_load jm v b ofs _ Vgood Own) as (Bounds & Base & Len).
  assert (In (vector_payload v) original) as Member by (apply Included; cbn; auto).
  destruct (vector_image_read _ _ _ _ Vgood (Images _ Member)) as (p & start & Vaddr & Vbytes).
  cbn [List.length read_write_vectors map]. rewrite Base, Vaddr, Len.
  unfold word64. rewrite Int64.unsigned_repr by (pose proof (vector_size_positive _ Vgood); rep_lia).
  rewrite Vbytes, plain_bytes_map.
  assert (Ptrofs.unsigned ofs + 16 = Ptrofs.unsigned (Ptrofs.repr (Ptrofs.unsigned ofs + 16))) as Unwrap
    by (symmetry; apply Ptrofs.unsigned_repr; pose proof (Ptrofs.unsigned_range ofs); lia).
  rewrite Unwrap at 1.
  rewrite (IH (Ptrofs.repr (Ptrofs.unsigned ofs + 16)) (R * data_at Tsh t_iovec (vector_repr v) (Vptr b ofs))%logic);
    [reflexivity | exact Rgood | |exact Images|].
  - intros p' Tail. apply Included. cbn; auto.
  - rewrite <- unsigned_offset by lia. eapply use_derives; [|exact Own]. cancel.
Qed.
