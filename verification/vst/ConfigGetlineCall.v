From Coq Require Import Lia Strings.Ascii Strings.String.
From VST.msl Require Import predicates_hered.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Maps Memdata.
From SemFlow Require Import ConfigClight ConfigLineInput ConfigGetline ConfigGetlineBuffer
  ConfigReadStart ConfigOwned ConfigHeapCalls ScalarStore StdioToken StdioHeapToken.
From SemFlow Require ConfigLibc ConfigNumber ConfigWords ProcessCore WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

Definition getline_signature := mksignature [AST.Xptr; AST.Xptr; AST.Xptr] AST.Xlong cc_default.
Definition getline_types := [tptr uchar_ptr; tptr tulong; tptr t_file].
Definition getline_external : Clight.fundef := Ctypes.External (EF_external "getline"%string getline_signature)
  getline_types tlong cc_default.
Definition getline_request line cap f k m := Clight.Callstate getline_external [line; cap; f] k m.

Theorem getline_external_generated : PTree.get _getline (prog_defmap ConfigClight.prog) = Some (Gfun getline_external).
Proof. vm_compute. reflexivity. Qed.

Definition input_stream_at (slot : nat) (f : val) (state : InputStream) := stdio_at slot f state.
Definition line_cells line cap buffer := (data_at Tsh uchar_ptr (buffer_pointer buffer) line *
  data_at Tsh tulong (buffer_capacity buffer) cap)%logic.
Definition getline_frame pr line cap f slot buffer state old other R :=
  (line_storage buffer other (line_cells line cap buffer *
    (ConfigNumber.errno_at (ProcessCore.errno_cell pr) old * (input_stream_at slot f state * R))))%logic.
Definition getline_return_frame pr line cap f slot buffer state current other reply R :=
  (getline_buffer_at reply buffer * (heap_ids (line_heap buffer other) *
    (line_cells line cap buffer * (ConfigNumber.errno_at (ProcessCore.errno_cell pr) current *
      (input_stream_at slot f state * R)))))%logic.

(* The application can see the final pointer, capacity, errno and the
   terminated byte prefix of a positive reply. A failed call can retain
   old storage, or leave storage acquired before the failure. *)
Inductive libc_getline pr line cap f before initial old :
  Clight.state -> option (list ascii) -> ReadStatus -> LineBuffer -> InputStream -> int -> Clight.state -> Prop :=
| RunGetline k m m1 m2 m3 m4 m5 reply status buffer state bytes current :
    Mem.loadv Mptr m line = Some (buffer_pointer before) ->
    Mem.loadv Mint64 m cap = Some (buffer_capacity before) ->
    Mem.loadv Mint32 m (ProcessCore.errno_cell pr) = Some (Vint old) ->
    getline_effect initial reply state status -> getline_errno status old current ->
    resize_line_buffer before m buffer m1 ->
    buffer_bytes_fit buffer bytes -> payload_accounts_for_reply reply bytes ->
    write_line_prefix buffer bytes m1 = Some m2 ->
    Mem.storev Mptr m2 line (buffer_pointer buffer) = Some m3 ->
    Mem.storev Mint64 m3 cap (buffer_capacity buffer) = Some m4 ->
    Mem.storev Mint32 m4 (ProcessCore.errno_cell pr) (Vint current) = Some m5 ->
    libc_getline pr line cap f before initial old (getline_request line cap f k m)
      reply status buffer state current (Clight.Returnstate (getline_value reply) k m5).

Theorem getline_owned_arguments jm pr line cap f slot buffer state old other R :
  getline_frame pr line cap f slot buffer state old other R (m_phi jm) ->
  Mem.loadv Mptr (m_dry jm) line = Some (buffer_pointer buffer) /\
  Mem.loadv Mint64 (m_dry jm) cap = Some (buffer_capacity buffer) /\
  Mem.loadv Mint32 (m_dry jm) (ProcessCore.errno_cell pr) = Some (Vint old).
Proof.
  intro Owned. unfold getline_frame, line_storage, line_cells, ConfigNumber.errno_at in Owned.
  set (line_cell := data_at Tsh uchar_ptr (buffer_pointer buffer) line) in Owned.
  set (cap_cell := data_at Tsh tulong (buffer_capacity buffer) cap) in Owned.
  set (err_cell := mapsto Ews tint (ProcessCore.errno_cell pr) (Vint old)) in Owned.
  set (frame := (buffer_at buffer * heap_ids (line_heap buffer other) * input_stream_at slot f state * R)%logic).
  split; [|split].
  - eapply (load_owned_scalar jm uchar_ptr Mptr) with (R := (cap_cell * err_cell * frame)%logic);
      try reflexivity; try apply JMeq_refl.
    + destruct buffer; discriminate.
    + fold line_cell. eapply WritevMemory.use_derives; [|exact Owned]. unfold frame. cancel.
  - eapply (load_owned_scalar jm tulong Mint64) with (R := (line_cell * err_cell * frame)%logic);
      try reflexivity; try apply JMeq_refl.
    + destruct buffer; discriminate.
    + fold cap_cell. eapply WritevMemory.use_derives; [|exact Owned]. unfold frame. cancel.
  - eapply (WritevMemory.errno_mapsto_load jm _ old) with (R := (line_cell * cap_cell * frame)%logic).
    fold err_cell. eapply WritevMemory.use_derives; [|exact Owned]. unfold frame.
    cancel.
Qed.

Local Lemma buffer_pointer_tc buffer : tc_val uchar_ptr (buffer_pointer buffer).
Proof. destruct buffer; [reflexivity | exact I]. Qed.
Local Lemma buffer_pointer_decodes buffer : decode_val Mptr (encode_val Mptr (buffer_pointer buffer)) = buffer_pointer buffer.
Proof.
  destruct buffer as [n | [b n]]; [reflexivity |].
  exact (decode_encode_val_general (Vptr b Ptrofs.zero) Mptr Mptr).
Qed.
Local Lemma buffer_capacity_decodes buffer : decode_val Mint64 (encode_val Mint64 (buffer_capacity buffer)) = buffer_capacity buffer.
Proof.
  destruct buffer as [n | a].
  - exact (decode_encode_val_general (Vlong n) Mint64 Mint64).
  - exact (decode_encode_val_general (size_word (id_size a)) Mint64 Mint64).
Qed.
Local Lemma buffer_capacity_tc buffer : tc_val tulong (buffer_capacity buffer).
Proof. destruct buffer; exact I. Qed.

Local Lemma getline_stores_cells jm line cap old updated R :
  (line_cells line cap old * R)%logic (m_phi jm) ->
  exists j1 j2,
    Mem.storev Mptr (m_dry jm) line (buffer_pointer updated) = Some (m_dry j1) /\
    Mem.storev Mint64 (m_dry j1) cap (buffer_capacity updated) = Some (m_dry j2) /\
    ghost_of (m_phi j2) = ghost_of (m_phi jm) /\
    (line_cells line cap updated * R)%logic (m_phi j2).
Proof.
  intro Owned. unfold line_cells in *.
  rewrite VST.msl.seplog.sepcon_assoc in Owned.
  destruct (scalar_store jm uchar_ptr Mptr (buffer_pointer old) (buffer_pointer updated) line _
    (buffer_pointer old) (buffer_pointer updated) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _)
    (buffer_pointer_tc updated) (buffer_pointer_decodes updated) Owned)
    as (j1 & Line & Ghost1 & Owned1).
  rewrite (VST.msl.seplog.sepcon_comm (data_at Tsh uchar_ptr _ line) _),
    VST.msl.seplog.sepcon_assoc in Owned1.
  destruct (scalar_store j1 tulong Mint64 (buffer_capacity old) (buffer_capacity updated) cap _
    (buffer_capacity old) (buffer_capacity updated) eq_refl eq_refl (JMeq_refl _) (JMeq_refl _)
    (buffer_capacity_tc updated) (buffer_capacity_decodes updated) Owned1)
    as (j2 & Cap & Ghost2 & Owned2).
  exists j1, j2. split; [exact Line |]. split; [exact Cap |]. split; [congruence |].
  eapply WritevMemory.use_derives; [|exact Owned2]. cancel.
Qed.

(* Once libc has selected a reply and allocation outcome, the owned
   memory enables all of the caller-visible writes of that reply. *)
Theorem getline_call_enabled jm pr line cap f k slot before initial old other R
    reply status buffer state current bytes resized :
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame pr line cap f slot before initial old other R (m_phi jm) ->
  getline_effect initial reply state status -> getline_errno status old current ->
  resize_line_buffer before (m_dry jm) buffer resized ->
  buffer_bytes_fit buffer bytes -> payload_accounts_for_reply reply bytes ->
  exists returned, libc_getline pr line cap f before initial old
    (getline_request line cap f k (m_dry jm)) reply status buffer state current returned.
Proof.
  intros Extent Heap Owned Effect Errno Resize Fit Reply.
  destruct (getline_owned_arguments _ _ _ _ _ _ _ _ _ _ _ Owned) as (Line & Cap & Err).
  destruct (getline_resize_preserves_frame _ _ _ _ _ _ Extent Heap Owned Resize)
    as (j1 & Dry1 & Extent1 & _ & Owned1).
  unfold line_storage in Owned1.
  destruct (getline_write_prefix_enabled _ _ _ _ Extent1 Fit Owned1) as (written & Write).
  destruct (getline_write_prefix_preserves_frame _ _ _ _ _ Extent1 Fit Write Owned1)
    as (j2 & Dry2 & _ & _ & Owned2).
  set (unchanged := (heap_ids (line_heap buffer other) * (buffer_bytes_at buffer bytes *
    (input_stream_at slot f initial * R)))%logic).
  assert (Cells : (line_cells line cap before *
    (ConfigNumber.errno_at (ProcessCore.errno_cell pr) old * unchanged))%logic (m_phi j2)).
  { eapply WritevMemory.use_derives; [|exact Owned2]. unfold unchanged. cancel. }
  destruct (getline_stores_cells j2 line cap before buffer _ Cells)
    as (j3 & j4 & SaveLine & SaveCap & _ & Owned4).
  assert (ErrnoCell : (ConfigNumber.errno_at (ProcessCore.errno_cell pr) old *
    (line_cells line cap buffer * unchanged))%logic (m_phi j4)).
  { eapply WritevMemory.use_derives; [|exact Owned4]. cancel. }
  unfold ConfigNumber.errno_at in ErrnoCell.
  destruct (WritevMemory.errno_mapsto_storev j4 (ProcessCore.errno_cell pr) old current Ews _ writable_Ews ErrnoCell)
    as (j5 & SaveErr & _ & _).
  rewrite Dry1 in Write. rewrite Dry2 in SaveLine.
  eexists. econstructor; eassumption.
Qed.

Local Lemma storev_nextblock ch m p v m' : Mem.storev ch m p v = Some m' -> Mem.nextblock m' = Mem.nextblock m.
Proof. destruct p; cbn [Mem.storev]; try discriminate. apply Mem.nextblock_store. Qed.

Local Lemma keep_heap_through_write ids jm jm' :
  heap_matches ids jm -> ghost_of (m_phi jm') = ghost_of (m_phi jm) ->
  Mem.nextblock (m_dry jm') = Mem.nextblock (m_dry jm) -> heap_matches ids jm'.
Proof.
  intros (Oracle & Live & Distinct) Ghost Next. unfold heap_matches. rewrite Ghost.
  split; [exact Oracle | split; [|exact Distinct]].
  unfold ConfigLibc.live_id_blocks, Mem.valid_block in *. now rewrite Next.
Qed.

(* Realize every modeled reply at the exact external state generated for
   getline. The final dry memory, not just its observed bytes, agrees. *)
Theorem getline_call_realizes_contract jm pr line cap f k slot before initial old other R reply status buffer state current returned :
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame pr line cap f slot before initial old other R (m_phi jm) ->
  libc_getline pr line cap f before initial old (getline_request line cap f k (m_dry jm))
    reply status buffer state current returned ->
  exists jm',
    returned = Clight.Returnstate (getline_value reply) k (m_dry jm') /\
    getline_effect initial reply state status /\ getline_errno status old current /\
    buffer_extent buffer /\ getline_buffer_fits reply buffer /\
    heap_matches (line_heap buffer other) jm' /\
    getline_return_frame pr line cap f slot buffer state current other reply R (m_phi jm').
Proof.
  intros Extent Heap Owned Called.
  inversion Called as [k0 m m1 m2 m3 m4 m5 rv st out next bytes e Line Cap Err Stream Errno Resize Fit Reply Write SaveLine SaveCap SaveErr]; subst; clear Called.
  unfold getline_frame in Owned.
  destruct (getline_resize_preserves_frame _ _ _ _ _ _ Extent Heap Owned Resize)
    as (jm1 & Dry1 & Extent1 & Heap1 & Owned1).
  unfold line_storage in Owned1. rewrite <- Dry1 in Write.
  destruct (getline_write_prefix_preserves_frame _ _ _ _ _ Extent1 Fit Write Owned1)
    as (jm2 & Dry2 & Ghost2 & Next2 & Owned2).
  assert (Heap2 : heap_matches (line_heap buffer other) jm2) by (eapply keep_heap_through_write; eassumption).
  set (unchanged := (heap_ids (line_heap buffer other) * (buffer_bytes_at buffer bytes *
    (input_stream_at slot f initial * R)))%logic).
  assert (OwnedCells : (line_cells line cap before * (ConfigNumber.errno_at (ProcessCore.errno_cell pr) old * unchanged))%logic (m_phi jm2)).
  { eapply WritevMemory.use_derives; [|exact Owned2]. unfold unchanged. cancel. }
  destruct (getline_stores_cells jm2 line cap before buffer _ OwnedCells) as (j3 & j4 & Cell3 & Cell4 & Ghost4 & Owned4).
  rewrite Dry2, SaveLine in Cell3. injection Cell3 as Dry3.
  rewrite <- Dry3, SaveCap in Cell4. injection Cell4 as Dry4.
  assert (Heap4 : heap_matches (line_heap buffer other) j4).
  { eapply keep_heap_through_write; [exact Heap2 | exact Ghost4 |].
    rewrite <- Dry4. pose proof (storev_nextblock _ _ _ _ _ SaveCap) as CapNext.
    pose proof (storev_nextblock _ _ _ _ _ SaveLine) as LineNext.
    now rewrite CapNext, LineNext, Dry2. }
  set (saved := (line_cells line cap buffer * unchanged)%logic).
  assert (OwnedErrno : (ConfigNumber.errno_at (ProcessCore.errno_cell pr) old * saved)%logic (m_phi j4)).
  { eapply WritevMemory.use_derives; [|exact Owned4]. unfold saved. cancel. }
  unfold ConfigNumber.errno_at in OwnedErrno.
  assert (ErrnoStore : ProcessCore.set_errno pr (m_dry j4) (Int.signed current) = Some m5).
  { unfold ProcessCore.set_errno, ProcessCore.int_arg. now rewrite Int.repr_signed, <- Dry4. }
  destruct (WritevMemory.errno_mapsto_store_frame_and_ghost _ _ _ _ _ _ OwnedErrno ErrnoStore)
    as (j5 & Dry5 & Ghost5 & Owned5).
  change ((ConfigNumber.errno_at (ProcessCore.errno_cell pr) (Int.repr (Int.signed current)) * saved)%logic (m_phi j5)) in Owned5.
  rewrite Int.repr_signed in Owned5.
  assert (Heap5 : heap_matches (line_heap buffer other) j5).
  { eapply keep_heap_through_write; [exact Heap4 | exact Ghost5 |]. rewrite Dry5, <- Dry4.
    eapply storev_nextblock. exact SaveErr. }
  set (resources := (line_cells line cap buffer * (ConfigNumber.errno_at (ProcessCore.errno_cell pr) current *
    (buffer_bytes_at buffer bytes * R)))%logic).
  assert (Stdio : (input_stream_at slot f initial * (heap_ids (line_heap buffer other) * resources))%logic (m_phi j5)).
  { eapply WritevMemory.use_derives; [|exact Owned5]. unfold resources, saved, unchanged. cancel. }
  destruct (stdio_update_preserves_heap_oracle j5 slot f initial state _ _ (proj1 Heap5) Stdio)
    as (jm' & (Dry & _ & _) & Oracle & New).
  pose proof (getline_written_buffer_supplies_contract buffer reply bytes Extent1 Fit Reply) as (Fits & Buffer).
  exists jm'. rewrite Dry, Dry5. split; [reflexivity |]. split; [exact Stream |]. split; [exact Errno |].
  split; [exact Extent1 |]. split; [exact Fits |]. split.
  - unfold heap_matches. rewrite Dry. split; [exact Oracle | exact (proj2 Heap5)].
  - unfold getline_return_frame. eapply WritevMemory.use_derives; [|exact New]. unfold resources, input_stream_at.
    sep_apply Buffer. cancel.
Qed.
