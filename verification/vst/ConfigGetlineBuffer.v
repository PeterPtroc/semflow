From Coq Require Import Lia Strings.Ascii.
From VST.msl Require Import predicates_hered.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From SemFlow Require Import ConfigOwned ConfigGetline ConfigHeap ConfigHeapCalls ConfigBufferMemory HeapOracle.
From SemFlow Require ConfigClight ConfigLibc ConfigWords WritevMemory ProcessCore.

#[local] Existing Instance ConfigWords.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

(* This records the caller-visible allocation after one library call.
   Any allocator-internal moves are unobservable. A grown allocation is
   represented by a fresh CompCert block, including when a native allocator
   can grow at the same machine address. The caller must not observe a
   stale alias to the replaced block. *)
Inductive resize_line_buffer : LineBuffer -> mem -> LineBuffer -> mem -> Prop :=
| KeepLineBuffer buffer m : resize_line_buffer buffer m buffer m
| SetNullCapacity old n m : resize_line_buffer (NoBuffer old) m (NoBuffer n) m
| AllocateLineBuffer old cap m m' b :
    0 < cap < Ptrofs.modulus -> Mem.alloc m 0 cap = (m', b) ->
    resize_line_buffer (NoBuffer old) m (LiveBuffer (id_allocation b cap)) m'
| GrowLineBuffer a cap m released m' b :
    id_size a < cap < Ptrofs.modulus ->
    Mem.free m (id_block a) 0 (id_size a) = Some released ->
    Mem.alloc released 0 cap = (m', b) ->
    resize_line_buffer (LiveBuffer a) m (LiveBuffer (id_allocation b cap)) m'.

Definition line_heap buffer other := buffer_members buffer ++ other.
Definition line_storage buffer other R := (buffer_at buffer * (heap_ids (line_heap buffer other) * R))%logic.

Local Lemma install_line_buffer jm cap b ready other R :
  0 < cap < Ptrofs.modulus -> Mem.alloc (m_dry jm) 0 cap = (ready, b) ->
  heap_matches other jm -> (heap_ids other * R)%logic (m_phi jm) ->
  exists jm', m_dry jm' = ready /\ heap_matches (id_allocation b cap :: other) jm' /\
    line_storage (LiveBuffer (id_allocation b cap)) other R (m_phi jm').
Proof.
  intros Fit Alloc (Oracle & Live & Distinct) Owned.
  destruct (alloc_buffer_preserves_frame jm cap ready b _ ltac:(lia) Alloc Owned)
    as (allocated & Allocated & Ghost & Framed).
  set (a := id_allocation b cap).
  assert (Tagged : (has_ext (heap_members other) * (allocation_at a * R))%logic (m_phi allocated)).
  { eapply WritevMemory.use_derives; [|exact Framed]. unfold a, heap_ids. cancel. }
  assert (At : hd_error (ghost_of (m_phi allocated)) = Some (oracle_entry (heap_members other))) by now rewrite Ghost.
  destruct (replace_oracle_preserves_frame (heap_members other) (heap_members (a :: other)) allocated _ At Tagged)
    as (jm' & Memory & _ & _ & NewGhost & Replaced).
  exists jm'. rewrite Allocated in Memory. split; [exact Memory |]. split.
  - unfold heap_matches. rewrite NewGhost, Memory. split; [reflexivity |]. split.
    + constructor.
      * cbn [a id_block]. eapply Mem.valid_new_block; exact Alloc.
      * unfold ConfigLibc.live_id_blocks in *. eapply Forall_impl; [|exact Live].
        intros x Valid. eapply Mem.valid_block_alloc; eassumption.
    + cbn [map a id_block]. constructor; [|exact Distinct].
      intro Member. apply in_map_iff in Member as (x & <- & Present).
      unfold ConfigLibc.live_id_blocks in Live. rewrite Forall_forall in Live. eapply Mem.fresh_block_alloc; [exact Alloc | now apply Live].
  - eapply WritevMemory.use_derives; [|exact Replaced].
    unfold line_storage, line_heap, heap_ids. cbn [buffer_members buffer_at List.app]. cancel.
Qed.

Theorem getline_resize_preserves_frame jm buffer updated ready other R :
  buffer_extent buffer -> heap_matches (line_heap buffer other) jm -> line_storage buffer other R (m_phi jm) ->
  resize_line_buffer buffer (m_dry jm) updated ready ->
  exists jm', m_dry jm' = ready /\ buffer_extent updated /\
    heap_matches (line_heap updated other) jm' /\ line_storage updated other R (m_phi jm').
Proof.
  intros Extent Heap Owned Resize. inversion Resize; subst; clear Resize.
  - exists jm. auto.
  - exists jm. auto.
  - assert (Frame : (heap_ids other * R)%logic (m_phi jm)).
    { unfold line_storage, line_heap in Owned. cbn [buffer_at buffer_members List.app] in Owned.
      now rewrite VST.msl.seplog.sepcon_comm, VST.msl.seplog.sepcon_emp in Owned. }
    destruct (install_line_buffer jm cap b ready other R ltac:(assumption) ltac:(assumption) Heap Frame)
      as (jm' & Dry & NewHeap & Frame').
    exists jm'. split; [exact Dry |]. split; [cbn [buffer_extent id_size]; assumption |]. auto.
  - cbn [buffer_extent] in Extent. unfold line_storage, line_heap in Owned.
    cbn [buffer_at buffer_members List.app] in Owned, Heap.
    destruct (free_call_realizes_contract jm a other R Clight.Kstop (proj1 Extent) Heap Owned)
      as (m1 & jm1 & Freed & Memory & Heap1 & Owned1).
    assert (Mem.free (m_dry jm) (id_block a) 0 (id_size a) = Some m1) as Free.
    { inversion Freed; subst. eapply free_head_effect; [exact (proj2 (proj2 Heap)) | eassumption]. }
    assert (m1 = released) as -> by congruence.
    destruct (install_line_buffer jm1 cap b ready other R ltac:(lia) ltac:(now rewrite Memory) Heap1 Owned1)
      as (jm' & Dry & NewHeap & NewOwned).
    exists jm'. split; [exact Dry |]. split; [cbn [buffer_extent id_size]; lia |]. auto.
Qed.

Definition buffer_bytes_fit buffer (bytes : list byte) := match buffer with
  | NoBuffer _ => bytes = []
  | LiveBuffer a => Zlength bytes <= id_size a
  end.

Definition write_line_prefix buffer (bytes : list byte) m := match bytes, buffer with
  | [], _ => Some m
  | _ :: _, NoBuffer _ => None
  | _ :: _, LiveBuffer a => Mem.storebytes m (id_block a) 0 (map Byte bytes)
  end.

(* Reuse VST's full-share permission check to enable the prefix store. *)
Theorem getline_write_prefix_enabled jm buffer bytes R :
  buffer_extent buffer -> buffer_bytes_fit buffer bytes ->
  (buffer_at buffer * R)%logic (m_phi jm) ->
  exists ready, write_line_prefix buffer bytes (m_dry jm) = Some ready.
Proof.
  intros Extent Fit Owned. destruct bytes as [|c bytes]; [eexists; reflexivity |].
  destruct buffer as [old | a]; [discriminate Fit |].
  cbn [buffer_extent buffer_bytes_fit buffer_at write_line_prefix] in *.
  destruct (free_call_preserves_frame jm a [] R Clight.Kstop (proj1 Extent) Owned)
    as (released & Free & _).
  assert (Write : Mem.range_perm (m_dry jm) (id_block a) 0
      (0 + Z.of_nat (List.length (map Byte (c :: bytes)))) Cur Writable).
  { rewrite <- Zlength_correct, Zlength_map, Z.add_0_l.
    intros pos Bounds. eapply (Mem.perm_implies _ _ _ _ Freeable); [|constructor].
    apply (Mem.free_range_perm _ _ _ _ _ Free). lia. }
  destruct (Mem.range_perm_storebytes _ _ _ _ Write) as (ready & Store). now exists ready.
Qed.

Definition sized_buffer a n := id_allocation (id_block a) n.
Definition buffer_tail a n := memory_block Tsh (id_size a - n) (offset_val n (id_pointer a)).
Definition stored_prefix a bytes :=
  (WritevMemory.byte_array Tsh bytes (id_pointer a) * buffer_tail a (Zlength bytes))%logic.
Definition buffer_bytes_at buffer bytes := match buffer, bytes with
  | _, [] => buffer_at buffer
  | LiveBuffer a, _ :: _ => stored_prefix a bytes
  | NoBuffer _, _ :: _ => FF
  end.

Local Lemma split_buffer_prefix a n : 0 <= n <= id_size a -> id_size a < Ptrofs.modulus ->
  allocation_at a = (allocation_at (sized_buffer a n) * buffer_tail a n)%logic.
Proof.
  intros Size Fits. unfold buffer_tail, allocation_at, sized_buffer, id_pointer. cbn [id_size id_block].
  replace (id_size a) with (n + (id_size a - n)) at 1 by lia.
  change Ptrofs.zero with (Ptrofs.repr 0).
  rewrite memory_block_split by lia. cbn [offset_val]. now rewrite Ptrofs.add_zero_l, Z.add_0_l.
Qed.

Theorem getline_write_prefix_preserves_frame jm buffer bytes ready R :
  buffer_extent buffer -> buffer_bytes_fit buffer bytes ->
  write_line_prefix buffer bytes (m_dry jm) = Some ready ->
  (buffer_at buffer * R)%logic (m_phi jm) ->
  exists jm', m_dry jm' = ready /\ ghost_of (m_phi jm') = ghost_of (m_phi jm) /\
    Mem.nextblock (m_dry jm') = Mem.nextblock (m_dry jm) /\
    (buffer_bytes_at buffer bytes * R)%logic (m_phi jm').
Proof.
  intros Extent Fit Store Owned.
  destruct bytes as [|c bytes].
  - cbn [write_line_prefix] in Store. injection Store as <-.
    exists jm. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    destruct buffer; exact Owned.
  - destruct buffer as [old | a]; [discriminate Store |].
    cbn [buffer_extent buffer_bytes_fit write_line_prefix buffer_at buffer_bytes_at] in *.
    set (n := Zlength (c :: bytes)) in *.
    assert (Bound : 0 < n < Ptrofs.modulus)
      by (unfold n in *; rewrite Zlength_cons in *; pose proof (Zlength_nonneg bytes); lia).
    rewrite (split_buffer_prefix a n ltac:(lia) (proj2 Extent)), VST.msl.seplog.sepcon_assoc in Owned.
    destruct (write_owned_bytes_preserves_frame jm (id_block a) (c :: bytes) ready _ Bound Store Owned)
      as (jm' & Dry & Ghost & Written).
    exists jm'. split; [exact Dry |]. split; [exact Ghost |]. split.
    + rewrite Dry. eapply Mem.nextblock_storebytes; exact Store.
    + unfold stored_prefix, id_pointer. fold n. now rewrite VST.msl.seplog.sepcon_assoc.
Qed.

Definition payload_accounts_for_reply reply bytes := match reply with
  | None => True
  | Some line => bytes = line_bytes line
  end.

(* A negative return may have written a prefix into the retained buffer.
   That prefix remains private and is discarded by the C cleanup path. *)
Theorem getline_written_buffer_supplies_contract buffer reply bytes :
  buffer_extent buffer -> buffer_bytes_fit buffer bytes -> payload_accounts_for_reply reply bytes ->
  getline_buffer_fits reply buffer /\ (buffer_bytes_at buffer bytes |-- getline_buffer_at reply buffer).
Proof.
  intros Extent Fit Reply. destruct reply as [line |].
  - cbn in Reply. subst bytes. pose proof (line_bytes_size line) as Nonempty.
    pose proof (Zlength_nonneg line). destruct buffer as [old | a].
    + cbn [buffer_bytes_fit] in Fit. rewrite Fit, Zlength_nil in Nonempty. lia.
    + split; [exact Fit |]. unfold buffer_bytes_at, line_bytes, ConfigNumber.token_bytes.
      destruct line; cbn [map List.app]; apply VST.msl.seplog.derives_refl.
  - split; [exact I |]. destruct buffer as [old | a], bytes as [| c bytes];
      cbn [buffer_extent buffer_bytes_fit buffer_bytes_at getline_buffer_at buffer_at] in *;
      try discriminate; try apply VST.msl.seplog.derives_refl.
    unfold stored_prefix, WritevMemory.byte_array.
    set (n := Zlength (c :: bytes)) in *.
    rewrite (split_buffer_prefix a n ltac:(pose proof (Zlength_nonneg (c :: bytes)); fold n in H; lia) (proj2 Extent)).
    apply VST.msl.seplog.sepcon_derives; [|apply VST.msl.seplog.derives_refl].
    eapply VST.msl.seplog.derives_trans; [apply data_at_memory_block |].
    change (memory_block Tsh (1 * Z.max 0 n) (id_pointer a) |-- allocation_at (sized_buffer a n)).
    rewrite Z.mul_1_l, Z.max_r by apply Zlength_nonneg. apply VST.msl.seplog.derives_refl.
Qed.
