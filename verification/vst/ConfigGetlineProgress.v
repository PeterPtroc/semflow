From Coq Require Import Lia Strings.Ascii.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From SemFlow Require Import ConfigLineInput ConfigGetline ConfigGetlineBuffer ConfigGetlineCall
  ConfigOwned ConfigHeap ConfigHeapCalls.

Local Transparent mpred Nveric Sveric.

Local Lemma resize_for_reply jm buffer bytes R :
  Zlength bytes < Ptrofs.modulus -> buffer_extent buffer ->
  (buffer_at buffer * R)%logic (m_phi jm) ->
  exists fitted ready, resize_line_buffer buffer (m_dry jm) fitted ready /\ buffer_bytes_fit fitted bytes.
Proof.
  intros Bytes Extent Owned. destruct buffer as [old | a].
  - set (capacity := Z.max 120 (Zlength bytes)).
    assert (Bounds : 0 < capacity < Ptrofs.modulus).
    { unfold capacity. assert (120 < Ptrofs.modulus) by (vm_compute; reflexivity). lia. }
    destruct (Mem.alloc (m_dry jm) 0 capacity) as [m b] eqn:Allocated.
    exists (LiveBuffer (id_allocation b capacity)), m. split.
    + eapply AllocateLineBuffer; eassumption.
    + apply Z.le_max_r.
  - destruct (zle (Zlength bytes) (id_size a)) as [Fits | Grow].
    + exists (LiveBuffer a), (m_dry jm). split; [constructor | exact Fits].
    + destruct (free_call_preserves_frame jm a [] R Clight.Kstop (proj1 Extent) Owned)
        as (m1 & Released & _).
      destruct (Mem.alloc m1 0 (Zlength bytes)) as [m2 b] eqn:Allocated.
      exists (LiveBuffer (id_allocation b (Zlength bytes))), m2. split.
      * eapply GrowLineBuffer; [lia | exact Released | exact Allocated].
      * apply Z.le_refl.
Qed.

(* Non-vacuity of the normal library transition in the model. The
   resource premise concerns the ssize_t limit of a single read, not
   the grammar or a bound on the number of input records. *)
Theorem normal_getline_reply_enabled jm pr line cap f k slot before initial old other R :
  has_error initial = false -> (at_eof initial = true -> unread initial = []) ->
  (forall reply after, normal_read initial reply after -> reply_fits reply) ->
  buffer_extent before -> heap_matches (line_heap before other) jm ->
  getline_frame pr line cap f slot before initial old other R (m_phi jm) ->
  exists reply after fitted returned,
    normal_read initial reply after /\
    libc_getline pr line cap f before initial old (getline_request line cap f k (m_dry jm))
      reply CleanRead fitted after old returned.
Proof.
  intros Clean Coherent Representable Extent Heap Own.
  destruct initial as [remaining eof error]. cbn in Clean, Coherent. subst error.
  destruct (normal_read_exists remaining eof Coherent) as (reply & after & Read).
  pose proof (Representable _ _ Read) as Fit.
  set (bytes := match reply with Some payload => line_bytes payload | None => [] end).
  assert (Space : Zlength bytes < Ptrofs.modulus).
  { unfold bytes. destruct reply as [payload |]; [|rewrite Zlength_nil; vm_compute; reflexivity].
    rewrite line_bytes_size.
    change (0 < Zlength payload < 9223372036854775807) in Fit.
    change (Zlength payload + 1 < 18446744073709551616). lia. }
  unfold getline_frame, line_storage in Own.
  destruct (resize_for_reply _ _ _ _ Space Extent Own) as (fitted & ready & Resize & Fits).
  assert (Effect : getline_effect (input_stream remaining eof false) reply after CleanRead)
    by (constructor; assumption).
  assert (Payload : payload_accounts_for_reply reply bytes) by (destruct reply; reflexivity || exact I).
  destruct (getline_call_enabled jm pr line cap f k slot before _ old other R reply CleanRead fitted after
    old bytes ready Extent Heap Own Effect I Resize Fits Payload) as (returned & Called).
  exists reply, after, fitted, returned. exact (conj Read Called).
Qed.
