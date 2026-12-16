From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Memdata Memory.
From SemFlow Require Import ProcessCore InitialMemoryFrame ProductionSharedFrame TraceRecordProof.
From SemFlow Require TraceRecordWrite WorkerSpawnResources WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation slice m b z n := (dry_slice m Tsh (b, z) n).

Local Lemma shared_compatible b path :
  legal_nested_field t_shared path -> field_compatible t_shared path (ptr b).
Proof.
  intro Legal. unfold field_compatible, align_compatible, size_compatible.
  split; [exact I|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
  split; [apply la_env_cs_sound; reflexivity|exact Legal].
Qed.

Local Transparent mpred Nveric Sveric.
Local Lemma uint_from_slice m b z n w :
  0 <= z <= Ptrofs.max_unsigned -> field_compatible tuint [] (Vptr b (Ptrofs.repr z)) ->
  Mem.load Mint32 m b z = Some (vint n) ->
  slice m b z 4 w -> data_at Tsh tuint (vint n) (Vptr b (Ptrofs.repr z)) w.
Proof.
  intros Bounds Fit Load. rewrite <- (mapsto_data_at' Tsh tuint (vint n) (vint n) _ eq_refl eq_refl Fit (JMeq_refl _)).
  intro Own. eapply dry_slice_scalar with (m := m) (ch := Mint32);
    [reflexivity|reflexivity|apply readable_share_top|exact I| |]; rewrite Ptrofs.unsigned_repr by exact Bounds; assumption.
Qed.

Local Lemma count_from_slice m b i w :
  Mem.load Mint32 m b 788 = Some (vint i) -> slice m b 788 4 w -> trace_count (ptr b) i w.
Proof.
  intro Load. assert (Fit : field_compatible t_shared count_path (ptr b)).
  { apply shared_compatible, compute_legal_nested_field_spec'. simpl_compute_legal_nested_field. constructor. }
  unfold trace_count. rewrite field_at_data_at, field_compatible_field_address by exact Fit.
  pose proof (field_compatible_nested_field _ _ _ Fit) as Field.
  exact (uint_from_slice m b 788 i w ltac:(rep_lia) Field Load).
Qed.

Local Lemma occupancy_from_slice m b lane n w :
  0 <= lane < 2 -> Mem.load Mint32 m b (4 + 4*lane) = Some (vint n) ->
  slice m b (4 + 4*lane) 4 w -> field_at Tsh t_shared (occupancy_path lane) (vint n) (ptr b) w.
Proof.
  intros Bounds Load. assert (Fit : field_compatible t_shared (occupancy_path lane) (ptr b)).
  { apply shared_compatible, compute_legal_nested_field_spec'. simpl_compute_legal_nested_field.
    constructor; [exact Bounds|constructor]. }
  rewrite field_at_data_at, field_compatible_field_address by exact Fit.
  pose proof (field_compatible_nested_field _ _ _ Fit) as Field.
  change (field_compatible tuint [] (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr (4 + 4*lane))))) in Field.
  change (slice m b (4 + 4*lane) 4 w -> data_at Tsh tuint (vint n) (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr (4 + 4*lane)))) w).
  rewrite Ptrofs.add_zero_l in Field |- *. exact (uint_from_slice m b (4 + 4*lane) n w ltac:(rep_lia) Field Load).
Qed.

Local Lemma slot_from_slice m b i w :
  0 <= i < trace_cap -> slice m b (792 + 32*i) 32 w -> uncommitted (ptr b) i w.
Proof.
  intro Space. assert (Fit : field_compatible t_shared (slot_path i) (ptr b)).
  { apply shared_compatible, compute_legal_nested_field_spec'. simpl_compute_legal_nested_field.
    constructor; [exact Space|constructor]. }
  unfold uncommitted. destruct (zlt i trace_cap); [|lia]. unfold record_address.
  rewrite field_compatible_field_address by exact Fit.
  rewrite <- memory_block_data_at_ by exact (field_compatible_nested_field _ _ _ Fit).
  change (slice m b (792 + 32*i) 32 w -> memory_block Tsh 32 (Vptr b (Ptrofs.add Ptrofs.zero (Ptrofs.repr (792 + 32*i)))) w).
  rewrite Ptrofs.add_zero_l.
  intro Own. unfold trace_cap in Space.
  eapply dry_slice_memory_block with (m := m); [apply readable_share_top|lia| |];
    rewrite Ptrofs.unsigned_repr by rep_lia; [rep_lia|exact Own].
Qed.

Local Ltac cut_slice n tail own :=
  lazymatch type of own with
  | context[dry_slice ?m ?sh (?b, ?ofs) ?size] =>
      let Split := fresh "Split" in
      pose proof (dry_slice_split m sh b ofs n tail ltac:(lia) ltac:(lia)) as Split;
      replace (n + tail) with size in Split by lia;
      rewrite Split in own; clear Split
  end.

(* The count, both occupancies and one writable record are disjoint.
   No interpretation of the old bytes of the record is required. *)
Theorem refresh_trace_pool b bytes jm synced P i na nb :
  let region := Some (shared_view b bytes) in
  import_shared region (m_dry jm) = Some synced ->
  Mem.range_perm synced b 0 (Zlength bytes) Cur Freeable ->
  WorkerSpawnResources.private_assertion region P -> (P * TT)%logic (m_phi jm) ->
  0 <= i < trace_cap -> 824 + 32*i <= Zlength bytes ->
  Mem.load Mint32 synced b 788 = Some (vint i) ->
  Mem.load Mint32 synced b 4 = Some (vint na) -> Mem.load Mint32 synced b 8 = Some (vint nb) ->
  exists ready, m_dry ready = synced /\ level ready = level jm /\
    (trace_count (ptr b) i * (uncommitted (ptr b) i * TraceRecordWrite.occupancy_inputs b na nb (P * TT)))%logic (m_phi ready).
Proof.
  intros region Import Full Private Own Space Fit Count A B.
  destruct (refresh_shared_pool _ _ _ _ _ Import Full Private Own) as (ready & Dry & Level & pool & rest & J & Slice & Kept).
  exists ready. refine (conj Dry (conj Level _)).
  cut_slice 4 (Zlength bytes - 4) Slice. destruct Slice as (p & r & J0 & _ & S).
  cut_slice 4 (Zlength bytes - 8) S. destruct S as (a & s & J1 & Sa & S).
  cut_slice 4 (Zlength bytes - 12) S. destruct S as (d & t & J2 & Sb & S).
  cut_slice 776 (Zlength bytes - 788) S. destruct S as (q & u & J3 & _ & S).
  cut_slice 4 (Zlength bytes - 792) S. destruct S as (c & v & J4 & Sc & S).
  cut_slice (32*i) (Zlength bytes - 792 - 32*i) S. destruct S as (old & y & J5 & _ & S).
  cut_slice 32 (Zlength bytes - 824 - 32*i) S. destruct S as (slot & last & J6 & Sw & _).
  assert (Fields : ((TT * TraceRecordWrite.occupancy_inputs b na nb
     (TT * (trace_count (ptr b) i * (TT * (uncommitted (ptr b) i * TT))))) * (P * TT))%logic (m_phi ready)).
  { exists pool, rest. refine (conj J (conj _ Kept)). exists p, r. refine (conj J0 (conj I _)).
    exists a, s. refine (conj J1 (conj (occupancy_from_slice synced b 0 na a ltac:(lia) A Sa) _)).
    exists d, t. refine (conj J2 (conj (occupancy_from_slice synced b 1 nb d ltac:(lia) B Sb) _)).
    exists q, u. refine (conj J3 (conj I _)). exists c, v. refine (conj J4 (conj (count_from_slice _ _ _ _ Count Sc) _)).
    exists old, y. refine (conj J5 (conj I _)). exists slot, last. exact (conj J6 (conj (slot_from_slice synced b i slot Space Sw) I)). }
  assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
  do 4 rewrite <- Room at 1.
  eapply WritevMemory.use_derives; [|exact Fields]. unfold TraceRecordWrite.occupancy_inputs.
  cancel.
Qed.
