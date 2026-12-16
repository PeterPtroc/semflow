From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From VST.veric Require juicy_base.
From compcert Require Import Memdata.
From SemFlow Require ScalarStore WritevMemory.

Local Import juicy_base.
Local Transparent mpred Nveric Sveric.
Local Open Scope logic_derives.

(* Select one aligned cell without changing ownership of the rest of the
   array. Reuse Floyd's slice rules and the scalar dry-memory bridge. *)
Lemma load_owned_array_cell {cs : compspecs} jm t ch n (xs : list (reptype t)) b ofs i v R :
  naturally_aligned t -> 0 <= i < n -> Zlength xs = n ->
  access_mode t = By_value ch -> type_is_volatile t = false ->
  type_is_by_value t = true -> JMeq v (Znth i xs) -> v <> Vundef ->
  (data_at Tsh (tarray t n) xs (Vptr b ofs) * R)%logic (m_phi jm) ->
  Mem.load ch (m_dry jm) b (Ptrofs.unsigned ofs + sizeof t * i) = Some v.
Proof.
  intros Aligned Index Len Mode Nonvolatile ByValue Entry Defined Owned.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Fit.
  assert (All : xs = sublist.sublist 0 n xs) by (rewrite <- Len, sublist_same; auto; lia).
  assert (Cut : 0 <= i <= i + 1) by lia.
  assert (CutEnd : i + 1 <= n <= Zlength xs) by lia.
  unfold tarray in Owned.
  rewrite (split3_data_at_Tarray Tsh t n i (i + 1) xs xs
    (sublist.sublist 0 i xs) (sublist.sublist i (i + 1) xs) (sublist.sublist (i + 1) n xs) (Vptr b ofs)
    Aligned Cut CutEnd All eq_refl eq_refl eq_refl) in Owned.
  replace (i + 1 - i) with 1 in Owned by lia.
  rewrite data_at_singleton_array_eq with (v := Znth i xs) in Owned by (apply sublist_len_1; lia).
  rewrite field_address0_offset in Owned by
    (eapply field_compatible0_cons_Tarray; try reflexivity; [exact Fit | lia]).
  change (nested_field_offset (tarray t n) [ArraySubsc i]) with (sizeof t * i) in Owned.
  assert (Stride : 0 <= sizeof t).
  { change (0 <= @Ctypes.sizeof (@cenv_cs cs) t). apply Z.ge_le, Ctypes.sizeof_pos. }
  assert (Inside : Ptrofs.unsigned ofs + sizeof t * i <= Ptrofs.max_unsigned).
  { destruct Fit as (_ & _ & Space & _).
    change (Ptrofs.unsigned ofs + sizeof t * Z.max 0 n < Ptrofs.modulus) in Space.
    rewrite Z.max_r in Space by lia. unfold Ptrofs.max_unsigned. nia. }
  assert (Loaded : Mem.loadv ch (m_dry jm) (offset_val (sizeof t * i) (Vptr b ofs)) = Some v).
  { eapply (ScalarStore.load_owned_scalar jm t ch) with (contents := Znth i xs) (R := VST.msl.seplog.TT);
      try eassumption.
    eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  rewrite WritevMemory.unsigned_offset in Loaded by (try exact Inside; nia).
  cbn [Mem.loadv] in Loaded. rewrite Ptrofs.unsigned_repr in Loaded
    by (pose proof (Ptrofs.unsigned_range ofs); split; [nia | exact Inside]).
  exact Loaded.
Qed.
