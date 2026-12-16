From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From VST.veric Require compcert_rmaps.
From compcert Require Import Memdata.
From SemFlow Require Import MainClight MainWait.
From SemFlow Require Buffer MainSharedInit ScalarFieldStore SharedInit WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Local Definition capacity_path := [StructField _capacity; StructField _buffer].
Local Definition lane_path i := [ArraySubsc i; StructField _count; StructField _buffer].

Local Lemma shared_word_store jm b path ofs value (contents : reptype MainSharedInit.shared_type) R
    (new : reptype (nested_field_type MainSharedInit.shared_type path)) :
  legal_nested_field MainSharedInit.shared_type path ->
  nested_field_type MainSharedInit.shared_type path = tuint ->
  nested_field_offset MainSharedInit.shared_type path = ofs ->
  0 <= ofs <= Ptrofs.max_unsigned -> JMeq new (Vint value) ->
  app_pred (data_at Tsh MainSharedInit.shared_type contents (Vptr b Ptrofs.zero) * R) (m_phi jm) ->
  exists after,
    Mem.store Mint32 (m_dry jm) b ofs (Vint value) = Some (m_dry after) /\
    compcert_rmaps.RML.R.ghost_of (m_phi after) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    app_pred (data_at Tsh MainSharedInit.shared_type (upd_reptype MainSharedInit.shared_type path contents new)
      (Vptr b Ptrofs.zero) * R) (m_phi after).
Proof.
  intros Legal Word Offset Bounds New Own.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Own) as Fit.
  assert (field_compatible MainSharedInit.shared_type path (Vptr b Ptrofs.zero)) as Compatible.
  { unfold field_compatible in *. tauto. }
  destruct (ScalarFieldStore.store_owned_scalar_field jm MainSharedInit.shared_type path Mint32 contents new
    (Vint value) (Vptr b Ptrofs.zero) R Compatible ltac:(now rewrite Word) ltac:(now rewrite Word)
    New ltac:(rewrite Word; exact I) (decode_encode_val_general (Vint value) Mint32 Mint32) Own)
    as (after & Store & Ghost & Updated).
  rewrite field_compatible_field_address, Offset in Store by exact Compatible.
  change (Mem.store Mint32 (m_dry jm) b (Ptrofs.unsigned (Ptrofs.add Ptrofs.zero (Ptrofs.repr ofs)))
    (Vint value) = Some (m_dry after)) in Store.
  rewrite Ptrofs.add_zero_l, Ptrofs.unsigned_repr in Store by exact Bounds.
  exists after. now split.
Qed.

Local Lemma shared_zero_value :
  @zero_val MainWait.CompSpecs MainSharedInit.shared_type = @zero_val' MainWait.CompSpecs MainSharedInit.shared_type.
Proof. apply JMeq_eq. exact (@JMeq_zero_val_zero_val' MainWait.CompSpecs MainSharedInit.shared_type). Qed.

Local Lemma update_capacity cap :
  upd_reptype MainSharedInit.shared_type capacity_path (zero_val MainSharedInit.shared_type) (Vint (Int.repr cap)) =
  MainSharedInit.initialized_shared_value cap.
Proof.
  unfold capacity_path, MainSharedInit.initialized_shared_value, MainSharedInit.zero_slots, MainSharedInit.zero_buffer.
  fold MainSharedInit.shared_type. rewrite shared_zero_value. solve_store_rule_evaluation.
Qed.

Local Definition shared_tail_type : Type := ltac:(let T := type of (snd (zero_val MainSharedInit.shared_type)) in exact T).

Local Lemma update_zero_lane cap i (slots : Buffer.slots_type) (rest : shared_tail_type) :
  i = 0 \/ i = 1 ->
  upd_reptype MainSharedInit.shared_type (lane_path i) (Buffer.fields cap 0 0 slots, rest) (Vint Int.zero) =
  (Buffer.fields cap 0 0 slots, rest).
Proof.
  intros [-> | ->]; unfold lane_path, Buffer.fields; solve_store_rule_evaluation.
Qed.

(* Rebuild the caller's typed ownership from the same three dry stores
   used by the linked initializer. Each store keeps the caller frame. *)
Theorem buffer_initializer_stores_own_pool jm b cap R :
  app_pred (SharedInit.zero_shared (Vptr b Ptrofs.zero) * R) (m_phi jm) ->
  exists capacity lane_a after,
    Mem.store Mint32 (m_dry jm) b 0 (Vint (Int.repr cap)) = Some (m_dry capacity) /\
    Mem.store Mint32 (m_dry capacity) b 4 (Vint Int.zero) = Some (m_dry lane_a) /\
    Mem.store Mint32 (m_dry lane_a) b 8 (Vint Int.zero) = Some (m_dry after) /\
    compcert_rmaps.RML.R.ghost_of (m_phi after) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    app_pred (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) * R) (m_phi after).
Proof.
  intro Own. unfold SharedInit.zero_shared in Own.
  destruct (shared_word_store jm b capacity_path 0 (Int.repr cap) _ R (Vint (Int.repr cap))
    ltac:(vm_compute; intuition congruence) eq_refl eq_refl ltac:(vm_compute; intuition congruence) (JMeq_refl _) Own)
    as (capacity & StoreCap & GhostCap & WithCap).
  rewrite update_capacity in WithCap.
  destruct (shared_word_store capacity b (lane_path 0) 4 Int.zero _ R (Vint Int.zero)
    ltac:(vm_compute; intuition congruence) eq_refl eq_refl ltac:(vm_compute; intuition congruence) (JMeq_refl _) WithCap)
    as (lane_a & StoreA & GhostA & WithA).
  unfold MainSharedInit.initialized_shared_value in WithA. rewrite update_zero_lane in WithA by now left.
  destruct (shared_word_store lane_a b (lane_path 1) 8 Int.zero _ R (Vint Int.zero)
    ltac:(vm_compute; intuition congruence) eq_refl eq_refl ltac:(vm_compute; intuition congruence) (JMeq_refl _) WithA)
    as (after & StoreB & GhostB & WithB).
  unfold MainSharedInit.initialized_shared_value in WithB. rewrite update_zero_lane in WithB by now right.
  exists capacity, lane_a, after. split; [exact StoreCap |]. split; [exact StoreA |]. split; [exact StoreB |].
  split; [now rewrite GhostB, GhostA | exact WithB].
Qed.

Local Lemma update_trace_count_zero cap :
  upd_reptype MainSharedInit.shared_type MainSharedInit.trace_count_field
    (MainSharedInit.initialized_shared_value cap) (Vint Int.zero) = MainSharedInit.initialized_shared_value cap.
Proof.
  unfold MainSharedInit.trace_count_field, MainSharedInit.initialized_shared_value.
  rewrite shared_zero_value. solve_store_rule_evaluation.
Qed.

Theorem trace_count_store_preserves_pool jm b cap R :
  app_pred (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) * R) (m_phi jm) ->
  exists after,
    Mem.store Mint32 (m_dry jm) b 788 (Vint Int.zero) = Some (m_dry after) /\
    compcert_rmaps.RML.R.ghost_of (m_phi after) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    app_pred (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) * R) (m_phi after).
Proof.
  intro Own.
  destruct (shared_word_store jm b MainSharedInit.trace_count_field 788 Int.zero _ R (Vint Int.zero)
    ltac:(vm_compute; intuition congruence) eq_refl eq_refl ltac:(vm_compute; intuition congruence)
    (JMeq_refl _) Own) as (after & Store & Ghost & Pool).
  rewrite update_trace_count_zero in Pool. exists after. now split.
Qed.
