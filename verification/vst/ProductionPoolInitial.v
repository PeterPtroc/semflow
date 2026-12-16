From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto nested_loadstore loadstore_field_at.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import MainClight MainWait ProcessCore ProductionQueueImage.
From SemFlow Require Buffer Input MainSharedInit ScalarStore WritevMemory.

Import ListNotations.
#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation shared := MainSharedInit.shared_type.
Local Notation contents cap := (MainSharedInit.initialized_shared_value cap).
Local Notation ptr b := (Vptr b Ptrofs.zero).

Lemma initialized_field jm b cap R path ofs ch (v : val) :
  (MainSharedInit.initialized_shared cap (ptr b) * R)%logic (m_phi jm) ->
  legal_nested_field shared path -> nested_field_offset shared path = ofs ->
  0 <= ofs <= Ptrofs.max_unsigned -> access_mode (nested_field_type shared path) = By_value ch ->
  type_is_volatile (nested_field_type shared path) = false ->
  JMeq (proj_reptype shared path (contents cap)) v -> v <> Vundef -> Mem.load ch (m_dry jm) b ofs = Some v.
Proof.
  intros Owned Legal Offset Bounds Mode Volatile Repr Defined.
  unfold MainSharedInit.initialized_shared in Owned.
  pose proof (WritevMemory.data_at_facts_in_frame jm _ _ _ _ _ Owned) as Fit.
  assert (Compatible : field_compatible shared path (ptr b)) by (unfold field_compatible in *; tauto).
  destruct (nested_field_ramif_load Tsh shared nil path (contents cap) v (ptr b)
    ltac:(now rewrite app_nil_r) Repr) as (field & Value & Focus).
  revert Focus Value. revert field. rewrite app_nil_r. intros field Focus Value.
  rewrite (field_at_data_at Tsh shared path field (ptr b)), field_compatible_field_address, Offset in Focus by exact Compatible.
  assert (Cell : (data_at Tsh (nested_field_type shared path) field (Vptr b (Ptrofs.repr ofs)) * (TT * R))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. rewrite <- VST.msl.seplog.sepcon_assoc.
    apply VST.msl.seplog.sepcon_derives; [|apply VST.msl.seplog.derives_refl].
    unfold offset_val in Focus. rewrite Ptrofs.add_zero_l in Focus. exact Focus. }
  pose proof (ScalarStore.load_owned_scalar jm _ _ _ _ _ _ Mode Volatile
    ltac:(eapply access_mode_by_value'; exact Mode) (JMeq_sym Value) Defined Cell) as Read.
  cbn [Mem.loadv] in Read. now rewrite Ptrofs.unsigned_repr in Read by exact Bounds.
Qed.

Local Ltac read_initial Owned fields :=
  eapply initialized_field with (path := fields);
    [exact Owned|vm_compute; intuition congruence|reflexivity|vm_compute; intuition congruence|
     reflexivity|reflexivity| |discriminate].

Theorem initialized_queue jm b conf tasks R :
  let cap := Input.capacity conf in 2 <= cap <= 32 ->
  (MainSharedInit.initialized_shared cap (ptr b) * R)%logic (m_phi jm) ->
  queue_image conf tasks (m_dry jm) b cap 0 0 [].
Proof.
  intros cap Limit Owned. split.
  - split; [unfold Buffer.legal_counts; lia|]. split; [reflexivity|]. split; [reflexivity|constructor].
  - split.
    + unfold BufferCheckExecution.buffer_words. repeat split.
      * read_initial Owned [StructField _capacity; StructField _buffer]. solve_load_rule_evaluation.
      * read_initial Owned [ArraySubsc 0; StructField _count; StructField _buffer]. solve_load_rule_evaluation.
      * read_initial Owned [ArraySubsc 1; StructField _count; StructField _buffer]. solve_load_rule_evaluation.
    + split; [intros i Range; rewrite Zlength_nil in Range; lia|constructor].
Qed.

Theorem initialized_flags jm b cap R :
  (MainSharedInit.initialized_shared cap (ptr b) * R)%logic (m_phi jm) ->
  Mem.load Mbool (m_dry jm) b 784 = Some (Vint Int.zero) /\
  Mem.load Mbool (m_dry jm) b 785 = Some (Vint Int.zero) /\
  Mem.load Mint32 (m_dry jm) b 788 = Some (Vint Int.zero).
Proof.
  intro Owned. pose proof MainSharedInit.concrete_shared_zero as Zero.
  repeat split.
  - read_initial Owned [ArraySubsc 0; StructField _closed].
    unfold MainSharedInit.initialized_shared_value. rewrite Zero. solve_load_rule_evaluation.
  - read_initial Owned [ArraySubsc 1; StructField _closed].
    unfold MainSharedInit.initialized_shared_value. rewrite Zero. solve_load_rule_evaluation.
  - read_initial Owned [StructField _trace_count].
    unfold MainSharedInit.initialized_shared_value. rewrite Zero. solve_load_rule_evaluation.
Qed.
