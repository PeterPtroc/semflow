From SemFlow Require Import StartupWrites.
From VST.floyd Require Import proofauto.
From VST.floyd Require mapsto_memory_block.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Memdata Maps.
From SemFlow Require Import ProductionConfigImage ProductionClosedImages.
From SemFlow Require Import MainClight MainWait ScalarImage.
From SemFlow Require MainClose MainMmap MainMapRequest ProcessCore ProcessProjectionLifecycle.
From SemFlow Require MmapGuard ProcessPrivateStore ProcessSequential ProgramLink ScalarStore SharedInit WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

(* Publishing the shared address in run.shared introduces just one possible
   target into the pointer graph of the caller. *)
Definition mapped_frame shared m after := forall d : block -> bool, d shared = true ->
  forall a, closed_block d m a -> closed_block d after a.

Local Definition shared_field := [StructField _shared].
Local Definition run_trailing run sid :=
  field_at Tsh MainClose.t_run [StructField _semid] (Vint sid) run * mapsto_memory_block.spacer Tsh 12 16 run.

Lemma split_run_args run shared sid :
  MainClose.run_args Tsh run shared sid =
  (field_at Tsh MainClose.t_run shared_field shared run * run_trailing run sid).
Proof.
  unfold MainClose.run_args, data_at, shared_field, run_trailing.
  etransitivity; [exact (@field_at_Tstruct CompSpecs Tsh MainClose.t_run [] _Run noattr
    (shared, Vint sid) (shared, Vint sid) run eq_refl (JMeq_refl _)) |].
  simpl co_members. lazy beta iota zeta delta [nested_sfieldlist_at].
  unfold mapsto_memory_block.withspacer. simpl. reflexivity.
Qed.

Lemma load_mapped_reply jm run shared sid F :
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr shared Ptrofs.zero) sid * F) (m_phi jm) ->
  Mem.load Mptr (m_dry jm) run 0 = Some (Vptr shared Ptrofs.zero).
Proof.
  intro Owned. set (ptr := Vptr run Ptrofs.zero) in *.
  assert (Field : field_compatible MainClose.t_run shared_field ptr).
  { pose proof (WritevMemory.data_at_facts_in_frame jm Tsh MainClose.t_run
      (Vptr shared Ptrofs.zero, Vint sid) ptr F Owned) as Fit.
    unfold shared_field. rewrite field_compatible_cons. split; [vm_compute; auto | exact Fit]. }
  assert (Addr : field_address MainClose.t_run shared_field ptr = ptr).
  { rewrite field_compatible_field_address by exact Field.
    change (offset_val 0 ptr = ptr). reflexivity. }
  rewrite split_run_args, sepcon_assoc, field_at_data_at, Addr in Owned.
  exact (ScalarStore.load_owned_scalar jm (tptr MainClose.t_shared) Mptr ptr
    (Vptr shared Ptrofs.zero) _ (Vptr shared Ptrofs.zero) eq_refl eq_refl eq_refl
    (JMeq_refl _) ltac:(discriminate) Owned).
Qed.

(* Save the mmap reply in Run using full ownership of the field.
   Vundef forgets the old pointer bytes, which may contain MAP_FAILED. *)
Theorem store_mapped_reply jm run shared sid F :
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef sid * F) (m_phi jm) ->
  exists after,
    Mem.store Mptr (m_dry jm) run 0 (Vptr shared Ptrofs.zero) = Some (m_dry after) /\
    app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr shared Ptrofs.zero) sid * F) (m_phi after).
Proof.
  intro Owned. set (ptr := Vptr run Ptrofs.zero) in *.
  assert (Field : field_compatible MainClose.t_run shared_field ptr).
  { pose proof (WritevMemory.data_at_facts_in_frame jm Tsh MainClose.t_run (Vundef, Vint sid) ptr F Owned) as Fit.
    unfold shared_field. rewrite field_compatible_cons. split; [vm_compute; auto | exact Fit]. }
  assert (Addr : field_address MainClose.t_run shared_field ptr = ptr).
  { rewrite field_compatible_field_address by exact Field.
    change (offset_val 0 ptr = ptr). reflexivity. }
  rewrite split_run_args, sepcon_assoc, field_at_data_at, Addr in Owned.
  destruct (ScalarStore.scalar_store jm (tptr MainClose.t_shared) Mptr Vundef (Vptr shared Ptrofs.zero)
    ptr (run_trailing ptr sid * F) Vundef (Vptr shared Ptrofs.zero)
    eq_refl eq_refl (JMeq_refl _) (JMeq_refl _) I (decode_encode_val_general (Vptr shared Ptrofs.zero) Mptr Mptr) Owned)
    as (after & Store & _ & Own).
  exists after. split; [exact Store |].
  rewrite split_run_args, sepcon_assoc, field_at_data_at, Addr. exact Own.
Qed.

(* The initializer receives the same typed zero object and the caller's
   frame, including any capacity or configuration resources in F. *)
Theorem main_mapped_reply_owns_initializer program w pid p k le te run shared sid jm F :
  let addr := Vptr shared Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  let zero := SharedInit.zero_shared addr in
  ProgramLink.linked = Some program -> PTree.get _run le = Some (run, MainClose.t_run) ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMmap.mmap_replied k le te (m_dry jm) addr) ->
  ProcessCore.mapping w = Some (ProcessCore.shared_view shared (SharedInit.zero_bytes SharedInit.shared_size)) ->
  ProcessCore.import_shared (ProcessCore.mapping w) (m_dry jm) = Some (m_dry jm) ->
  run <> shared ->
  app_pred (MainClose.run_args Tsh run_addr Vundef sid * (zero * F)) (m_phi jm) ->
  exists after,
    MainMmap.linux_c_steps (Clight.globalenv program) pid w
      (ProcessCore.update_life w pid p
        (ProcessCore.Running (MainMmap.at_shared_initializer k le te (m_dry after) addr))) /\
    app_pred (MainClose.run_args Tsh run_addr addr sid * (zero * F)) (m_phi after) /\
    ProcessCore.import_shared (ProcessCore.mapping w) (m_dry after) = Some (m_dry after) /\
    (scalar_image (m_dry jm) shared -> scalar_image (m_dry after) shared) /\
    mapped_frame shared (m_dry jm) (m_dry after) /\ writes_only [run;shared] (m_dry jm) (m_dry after).
Proof.
  cbn zeta. intros Linked Run Present Live Map Import Separate Owned.
  destruct (store_mapped_reply jm run shared sid _ Owned) as (after & Store & Owned').
  exists after. split.
  - eapply MainMmap.main_mmap_success_reaches_initializer; eassumption || (vm_compute; discriminate).
  - split; [exact Owned' |]. rewrite Map in Import |- *. split.
    + exact (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Import Separate Store).
    + split; [eapply store_scalar_image; [exact Store|congruence]|].
      split; [|eapply writes_store; [exact Store|now left]].
      intros d Selected a. eapply image_store; [exact Store|intros _; now apply image_pointer].
Qed.

Local Lemma stack_run_writable jm run sid F :
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef sid * F) (m_phi jm) ->
  Mem.valid_access (m_dry jm) Mptr run 0 Writable.
Proof.
  intro Owned.
  destruct (store_mapped_reply jm run run sid F Owned) as (unused & Store & _).
  eapply Mem.store_valid_access_3. exact Store.
Qed.

Local Lemma stack_run_is_allocated jm run sid F :
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef sid * F) (m_phi jm) ->
  Mem.valid_block (m_dry jm) run.
Proof.
  intro Owned. destruct (stack_run_writable _ _ _ _ Owned) as (Range & _).
  eapply Mem.perm_valid_block. apply Range. cbn. split; reflexivity || discriminate.
Qed.

(* Combine the modeled kernel reply with the local initializer entry.
   Freshness of the mapping proves that saving the reply is a private
   write. The typed zeroed Shared and the caller's frame survive it. *)
Theorem main_mmap_event_owns_initializer program w w' pid p k le te run shared sid jm F :
  let addr := Vptr shared Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid (ProcessCore.Mapped shared SharedInit.shared_size) w' ->
  PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  PTree.get _run le = Some (run, MainClose.t_run) ->
  app_pred (MainClose.run_args Tsh run_addr Vundef sid * F) (m_phi jm) ->
  exists after initialized,
    MainMmap.linux_c_steps (Clight.globalenv program) pid w' initialized /\
    PTree.get pid (ProcessCore.processes initialized) = Some (ProcessCore.process (ProcessCore.parent_pid p)
       (ProcessCore.errno_cell p)
       (ProcessCore.Running (MainMmap.at_shared_initializer k le te (m_dry after) addr))) /\
    app_pred (MainClose.run_args Tsh run_addr addr sid * (SharedInit.zero_shared addr * F)) (m_phi after) /\
    ProcessCore.mapping initialized = Some (ProcessCore.shared_view shared (SharedInit.zero_bytes SharedInit.shared_size)) /\
    ProcessCore.import_shared (ProcessCore.mapping initialized) (m_dry after) = Some (m_dry after) /\
    scalar_image (m_dry after) shared /\ mapped_frame shared (m_dry jm) (m_dry after) /\ writes_only [run;shared] (m_dry jm) (m_dry after).
Proof.
  cbn zeta. intros Linked Event Present Waiting Run Own.
  assert (forall pr s, PTree.get pid (ProcessCore.processes w) = Some pr ->
    ProcessCore.life pr = ProcessCore.Running s -> ProcessCore.state_mem s = m_dry jm) as Input.
  { intros pr s At Live. assert (pr = p) as -> by congruence.
    assert (s = MainMapRequest.waiting_for_mmap k le te (m_dry jm)) as -> by congruence. reflexivity. }
  destruct (MainMapRequest.main_mmap_return_continuation _ _ _ _ _ _ _ _ _ _ Event Present Waiting)
    as (dry & Reply).
  destruct (SharedInit.mapped_shared_owns_zeroes _ _ _ _ jm _ Event Input Own)
    as (selected & saved & mapped & Backing & Located & Resources).
  assert (dry = m_dry mapped) as ->.
  { unfold MainMmap.mmap_replied in Reply. congruence. }
  destruct (ProcessProjectionLifecycle.production_mapping_transition _ _ _ _ _ Event)
    as (_ & proc & original & allocated & ready & resumed & Found & Live & Allocation & Fill & Effect).
  assert (ready = m_dry mapped) as ->.
  { pose proof Reply as SameDry. rewrite Effect in SameDry.
    cbn [ProcessCore.update_life ProcessCore.replace_processes ProcessCore.replace_mapping ProcessCore.processes] in SameDry.
    rewrite PTree.gss in SameDry. unfold MainMmap.mmap_replied in SameDry. congruence. }
  rewrite (Input _ _ Found Live) in Allocation.
  assert (run <> shared) as Disjoint.
  { intros ->. eapply Mem.fresh_block_alloc; [exact Allocation | exact (stack_run_is_allocated _ _ _ _ Own)]. }
  assert (ProcessCore.import_shared (ProcessCore.mapping w') (m_dry mapped) = Some (m_dry mapped)) as Reimport.
  { rewrite Backing. eapply ProcessProjectionLifecycle.synced_import_idempotent.
    exact Fill. }
  rewrite sepcon_assoc, (sepcon_comm F (SharedInit.zero_shared (Vptr shared Ptrofs.zero))) in Resources.
  destruct (main_mapped_reply_owns_initializer program w' pid _ k le te run shared sid mapped F
    Linked Run Reply eq_refl Backing Reimport Disjoint Resources) as (after & Path & Complete & Synchronized & Keep & Publish & Writes).
  exists after. eexists. split; [exact Path |]. split; [apply PTree.gss |].
  split; [exact Complete |]. split; [exact Backing |]. split; [exact Synchronized|].
  split.
  - apply Keep. eapply bytes_scalar_frame; [exact Fill| |exact (proj1 (fresh_scalar_image _ _ _ _ _ Allocation))].
    generalize (Z.to_nat SharedInit.shared_size). intro n. induction n; constructor; [constructor|assumption].
  - split.
    2: { eapply writes_join; [|exact Writes]. eapply writes_join; [eapply writes_alloc; exact Allocation|].
         intros a V N. eapply Mem.storebytes_unchanged_on; [exact Fill|intros z H E; apply N;right;left;exact E]. }
    intros d Selected a Before. apply (Publish d Selected).
    eapply image_storebytes; [exact Fill| |eapply image_allocate; eassumption].
    generalize (Z.to_nat SharedInit.shared_size). intro n. induction n; constructor; [constructor|assumption].
Qed.

(* The MAP_FAILED word is stored in the pointer cell by the dry Clight
   rules. This branch needs writable stack bytes, not a dereferenceable
   pointer satisfying VST's typed assertion for Shared. *)
Local Lemma storev_preserves_access m m' addr value chunk b ofs perm :
  Mem.storev Mint32 m addr value = Some m' ->
  Mem.valid_access m chunk b ofs perm -> Mem.valid_access m' chunk b ofs perm.
Proof.
  destruct addr as [ |i|i|f|f|blk offset]; try discriminate.
  intros Store Access.
  exact (Mem.store_valid_access_1 _ _ _ _ _ _ Store _ _ _ _ Access).
Qed.

Theorem main_mmap_failure_event_reaches_error program w w' pid p k le te run sid jm F :
  ProgramLink.linked = Some program ->
  ProcessCore.clight_production_fragment w pid ProcessCore.MappingFailed w' ->
  ProcessCore.mapping w = None -> PTree.get pid (ProcessCore.processes w) = Some p ->
  ProcessCore.life p = ProcessCore.Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  PTree.get _run le = Some (run, MainClose.t_run) ->
  app_pred (MainClose.run_args Tsh (Vptr run Ptrofs.zero) Vundef sid * F) (m_phi jm) ->
  exists after at_error,
    ProcessSequential.scheduled_c_steps (Clight.globalenv program) pid w' at_error /\
    ProcessCore.mapping at_error = None /\
    PTree.get pid (ProcessCore.processes at_error) = Some (ProcessCore.process (ProcessCore.parent_pid p)
       (ProcessCore.errno_cell p) (ProcessCore.Running (MainMmap.at_mmap_error k le te after))).
Proof.
  intros Linked Event Unmapped Present Waiting Run Own.
  destruct (MainMapRequest.main_mmap_failed_return _ _ _ _ _ _ _ _ Event Unmapped Present Waiting)
    as (dry & err & Errno & Map & Reply).
  pose proof (stack_run_writable _ _ _ _ Own) as Access.
  assert (Mem.valid_access dry Mptr run 0 Writable) as AfterErrno.
  { exact (storev_preserves_access _ _ _ _ _ _ _ _ Errno Access). }
  destruct (Mem.valid_access_store _ _ _ _ MmapGuard.map_failed_value AfterErrno) as (after & Store).
  pose proof (MainMmap.main_mmap_failure_reaches_error program w' pid _ k le te dry after run
    Linked Run Reply eq_refl Map Store) as Steps.
  exists after. eexists. split; [exact Steps |]. split; [exact Map | apply PTree.gss].
Qed.
