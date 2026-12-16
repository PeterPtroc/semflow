From SemFlow Require Import StartupWrites.
From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSequential ScalarImage ProductionConfigImage.
From SemFlow Require ClightLocal ClightPrivateArray IpcCreateInit MainIpcReturn ProcessStackView WritevMemory.
Import JuicyMemOps.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

Definition children_type := tarray tint 32.
Definition producer_counts_type := tarray tuint 2.
Definition child_env children producers status := PTree.set _status (status, tint)
  (PTree.set _producers (producers, producer_counts_type) (PTree.set _children (children, children_type) empty_env)).
Definition child_args run cfg reaped := [Vptr run Ptrofs.zero; Vptr cfg Ptrofs.zero; Vptr reaped Ptrofs.zero].
Definition child_temps run cfg reaped := PTree.set _all_reaped (Vptr reaped Ptrofs.zero)
  (PTree.set _config (Vptr cfg Ptrofs.zero) (PTree.set _run (Vptr run Ptrofs.zero)
    (create_undef_temps (fn_temps MainIpcReturn.linked_run_children)))).

Definition children_uninit children := data_at_ Tsh children_type (Vptr children Ptrofs.zero).
Definition pid_table children ids := data_at Tsh children_type ids (Vptr children Ptrofs.zero).
Definition producer_counts_uninit producers := data_at_ Tsh producer_counts_type (Vptr producers Ptrofs.zero).
Definition child_status_uninit status := data_at_ Tsh tint (Vptr status Ptrofs.zero).
Definition empty_pids := repeat (Vint Int.zero) 32.
Definition after_child_array := snd (IpcCreateInit.split_sequence 32 (fn_body MainIpcReturn.linked_run_children)).

Local Definition zero_expr := Econst_int Int.zero tint.
Local Lemma child_array_source :
  fn_body MainIpcReturn.linked_run_children =
  ClightPrivateArray.consecutive_stores tint 32 _children 0 (repeat zero_expr 32) after_child_array.
Proof. reflexivity. Qed.

Local Ltac stack_compatible :=
  unfold field_compatible, size_compatible, align_compatible;
  repeat split; try reflexivity; try exact I;
  try (apply la_env_cs_sound; reflexivity);
  vm_compute; congruence.

Local Ltac own_stack_alloc allocated frame :=
  rewrite <- memory_block_data_at_ by stack_compatible;
  eapply juicy_mem_alloc_block; [exact allocated | exact frame | vm_compute; split; congruence].

Definition spawn_images m after children producers status :=
  scalar_frame m after /\ image_frame m after /\ writes_only [] m after /\
  (forall a, Mem.valid_block m a -> a <> children /\ a <> producers /\ a <> status) /\
  scalar_image after children /\ scalar_image after producers /\ scalar_image after status.

Local Lemma spawn_images_trans m mid after children producers status slot :
  spawn_images m mid children producers status -> scalar_frame mid after -> image_frame mid after ->
  writes_only [slot] mid after -> (slot = children \/ slot = producers) ->
  spawn_images m after children producers status.
Proof.
  intros (Keep & Init & Frame & Fresh & C & P & S) Later Stores Writes Slot.
  assert (Safe : writes_only [] m after).
  { eapply writes_fresh; [exact Frame|exact Writes|]. intros a V _ [E|[]].
    destruct (Fresh a V) as (NC & NP & _). destruct Slot; congruence. }
  exact (conj (fun x H => Later x (Keep x H)) (conj (image_join _ _ _ Init Stores) (conj Safe (conj Fresh (conj (Later _ C) (conj (Later _ P) (Later _ S))))))).
Qed.

Local Lemma run_children_stack_enters ge jm run cfg reaped view (F : mpred) :
  Mem.valid_block (m_dry jm) (shared_block view) -> app_pred F (m_phi jm) ->
  exists children producers status after,
    function_entry2 ge MainIpcReturn.linked_run_children (child_args run cfg reaped) (m_dry jm)
      (child_env children producers status) (child_temps run cfg reaped) (m_dry after) /\
    app_pred (children_uninit children * (producer_counts_uninit producers * (child_status_uninit status * F))) (m_phi after) /\
    children <> shared_block view /\ producers <> shared_block view /\ status <> shared_block view /\
    spawn_images (m_dry jm) (m_dry after) children producers status.
Proof.
  intros Valid Frame.
  destruct (juicy_mem_alloc jm 0 128) as (first & children) eqn:Children.
  destruct (juicy_mem_alloc first 0 8) as (second & producers) eqn:Producers.
  destruct (juicy_mem_alloc second 0 4) as (after & status) eqn:Status.
  assert (Juicy : alloc_juicy_variables ge empty_env jm (fn_vars MainIpcReturn.linked_run_children) =
    (child_env children producers status, after)).
  { change (alloc_juicy_variables ge empty_env jm [(_children, children_type); (_producers, producer_counts_type); (_status, tint)] =
      (child_env children producers status, after)).
    cbn [alloc_juicy_variables]. change (@Ctypes.sizeof ge children_type) with 128.
    change (@Ctypes.sizeof ge producer_counts_type) with 8. change (@Ctypes.sizeof ge tint) with 4.
    now rewrite Children, Producers, Status. }
  exists children, producers, status, after. split.
  - constructor.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. intros x y FromVar FromParam Same. subst y. intuition congruence.
    + exact (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)).
    + reflexivity.
  - split.
    + assert (First : app_pred (F * children_uninit children) (m_phi first)).
      { unfold children_uninit, children_type. own_stack_alloc Children Frame. }
      assert (Second : app_pred ((F * children_uninit children) * producer_counts_uninit producers) (m_phi second)).
      { unfold producer_counts_uninit, producer_counts_type. own_stack_alloc Producers First. }
      assert (All : app_pred (((F * children_uninit children) * producer_counts_uninit producers) *
        child_status_uninit status) (m_phi after)).
      { unfold child_status_uninit. own_stack_alloc Status Second. }
      eapply WritevMemory.use_derives; [|exact All]. cancel.
    + pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Children)) as AllocChildren.
      pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Producers)) as AllocProducers.
      pose proof (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Status)) as AllocStatus.
      pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocChildren _ Valid) as Still.
      pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocProducers _ Still) as Also.
      split; [intro E; subst children; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocChildren Valid)|].
      split; [intro E; subst producers; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocProducers Still)|].
      split; [intro E; subst status; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocStatus Also)|].
      destruct (fresh_scalar_image _ _ _ _ _ AllocChildren) as [IC KC].
      destruct (fresh_scalar_image _ _ _ _ _ AllocProducers) as [IP KP].
      destruct (fresh_scalar_image _ _ _ _ _ AllocStatus) as [IS KS].
      split; [exact (fun x H => KS x (KP x (KC x H)))|].
      split.
      2: { split.
           - eapply writes_join; [eapply writes_alloc;exact AllocChildren|].
             eapply writes_join; [eapply writes_alloc;exact AllocProducers|eapply writes_alloc;exact AllocStatus].
           - split; [|exact (conj (KS _ (KP _ IC)) (conj (KS _ IP) IS))].
           intros a Live. pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocChildren _ Live) as L1.
           pose proof (Mem.valid_block_alloc _ _ _ _ _ AllocProducers _ L1) as L2.
           split; [intros ->; exact (Mem.fresh_block_alloc _ _ _ _ _ AllocChildren Live)|].
           split; intros ->; [exact (Mem.fresh_block_alloc _ _ _ _ _ AllocProducers L1)|
                              exact (Mem.fresh_block_alloc _ _ _ _ _ AllocStatus L2)]. }
      eapply image_join; [eapply image_allocate; exact AllocChildren|].
      eapply image_join; eapply image_allocate; eassumption.
Qed.

Local Lemma zero_operands ge ve te n :
  Forall2 (ClightPrivateArray.assignment_value I32 Signed Mint32 ge ve te)
    (repeat zero_expr n) (repeat (Vint Int.zero) n).
Proof.
  induction n as [|n IH]; cbn [repeat]; constructor; [|exact IH].
  split; [exact I | split; [reflexivity |]].
  intro m. exists (Vint Int.zero). split; [constructor | reflexivity].
Qed.

Theorem run_children_initializes_child_table ge w pid p k jm run cfg reaped view F :
  PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Ctypes.Internal MainIpcReturn.linked_run_children) (child_args run cfg reaped) k (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists after ready children producers status,
    scheduled_c_steps ge pid w after /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (State MainIpcReturn.linked_run_children after_child_array k (child_env children producers status)
        (child_temps run cfg reaped) (m_dry ready)))) /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    app_pred (pid_table children empty_pids * (producer_counts_uninit producers * (child_status_uninit status * F))) (m_phi ready) /\
    children <> shared_block view /\ producers <> shared_block view /\ status <> shared_block view /\
    spawn_images (m_dry jm) (m_dry ready) children producers status.
Proof.
  intros Found Live Map Valid Imported Owned.
  destruct (run_children_stack_enters ge jm run cfg reaped view F Valid Owned)
    as (children & producers & status & stacked & Entry & Frame & C & P & S & Images).
  assert (Synced : import_shared (Some view) (m_dry stacked) = Some (m_dry stacked)).
  { inversion Entry; subst; eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
  destruct (@ClightPrivateArray.consecutive_private_stores MainWait.CompSpecs I32 Signed 32 _children children view Mint32
    ge MainIpcReturn.linked_run_children k (child_env children producers status) (child_temps run cfg reaped)
    ltac:(vm_compute; congruence) eq_refl C eq_refl (repeat zero_expr 32) empty_pids after_child_array
    (zero_operands _ _ _ 32) 0 stacked (default_val children_type) _ ltac:(lia) ltac:(vm_compute; congruence) Synced Frame)
    as (ready & Init & Sync & Keep & Stores & Writes & Current).
  assert (Finished : ClightPrivateArray.update_cells 0 (default_val children_type) empty_pids = empty_pids) by
    (vm_compute; reflexivity).
  rewrite Finished in Current.
  change (Smallstep.star ordinary_view_step ge
    (State MainIpcReturn.linked_run_children (fn_body MainIpcReturn.linked_run_children) k
      (child_env children producers status) (child_temps run cfg reaped) (m_dry stacked), Some view) E0
    (State MainIpcReturn.linked_run_children after_child_array k (child_env children producers status)
      (child_temps run cfg reaped) (m_dry ready), Some view)) in Init.
  assert (Path : Smallstep.star ordinary_view_step ge
    (Callstate (Ctypes.Internal MainIpcReturn.linked_run_children) (child_args run cfg reaped) k (m_dry jm), Some view) E0
    (State MainIpcReturn.linked_run_children after_child_array k (child_env children producers status)
      (child_temps run cfg reaped) (m_dry ready), Some view)).
  { eapply Smallstep.star_left with (t1 := E0) (t2 := E0); [|exact Init | reflexivity].
    apply OrdinaryViewStep with (synchronized := m_dry jm).
    - exact Imported.
    - now apply ClightLocal.step_internal_function.
    - exact (shared_snapshot_round_trip _ _ _ Synced). }
  eexists _, ready, children, producers, status. split.
  - exact (ordinary_view_path_schedules _ pid _ _ Path w p Found Live Map).
  - split; [apply PTree.gss |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    refine (conj Sync (conj Current (conj C (conj P (conj S _))))).
    eapply spawn_images_trans; [eassumption|exact Keep|exact Stores|exact Writes|now left].
Qed.
