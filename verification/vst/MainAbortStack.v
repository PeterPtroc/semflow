From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Events Maps Memdata.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait MainAbortCall MainAbortScan MainAbortEmpty MainForkEntry
  ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ConfigActors ConfigOwned ConfigReadStack MainChildEntry ProcessLinuxFile
  ProcessStackView ProgramLink WritevMemory.
Import JuicyMemOps.
#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Notation ptr b := (Vptr b Ptrofs.zero).

Definition abort_env status := PTree.set _status (status,tarray tint 32) empty_env.
Definition abort_args rb cfg children := [ptr rb; ptr cfg; ptr children].
Definition abort_temps rb cfg children := PTree.set _children (ptr children) (PTree.set _config (ptr cfg)
  (PTree.set _run (ptr rb) (create_undef_temps (fn_temps abort_code)))).
Definition abort_slots status := [ConfigOwned.id_allocation status 128].

Lemma abort_stack_enter ge jm rb cfg children view (F : mpred) :
  Mem.valid_block (m_dry jm) (shared_block view) -> app_pred F (m_phi jm) ->
  exists status after,
    function_entry2 ge abort_code (abort_args rb cfg children) (m_dry jm)
      (abort_env status) (abort_temps rb cfg children) (m_dry after) /\
    status <> shared_block view /\ app_pred (ConfigOwned.owned (abort_slots status) * F) (m_phi after).
Proof.
  intros Valid Frame. destruct (juicy_mem_alloc jm 0 128) as (after & status) eqn:Stack.
  assert (Juicy : alloc_juicy_variables ge empty_env jm (fn_vars abort_code) = (abort_env status,after)).
  { change (alloc_juicy_variables ge empty_env jm [(_status,tarray tint 32)] = (abort_env status,after)).
    cbn [alloc_juicy_variables]. change (@Ctypes.sizeof ge (tarray tint 32)) with 128. now rewrite Stack. }
  exists status,after. split.
  - constructor.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. repeat (apply list_norepet_cons; [cbn; intuition discriminate |]). apply list_norepet_nil.
    + vm_compute. intros x y FromVar FromParam Same. subst y. intuition congruence.
    + exact (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)).
    + reflexivity.
  - split.
    + intro Eq. subst status. exact (Mem.fresh_block_alloc _ _ _ _ _ (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Stack)) Valid).
    + change (app_pred ((memory_block Tsh 128 (ptr status) * emp) * F) (m_phi after)).
      rewrite VST.msl.seplog.sepcon_emp, VST.msl.seplog.sepcon_comm.
      eapply juicy_mem_alloc_block; [exact Stack|exact Frame|vm_compute; split; congruence].
Qed.

Theorem abort_empty_returns program k jm rb cfg children view count F :
  let reserve := MainChildEntry.pid_table children MainChildEntry.empty_pids * (ConfigActors.actor_count count (ptr cfg) * F) in
  ProgramLink.linked = Some program -> call_cont k = k -> 0 <= count <= 32 ->
  Mem.valid_block (m_dry jm) (shared_block view) -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred reserve (m_phi jm) ->
  exists after,
    Smallstep.star ordinary_view_step (globalenv program)
      (Callstate (Ctypes.Internal abort_code) (abort_args rb cfg children) k (m_dry jm), Some view) E0
      (Returnstate (Vint Int.one) k (m_dry after), Some view) /\
    import_shared (Some view) (m_dry after) = Some (m_dry after) /\ app_pred reserve (m_phi after).
Proof.
  intros reserve Link Caller Bound Valid Sync Owned.
  destruct (abort_stack_enter (globalenv program) jm rb cfg children view reserve Valid Owned)
    as (status & stacked & Entry & Private & Frame).
  assert (Synced : import_shared (Some view) (m_dry stacked) = Some (m_dry stacked)).
  { inversion Entry; subst; eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
  set (slots := ConfigOwned.owned (abort_slots status)).
  assert (Count : count_loaded cfg count (m_dry stacked)).
  { eapply (load_actor_count stacked cfg count (MainChildEntry.pid_table children MainChildEntry.empty_pids * (slots * F))).
    eapply WritevMemory.use_derives; [|exact Frame]. unfold reserve,slots. cancel. }
  assert (Empty : scan_empty (m_dry stacked) children count).
  { eapply (empty_pid_reads stacked children count (ConfigActors.actor_count count (ptr cfg) * (slots * F))); [lia|].
    eapply WritevMemory.use_derives; [|exact Frame]. unfold reserve,slots. cancel. }
  destruct (empty_abort_body program k (abort_env status) (abort_temps rb cfg children) _ cfg children count
    Link Bound Count Empty eq_refl eq_refl) as (regs & Body & _).
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Body Synced) as Path.
  destruct (ConfigReadStack.free_owned_stack (abort_slots status) stacked reserve ltac:(repeat constructor; cbn; lia) Frame)
    as (after & Free & _ & _ & Final).
  pose proof (ProcessStackView.stack_release_preserves_view view (map ConfigReadStack.stack_range (abort_slots status)) _ _
    ltac:(repeat constructor; exact Private) Free Synced) as Fresh.
  exists after. split; [|exact (conj Fresh Final)].
  eapply Smallstep.star_left with (t1 := E0) (t2 := E0) (s2 := (State abort_code (fn_body abort_code) k (abort_env status) (abort_temps rb cfg children) (m_dry stacked),Some view)); [| |reflexivity].
  - apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync|apply ClightLocal.step_internal_function; exact Entry|exact (shared_snapshot_round_trip _ _ _ Synced)].
  - eapply Smallstep.star_right with (t1 := E0) (t2 := E0); [exact Path| |reflexivity].
    apply OrdinaryViewStep with (synchronized := m_dry stacked); [exact Synced| |exact (shared_snapshot_round_trip _ _ _ Fresh)].
    cbn [with_mem]. replace (Returnstate (Vint Int.one) k (m_dry after)) with
      (Returnstate (Vint Int.one) (call_cont k) (m_dry after)) by now rewrite Caller.
    eapply ClightLocal.step_return_1 with (v := Vint Int.one); [constructor|reflexivity|exact Free].
Qed.
