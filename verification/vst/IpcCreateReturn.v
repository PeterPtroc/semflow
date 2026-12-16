From SemFlow Require Import StartupWrites.
From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem.
From VST.veric Require compcert_rmaps.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import IpcClight ProcessCore ProcessSequential.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack Ipc IpcCreateEntry IpcCreateInit IpcCreateScheduled.
From SemFlow Require ProcessLinuxFile ProcessStackView ProgramLink WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Local Definition stack_slots values arg :=
  [ConfigOwned.id_allocation arg 8; ConfigOwned.id_allocation values 12].

Local Lemma linked_stack_layout :
  match ProgramLink.linked with
  | Some program => forall values arg,
      blocks_of_env (globalenv program) (IpcCreateEntry.stack_bindings values arg) =
      map ConfigReadStack.stack_range (stack_slots values arg)
  | None => False
  end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma setall_args_own_stack values arg cap :
  IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) |--
  ConfigOwned.owned (stack_slots values arg).
Proof.
  change (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) |--
    (memory_block Tsh 8 (Vptr arg Ptrofs.zero) * (memory_block Tsh 12 (Vptr values Ptrofs.zero) * emp))%logic).
  unfold IpcCreateInit.setall_memory.
  repeat progress (sep_apply data_at_memory_block). cancel.
  change (sizeof IpcCreateInit.setall_arg_type) with 8.
  change (sizeof IpcCreateInit.setall_values_type) with 12.
  apply VST.msl.seplog.derives_refl.
Qed.

Local Definition failure_branch :=
  match IpcCreateScheduled.setall_guard with Sifthenelse _ fail _ => fail | _ => Sskip end.

Local Lemma successful_setall_skips_guard ge k values arg cap sid m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint Int.zero) (IpcCreateScheduled.setall_reply k values arg cap sid) m)
    (State IpcCreateInit.linked_create IpcCreateScheduled.return_semid k
      (IpcCreateEntry.stack_bindings values arg)
      (PTree.set _t'5 (Vint Int.zero) (IpcCreateEntry.semget_temps cap sid)) m).
Proof.
  unfold IpcCreateScheduled.setall_reply, IpcCreateInit.setall_cont, ProcessLinuxFile.unchanged_c_steps.
  eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_returnstate | reflexivity] |].
  eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] |].
  change IpcCreateScheduled.setall_guard with
    (Sifthenelse (Ebinop Oeq (Etempvar _t'5 tint) (Eunop Oneg (Econst_int (Int.repr 1) tint) tint) tint)
      failure_branch Sskip).
  eapply Relation_Operators.rt1n_trans.
  - split.
    + eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero).
      * eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone).
        -- apply eval_Etempvar, PTree.gss.
        -- eapply eval_Eunop; [constructor | reflexivity].
        -- reflexivity.
      * reflexivity.
    + reflexivity.
  - eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] | apply Relation_Operators.rt1n_refl].
Qed.

(* The Clight return frees precisely the callee's two allocated blocks.
   ConfigReadStack supplies the separation-logic free rule for the caller
   frame, and ProcessStackView retains the shared snapshot. *)
Theorem ipc_create_returns_semid program w pid p k jm values arg cap sid view F :
  ProgramLink.linked = Some program ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (Returnstate (Vint Int.zero) (IpcCreateScheduled.setall_reply k values arg cap sid) (m_dry jm)) ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  values <> shared_block view -> arg <> shared_block view ->
  app_pred (IpcCreateInit.setall_memory cap (Vptr values Ptrofs.zero) (Vptr arg Ptrofs.zero) * F) (m_phi jm) ->
  exists after returned,
    scheduled_c_steps (globalenv program) pid w after /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (Returnstate (Vint sid) (call_cont k) (m_dry returned)))) /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w /\
    import_shared (Some view) (m_dry returned) = Some (m_dry returned) /\
    compcert_rmaps.RML.R.ghost_of (m_phi returned) = compcert_rmaps.RML.R.ghost_of (m_phi jm) /\
    Mem.nextblock (m_dry returned) = Mem.nextblock (m_dry jm) /\
    ScalarImage.scalar_frame (m_dry jm) (m_dry returned) /\ ProductionConfigImage.image_frame (m_dry jm) (m_dry returned) /\
    writes_only [values;arg] (m_dry jm) (m_dry returned) /\ app_pred F (m_phi returned).
Proof.
  intros Linked Found Live Map Imported ValuesPrivate ArgPrivate Owned.
  assert (Stack : app_pred (ConfigOwned.owned (stack_slots values arg) * F) (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. apply VST.msl.seplog.sepcon_derives;
      [apply setall_args_own_stack | apply VST.msl.seplog.derives_refl]. }
  destruct (ConfigReadStack.free_owned_stack (stack_slots values arg) jm F
    ltac:(repeat constructor; cbn; lia) Stack) as (returned & Free & Ghost & Blocks & Frame).
  assert (Private : Forall (fun range => fst (fst range) <> shared_block view)
    (map ConfigReadStack.stack_range (stack_slots values arg))) by (repeat constructor; assumption).
  pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Private Free Imported) as Sync.
  pose proof (successful_setall_skips_guard (globalenv program) k values arg cap sid (m_dry jm)) as Guard.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Guard Imported) as Prefix.
  pose proof linked_stack_layout as Layout. rewrite Linked in Layout.
  assert (Return : ClightLocal.ordinary_step (globalenv program)
    (State IpcCreateInit.linked_create IpcCreateScheduled.return_semid k (IpcCreateEntry.stack_bindings values arg)
      (PTree.set _t'5 (Vint Int.zero) (IpcCreateEntry.semget_temps cap sid)) (m_dry jm))
    (Returnstate (Vint sid) (call_cont k) (m_dry returned))).
  { eapply ClightLocal.step_return_1 with (v := Vint sid).
    - apply eval_Etempvar. rewrite PTree.gso by discriminate. apply PTree.gss.
    - reflexivity.
    - now rewrite Layout. }
  assert (Path : Smallstep.star ordinary_view_step (globalenv program)
    (Returnstate (Vint Int.zero) (IpcCreateScheduled.setall_reply k values arg cap sid) (m_dry jm), Some view) E0
    (Returnstate (Vint sid) (call_cont k) (m_dry returned), Some view)).
  { eapply Smallstep.star_right with (t1 := E0) (t2 := E0); [exact Prefix | | reflexivity].
    apply OrdinaryViewStep with (synchronized := m_dry jm).
    - exact Imported.
    - exact Return.
    - exact (shared_snapshot_round_trip _ _ _ Sync). }
  eexists _, returned. split.
  - exact (ordinary_view_path_schedules _ pid _ _ Path w p Found Live Map).
  - split; [apply PTree.gss |]. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [exact Sync |]. split; [exact Ghost |]. split; [exact Blocks |].
    split; [exact (ScalarImage.release_scalar_frame _ _ _ Free)|].
    split; [exact (ProductionConfigImage.image_release _ _ _ Free)|]. split; [|exact Frame].
    change (Mem.free_list (m_dry jm) [(arg,0,8);(values,0,12)] = Some (m_dry returned)) in Free.
    cbn [Mem.free_list] in Free. destruct (Mem.free (m_dry jm) arg 0 8) as [mid|] eqn:A; [|discriminate].
    destruct (Mem.free mid values 0 12) as [last|] eqn:B; [|discriminate]. injection Free as ->.
    intros a V N. eapply Mem.unchanged_on_trans.
    + eapply Mem.free_unchanged_on; [exact A|]. intros z Bound ->. apply N. right. now left.
    + eapply Mem.free_unchanged_on; [exact B|]. intros z Bound ->. apply N. now left.
Qed.
