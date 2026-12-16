From Coq Require Import Lia Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import IpcClight ProcessCore ProcessSequential IpcCreateEntry.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack Ipc IpcCreateInit IpcCreateReturn
  ProcessLinuxFile ProcessStackView ProgramLink WritevMemory.
#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.
Local Notation slots := IpcCreateReturn.stack_slots.

Lemma unused_create_stack values arg : stack_cells values arg |-- ConfigOwned.owned (slots values arg).
Proof.
  change (stack_cells values arg |--
    (memory_block Tsh 8 (Vptr arg Ptrofs.zero) * (memory_block Tsh 12 (Vptr values Ptrofs.zero) * emp))%logic).
  unfold stack_cells. eapply VST.msl.seplog.derives_trans.
  - apply VST.msl.seplog.sepcon_derives.
    + exact (data_at_memory_block Tsh values_type (default_val values_type) (Vptr values Ptrofs.zero)).
    + exact (data_at_memory_block Tsh arg_type (default_val arg_type) (Vptr arg Ptrofs.zero)).
  - change (sizeof arg_type) with 8. change (sizeof values_type) with 12. cancel.
Qed.

Definition returning_error k values arg te m :=
  State IpcCreateInit.linked_create (Sreturn (Some IpcCreateEntry.minus_one)) k (stack_bindings values arg) te m.

Local Ltac next_control solve_step :=
  eapply Relation_Operators.rt1n_trans; [split; [solve_step | reflexivity] |].

Lemma semget_error_guard ge k values arg cap m :
  ProcessLinuxFile.unchanged_c_steps ge
    (Returnstate (Vint Int.mone) (semget_cont k (stack_bindings values arg) (create_temps cap)) m)
    (returning_error (Kseq setup_after_semget k) values arg (semget_temps cap Int.mone) m).
Proof.
  unfold semget_cont, IpcCreateEntry.semget_tail, IpcCreateEntry.semget_guard.
  next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(unfold IpcCreateEntry.semget_save; eapply ClightLocal.step_set with (v := Vint Int.mone);
    apply eval_Etempvar, PTree.gss).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [unfold IpcCreateEntry.semget_check; eapply eval_Ebinop with (v1 := Vint Int.mone) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop; [constructor | reflexivity] | reflexivity]
    | reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

(* Both error guards leave the same two private stack slots to release. *)
Theorem release_create_stack program w pid p st k te jm values arg view F :
  ProgramLink.linked = Some program -> PTree.get pid (processes w) = Some p -> life p = Running st ->
  mapping w = Some view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  values <> shared_block view -> arg <> shared_block view ->
  ProcessLinuxFile.unchanged_c_steps (globalenv program) st (returning_error k values arg te (m_dry jm)) ->
  app_pred (ConfigOwned.owned (slots values arg) * F) (m_phi jm) ->
  exists after returned,
    scheduled_c_steps (globalenv program) pid w after /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (Returnstate (Vint Int.mone) (call_cont k) (m_dry returned)))) /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\
    import_shared (Some view) (m_dry returned) = Some (m_dry returned) /\ app_pred F (m_phi returned) /\
    Mem.free_list (m_dry jm) (map ConfigReadStack.stack_range (slots values arg)) = Some (m_dry returned).
Proof.
  intros Linked Found Live Map Imported ValuesPrivate ArgPrivate Guard Stack.
  destruct (ConfigReadStack.free_owned_stack (slots values arg) jm F
    ltac:(repeat constructor; cbn; lia) Stack) as (returned & Free & Ghost & Blocks & Frame).
  assert (Private : Forall (fun range => fst (fst range) <> shared_block view)
    (map ConfigReadStack.stack_range (slots values arg))) by (repeat constructor; assumption).
  pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Private Free Imported) as Sync.
  pose proof IpcCreateReturn.linked_stack_layout as Layout. rewrite Linked in Layout.
  assert (Return : ClightLocal.ordinary_step (globalenv program) (returning_error k values arg te (m_dry jm))
    (Returnstate (Vint Int.mone) (call_cont k) (m_dry returned))).
  { eapply ClightLocal.step_return_1 with (v := Vint Int.mone).
    - eapply eval_Eunop; [constructor|reflexivity].
    - reflexivity.
    - now rewrite Layout. }
  assert (Path : Smallstep.star ordinary_view_step (globalenv program)
    (st, Some view) E0 (Returnstate (Vint Int.mone) (call_cont k) (m_dry returned), Some view)).
  { eapply Smallstep.star_right with (t1 := E0) (t2 := E0); [| | reflexivity].
    - eapply ProcessLinuxFile.unchanged_c_steps_view; [exact Guard|].
      assert (Same : state_mem st = state_mem (returning_error k values arg te (m_dry jm))).
      { clear - Guard. induction Guard as [|s t u [_ Eq] _ IH]; [reflexivity|exact (eq_trans Eq IH)]. }
      rewrite Same. exact Imported.
    - apply OrdinaryViewStep with (synchronized := m_dry jm).
      + exact Imported.
      + exact Return.
      + exact (shared_snapshot_round_trip _ _ _ Sync). }
  eexists _, returned. split.
  - exact (ordinary_view_path_schedules _ pid _ _ Path w p Found Live Map).
  - split; [apply PTree.gss|]. exact (conj eq_refl (conj eq_refl (conj Sync (conj Frame Free)))).
Qed.
