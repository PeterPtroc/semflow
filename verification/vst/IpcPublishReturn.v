From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import Ipc IpcPublishEntry KernelCalls KernelOracle ProcessCore ProcessSequential ProcessSleep ProcessWritev SysV.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack IpcClight IpcApply IpcMutexComposition IpcMutexEntry
  KernelCallComposition ProcessLinuxFile ProcessStackView ProgramLink SemopMemory SemopOracle WaitOracle WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic_derives.
Local Transparent mpred Nveric Sveric.

Local Definition stack_slots b := [ConfigOwned.id_allocation b 12].
Local Definition publish_value k sid lane n b r m :=
  State publish_func IpcMutexEntry.mutex_return k (publish_env b)
    (PTree.set IpcClight._t'1 (Vint r) (publish_regs sid lane n)) m.

Local Lemma linked_publish_ranges :
  match ProgramLink.linked with Some program => forall b,
    blocks_of_env (globalenv program) (publish_env b) = map ConfigReadStack.stack_range (stack_slots b)
  | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Lemma publish_owns_stack lane n b :
  (batch_at Tsh (publish_batch lane n) (Vptr b Ptrofs.zero) |-- ConfigOwned.owned (stack_slots b)).
Proof.
  change (batch_at Tsh (publish_batch lane n) (Vptr b Ptrofs.zero) |-- (memory_block Tsh 12 (Vptr b Ptrofs.zero) * emp)%logic).
  eapply VST.msl.seplog.derives_trans with (Q := memory_block Tsh 12 (Vptr b Ptrofs.zero)).
  - unfold batch_at.
    change (sizeof (tarray t_sembuf (Zlength (publish_batch lane n)))) with 12.
    exact (data_at_memory_block Tsh (tarray t_sembuf (Zlength (publish_batch lane n)))
      (map repr_change (publish_batch lane n)) (Vptr b Ptrofs.zero)).
  - set (cell := memory_block Tsh 12 (Vptr b Ptrofs.zero)).
    change (cell |-- VST.msl.seplog.sepcon cell VST.msl.seplog.emp).
    rewrite VST.msl.seplog.sepcon_emp. apply VST.msl.seplog.derives_refl.
Qed.

Theorem linked_ipc_publish_return program k sid lane n b r jm view F :
  ProgramLink.linked = Some program -> is_call_cont k ->
  b <> shared_block view -> import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  app_pred (batch_at Tsh (publish_batch lane n) (Vptr b Ptrofs.zero) * F)%logic (m_phi jm) ->
  exists final,
    Smallstep.star ordinary_view_step (globalenv program)
      (Returnstate (Vint r) (publish_cont k sid lane n b) (m_dry jm), Some view) E0
      (Returnstate (Vint r) k (m_dry final), Some view) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    Mem.nextblock (m_dry final) = Mem.nextblock (m_dry jm) /\ app_pred F (m_phi final).
Proof.
  intros Linked Caller Private Sync Own.
  assert (Stack : app_pred (ConfigOwned.owned (stack_slots b) * F)%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Own]. apply VST.msl.seplog.sepcon_derives;
      [apply publish_owns_stack | apply VST.msl.seplog.derives_refl]. }
  destruct (ConfigReadStack.free_owned_stack (stack_slots b) jm F
    ltac:(repeat constructor; cbn; lia) Stack) as (final & Free & Ghost & Blocks & Frame).
  assert (PrivateRange : Forall (fun range => fst (fst range) <> shared_block view)
    (map ConfigReadStack.stack_range (stack_slots b))) by (repeat constructor; assumption).
  pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ PrivateRange Free Sync) as FinalSync.
  assert (Gets : ProcessLinuxFile.unchanged_c_steps (globalenv program)
    (Returnstate (Vint r) (publish_cont k sid lane n b) (m_dry jm))
    (publish_value k sid lane n b r (m_dry jm))).
  { unfold publish_cont, publish_value.
    eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_returnstate | reflexivity] |].
    eapply Relation_Operators.rt1n_trans; [split; [apply ClightLocal.step_skip_seq | reflexivity] |].
    apply rt1n_refl. }
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Gets Sync) as Prefix.
  pose proof linked_publish_ranges as Layout. rewrite Linked in Layout.
  assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  exists final. split; [|exact (conj FinalSync (conj Ghost (conj Blocks Frame)))].
  eapply Smallstep.star_right with (t1 := E0) (t2 := E0); [exact Prefix | | reflexivity].
  apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync | |].
  - rewrite <- Call at 2. unfold publish_value, IpcMutexEntry.mutex_return.
    eapply ClightLocal.step_return_1 with (v := Vint r).
    + apply eval_Etempvar, PTree.gss.
    + reflexivity.
    + now rewrite Layout.
  - exact (shared_snapshot_round_trip _ _ _ FinalSync).
Qed.

Definition publish_attempt_outcome k sid lane n b m result error next :=
  match result with
  | Interrupted => exists te, IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 2 /\
      next = publish_request k sid lane n b te m /\ error = Int.repr 4
  | _ => let r := SemopOracle.semop_code result in
      next = Returnstate (Vint (Int.repr r)) k m /\ Ipc.final_result r error
  end.
Definition publish_stack_after lane n b result :=
  match result with Interrupted => batch_at Tsh (publish_batch lane n) (Vptr b Ptrofs.zero) | _ => emp end.

Theorem scheduled_ipc_publish_attempt program w now sleeps out pid p k te sid lane n b archived jm view e waits semops F
    event after :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k -> 1 <= n <= 8 ->
  PTree.get pid (processes w) = Some p -> life p = Running (publish_request k sid lane n b te archived) ->
  IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 2 ->
  mapping w = Some view -> b <> shared_block view -> import_shared (Some view) archived = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) -> oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) *
    KernelCallComposition.semop_cells Tsh (publish_batch lane n) (Vptr b Ptrofs.zero) (errno_cell p) e F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists result before values adj raw final next,
    let e' := SemopOracle.semop_error result e raw in
    let history' := kernel_history waits (attempt sid (publish_batch lane n) (SemopOracle.semop_code result) e' :: semops) in
    event = SemopEnded (publish_batch lane n) result /\
    semaphore_set w = Some (sid, before) /\ semop_finish (publish_batch lane n) before (adjustment w pid) result values adj /\
    ProcessLinuxFile.linux_file_c_steps pid after
      (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p (Running next)) now sleeps) out) /\
    publish_attempt_outcome k sid lane n b (m_dry final) result e' next /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final history' /\
    app_pred (publish_stack_after lane n b result * (has_ext history' * (errno_at (errno_cell p) e' * F)))%logic (m_phi final).
Proof.
  intros Linked Idle Caller Count Found At Parameters Map Private Import ErrnoPrivate Oracle Own Step.
  set (batch := publish_batch lane n) in *.
  set (caller := publish_cont k sid lane n b) in *.
  assert (Length : Zlength batch = 2) by reflexivity.
  pose proof (SemopMemory.production_semop_batches_fit lane n Count) as Bounds.
  rewrite Forall_forall in Bounds.
  destruct (Bounds batch ltac:(unfold batch; cbn; auto)) as (Good & Deltas).
  rewrite <- Map in Import, ErrnoPrivate.
  destruct (KernelCallComposition.linked_apply_attempt_preserves_wait_history program w now sleeps out pid p caller te
    archived jm Tsh sid b Ptrofs.zero batch e waits semops F event after Linked Idle I Found
    ltac:(now rewrite Length) ltac:(now rewrite Length) Import readable_share_top Good Deltas ErrnoPrivate Oracle Own Step)
    as (result & before & values & adj & raw & written & next & Event & Sid & Effect & Path & Route & Current & History & Resources).
  rewrite Map in Current. rewrite Length in Route.
  set (base := after_semop w pid sid values adj) in *.
  set (err := SemopOracle.semop_error result e raw) in *.
  set (hist := kernel_history waits (attempt sid batch (SemopOracle.semop_code result) err :: semops)) in *.
  set (frame := (has_ext hist * (errno_at (errno_cell p) err * F))%logic).
  assert (BatchOwn : app_pred (batch_at Tsh batch (Vptr b Ptrofs.zero) * frame)%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact Resources]. unfold frame, KernelCallComposition.semop_cells. cancel. }
  assert (Finish : forall r,
    next = Returnstate (Vint (Int.repr r)) caller (m_dry written) ->
    exists final,
      ProcessLinuxFile.linux_file_c_steps pid after
        (file_host (timed_host (update_life base pid p (Running (Returnstate (Vint (Int.repr r)) k (m_dry final)))) now sleeps) out) /\
      import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final hist /\ app_pred (emp * frame)%logic (m_phi final)).
  { intros r Result.
    destruct (linked_ipc_publish_return program k sid lane n b (Int.repr r) written view frame
      Linked Caller Private Current BatchOwn) as (final & Return & Sync & Ghost & _ & Frame).
    set (proc := process (parent_pid p) (errno_cell p) (Running next)).
    pose proof (IpcMutexComposition.schedule_in_view program pid (update_life base pid p (Running next)) proc _ _ view now sleeps out
      Linked Idle (PTree.gss _ _ _) (f_equal Running Result) Map Return) as Scheduled.
    unfold proc, update_life, replace_processes in Scheduled. cbn in Scheduled. rewrite PTree.set2 in Scheduled.
    exists final. split.
    - apply clos_rt_rt1n. eapply rt_trans; apply clos_rt1n_rt; [exact Path | exact Scheduled].
    - split; [exact Sync |]. split; [unfold oracle_at in *; now rewrite Ghost |].
      eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
  destruct result.
  - destruct Route as (Returned & FinalResult).
    destruct (Finish _ Returned) as (final & Done & Sync & FinalOracle & FinalOwn).
    exists Committed, before, values, adj, raw, final, (Returnstate (Vint Int.zero) k (m_dry final)).
    exact (conj Event (conj Sid (conj Effect (conj Done (conj (conj eq_refl FinalResult)
      (conj Sync (conj FinalOracle FinalOwn))))))).
  - exists Interrupted, before, values, adj, raw, written, next.
    exact (conj Event (conj Sid (conj Effect (conj Path (conj Route (conj Current (conj History BatchOwn))))))).
  - destruct Route as (Returned & FinalResult).
    destruct (Finish _ Returned) as (final & Done & Sync & FinalOracle & FinalOwn).
    exists Rejected, before, values, adj, raw, final, (Returnstate (Vint Int.mone) k (m_dry final)).
    exact (conj Event (conj Sid (conj Effect (conj Done (conj (conj eq_refl FinalResult)
      (conj Sync (conj FinalOracle FinalOwn))))))).
Qed.
