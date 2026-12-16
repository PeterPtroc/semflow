From Coq Require Import Relation_Operators.
From Coq Require Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec compcert_rmaps.
From compcert Require Import Events Maps.
From SemFlow Require Import Ipc IpcMutexEntry KernelCalls KernelOracle ProcessCore ProcessSequential ProcessSleep ProcessWritev SysV.
From SemFlow Require IpcApply IpcMutexReturn KernelCallComposition ProcessLinuxFile ProgramLink SemopMemory SemopOracle WaitOracle WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Open Scope logic.

Definition mutex_request k unlock sid b te m :=
  IpcApply.at_apply_semop (mutex_cont k unlock sid b) te sid (Vptr b Ptrofs.zero) 1 m.

Lemma schedule_in_view program pid w p start finish view now sleeps out :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p -> life p = Running start -> mapping w = Some view ->
  Smallstep.star ordinary_view_step (globalenv program) (start, Some view) E0 (finish, Some view) ->
  ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
    (file_host (timed_host (update_life w pid p (Running finish)) now sleeps) out).
Proof.
  intros Linked Idle Found At Map Path.
  pose proof (ordinary_view_path_schedules _ pid _ _ Path w p Found At Map) as Schedule.
  eapply ProcessLinuxFile.ordinary_c_steps_schedule_with_file; [exact Linked | exact Idle |].
  destruct w. cbn in Map. subst. exact Schedule.
Qed.

Theorem scheduled_mutex_reaches_semop program w now sleeps out pid p k unlock sid jm view F :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p -> life p = Running (at_mutex k unlock sid (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred F (m_phi jm) ->
  exists b final,
    let te := IpcApply.apply_temps sid (Vptr b Ptrofs.zero) 1 in
    ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host w now sleeps) out)
      (file_host (timed_host (update_life w pid p (Running (mutex_request k unlock sid b te (m_dry final)))) now sleeps) out) /\
    IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 1 /\
    b <> shared_block view /\ import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    ghost_of (m_phi final) = ghost_of (m_phi jm) /\
    app_pred (batch_at Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero) * F)%logic (m_phi final).
Proof.
  intros Linked Idle Found At Map Live Sync Frame.
  destruct (linked_mutex_reaches_semop program k unlock sid jm view F Linked Live Sync Frame)
    as (b & final & Prefix & Private & Current & Ghost & Own).
  exists b, final. split.
  - eapply schedule_in_view; eassumption.
  - split; [unfold IpcApply.apply_operands, IpcApply.apply_temps;
      repeat (split || rewrite PTree.gss || rewrite PTree.gso by discriminate || reflexivity) |].
    exact (conj Private (conj Current (conj Ghost Own))).
Qed.

Definition mutex_attempt_outcome k unlock sid b m result error next :=
  match result with
  | Interrupted => exists te, IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 1 /\
      next = mutex_request k unlock sid b te m /\ error = Int.repr 4
  | _ => let r := SemopOracle.semop_code result in
      next = Returnstate (Vint (Int.repr r)) k m /\ Ipc.final_result r error
  end.

Definition mutex_stack_after unlock b result :=
  match result with
  | Interrupted => batch_at Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero)
  | _ => emp
  end.

(* One real kernel reply is consumed. EINTR keeps the same stack cell and
   request operands. Commit and rejection return to the original caller
   with the private stack cell released. *)
Theorem scheduled_mutex_attempt program w now sleeps out pid p k te unlock sid b archived jm view e waits semops F
    event after :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> is_call_cont k ->
  PTree.get pid (processes w) = Some p -> life p = Running (mutex_request k unlock sid b te archived) ->
  IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) 1 ->
  mapping w = Some view -> b <> shared_block view -> import_shared (Some view) archived = Some (m_dry jm) ->
  WaitOracle.private_wait_cell (Some view) (errno_cell p) ->
  oracle_at jm (kernel_history waits semops) ->
  app_pred (has_ext (kernel_history waits semops) *
    KernelCallComposition.semop_cells Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero) (errno_cell p) e F)%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid event)) after ->
  exists result before values adj raw final next,
    let e' := SemopOracle.semop_error result e raw in
    let history' := kernel_history waits (attempt sid (mutex_batch unlock) (SemopOracle.semop_code result) e' :: semops) in
    event = SemopEnded (mutex_batch unlock) result /\
    semaphore_set w = Some (sid, before) /\ semop_finish (mutex_batch unlock) before (adjustment w pid) result values adj /\
    ProcessLinuxFile.linux_file_c_steps pid after
      (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p (Running next)) now sleeps) out) /\
    mutex_attempt_outcome k unlock sid b (m_dry final) result e' next /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final history' /\
    app_pred (mutex_stack_after unlock b result * (has_ext history' * (errno_at (errno_cell p) e' * F)))%logic (m_phi final).
Proof.
  intros Linked Idle Caller Found At Params Map Private Synced ErrnoPrivate Oracle Own Step.
  assert (Len : Zlength (mutex_batch unlock) = 1) by now destruct unlock.
  pose proof (SemopMemory.production_semop_batches_fit Protocol.A 1 ltac:(lia)) as Bounds.
  rewrite Forall_forall in Bounds.
  destruct (Bounds (mutex_batch unlock) ltac:(destruct unlock; cbn; auto)) as (Batch & Deltas).
  assert (ApplyAt : life p = Running (IpcApply.at_apply_semop (mutex_cont k unlock sid b) te sid
    (Vptr b Ptrofs.zero) (Zlength (mutex_batch unlock)) archived)) by (rewrite Len; exact At).
  assert (ApplyParams : IpcApply.apply_operands te sid (Vptr b Ptrofs.zero) (Zlength (mutex_batch unlock))) by now rewrite Len.
  rewrite <- Map in Synced, ErrnoPrivate.
  destruct (KernelCallComposition.linked_apply_attempt_preserves_wait_history program w now sleeps out pid p
    (mutex_cont k unlock sid b) te archived jm Tsh sid b Ptrofs.zero (mutex_batch unlock) e waits semops F event after
    Linked Idle I Found ApplyAt ApplyParams Synced readable_share_top Batch Deltas ErrnoPrivate Oracle Own Step)
    as (result & before & values & adj & raw & written & next & Event & Sid & Effect & Path & Route & Current & History & Resources).
  rewrite Map in Current. rewrite Len in Route.
  set (err := SemopOracle.semop_error result e raw) in *.
  set (hist := kernel_history waits (attempt sid (mutex_batch unlock) (SemopOracle.semop_code result) err :: semops)) in *.
  set (keep := (has_ext hist * (errno_at (errno_cell p) err * F))%logic).
  assert (Framed : app_pred (batch_at Tsh (mutex_batch unlock) (Vptr b Ptrofs.zero) * keep)%logic (m_phi written)).
  { eapply WritevMemory.use_derives; [|exact Resources]. unfold keep, KernelCallComposition.semop_cells. cancel. }
  assert (ReturnOrRetry : exists final resume,
      ProcessLinuxFile.linux_file_c_steps pid
        (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p (Running next)) now sleeps) out)
        (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p (Running resume)) now sleeps) out) /\
      mutex_attempt_outcome k unlock sid b (m_dry final) result err resume /\
      import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final hist /\
      app_pred (mutex_stack_after unlock b result * keep)%logic (m_phi final)).
  {
    assert (Finish : forall r,
      next = Returnstate (Vint (Int.repr r)) (mutex_cont k unlock sid b) (m_dry written) ->
      exists final,
        ProcessLinuxFile.linux_file_c_steps pid
          (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p (Running next)) now sleeps) out)
          (file_host (timed_host (update_life (after_semop w pid sid values adj) pid p
            (Running (Returnstate (Vint (Int.repr r)) k (m_dry final)))) now sleeps) out) /\
        import_shared (Some view) (m_dry final) = Some (m_dry final) /\ oracle_at final hist /\
        app_pred (emp * keep)%logic (m_phi final)).
    { intros r Result.
      destruct (IpcMutexReturn.linked_mutex_return program k unlock sid b (Int.repr r) written view keep
        Linked Caller Private Current Framed) as (final & Return & Sync & Ghost & _ & Frame).
      exists final. split.
      - set (base := after_semop w pid sid values adj).
        set (proc := process (parent_pid p) (errno_cell p) (Running next)).
        pose proof (schedule_in_view program pid (update_life base pid p (Running next)) proc
          (Returnstate (Vint (Int.repr r)) (mutex_cont k unlock sid b) (m_dry written))
          (Returnstate (Vint (Int.repr r)) k (m_dry final)) view now sleeps out Linked Idle
          (PTree.gss _ _ _) (f_equal Running Result) Map Return) as Scheduled.
        unfold proc, update_life, replace_processes in Scheduled |- *. cbn in Scheduled. now rewrite PTree.set2 in Scheduled.
      - split; [exact Sync |]. split; [unfold oracle_at in *; now rewrite Ghost |].
        eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
    destruct result; cbn [IpcApply.apply_outcome] in Route.
    - destruct Route as (Returned & Good).
      destruct (Finish _ Returned) as (final & Return & Sync & Oracle' & Post).
      exists final, (Returnstate (Vint (Int.repr (SemopOracle.semop_code Committed))) k (m_dry final)).
      exact (conj Return (conj (conj eq_refl Good) (conj Sync (conj Oracle' Post)))).
    - exists written, next. exact (conj (rt1n_refl _ _ _) (conj Route (conj Current (conj History Framed)))).
    - destruct Route as (Returned & Good).
      destruct (Finish _ Returned) as (final & Return & Sync & Oracle' & Post).
      exists final, (Returnstate (Vint (Int.repr (SemopOracle.semop_code Rejected))) k (m_dry final)).
      exact (conj Return (conj (conj eq_refl Good) (conj Sync (conj Oracle' Post)))).
  }
  destruct ReturnOrRetry as (final & resume & Return & Outcome & Sync & Oracle' & Post).
  exists result, before, values, adj, raw, final, resume.
  split; [exact Event |]. split; [exact Sid |]. split; [exact Effect |].
  split; [|exact (conj Outcome (conj Sync (conj Oracle' Post)))].
  apply Operators_Properties.clos_rt_rt1n. eapply rt_trans;
    apply Operators_Properties.clos_rt1n_rt; eassumption.
Qed.
