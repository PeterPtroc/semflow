From Coq Require Import Lia.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainWait MainReapStart MainReapTable MainSpawnInitialization
  MainChildLedger ProcessCore ProcessSleep ProcessWritev WaitOracle WaitStatus.
From SemFlow Require ConfigActors MainChildCounts MainChildEntry MainClose MainForkEntry MainIpcReturn MainSpawnLoop
  ProcessLinuxFile ProgramLink WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.
Local Definition at_time := MainSpawnInitialization.at_time.
Local Definition action := MainSpawnInitialization.action.

(* Run the successful creation path up to the parent's first wait request.
   Each child reaches the actual worker call with its own VST snapshot.
   Once the parent requests wait-any, the stack table represents precisely
   the child processes it may reap, with untouched private status storage. *)
Theorem run_children_spawns_to_first_waitpid program w pid p k jm run cfg reaped view pa pb ca cb candidates F
    now sleeps out :
  let count := Zlength candidates in
  let groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb in
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  let timed := at_time now sleeps out in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None -> PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Ctypes.Internal MainIpcReturn.linked_run_children)
    (MainChildEntry.child_args run cfg reaped) k (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred (groups * (actors * F)) (m_phi jm) ->
  0 < count <= 32 -> NoDup candidates -> normal_zombies w ->
  (forall child, ~ owned_child w pid child) ->
  (forall child, In child candidates -> Z.pos child <= Int.max_signed /\
    PTree.get child (processes w) = None /\ PTree.get child sleeps = None) ->
  exists after events final children producers status te,
    let ve := MainChildEntry.child_env children producers status in
    let slots := map Some candidates in
    file_run (timed w) events (timed after) /\ fork_labels events = candidates /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (at_first_waitpid k ve te count status (m_dry final)))) /\
    registered_children after pid (outstanding slots) /\ normal_zombies after /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\
    children <> shared_block view /\ private_wait_cell (mapping after) (Vptr status Ptrofs.zero) /\
    te ! _run = Some (Vptr run Ptrofs.zero) /\ te ! _config = Some (Vptr cfg Ptrofs.zero) /\
    te ! _all_reaped = Some (Vptr reaped Ptrofs.zero) /\
    (forall n child, nth_error candidates n = Some child ->
       MainSpawnLoop.worker_waiting_with_snapshot after pid run cfg child (Z.of_nat n) (actors * F)) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    app_pred (MainChildEntry.pid_table children (pid_cells slots) * (actors *
      (MainChildCounts.producers_at producers [MainClose.vint pa; MainClose.vint pb] *
       (groups * (MainChildEntry.child_status_uninit status * F))))) (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Present At Map Valid Import Owned Count Unique Normal InitiallyEmpty Choices.
  set (count := Zlength candidates) in *.
  set (actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero)) in *.
  destruct (MainSpawnLoop.run_children_reaches_reap_loop program w pid p k jm run cfg reaped view
    count pa pb ca cb candidates F Linked Present At Map Valid Import Owned eq_refl (proj2 Count) Unique
    (fun child InList => let '(conj Fit (conj Fresh _)) := Choices child InList in conj Fit Fresh))
    as (init & spawned & final & children & producers & status & te & Init & Spawn & Parent & Workers &
        Mapped & Sems & Current & Resources & PrivateTable & PrivateStatus & Run & Config & Reaped).
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (pr := process (parent_pid p) (errno_cell p)
    (Running (State MainIpcReturn.linked_run_children Sskip (Kseq MainForkEntry.reap_tail k) ve te (m_dry final)))) in Parent.
  set (request := Running (at_first_waitpid k ve te count status (m_dry final))).
  set (after := update_life spawned pid pr request).
  set (other := MainChildCounts.producers_at producers [MainClose.vint pa; MainClose.vint pb] *
    (MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb * (MainChildEntry.child_status_uninit status * F))) in *.
  set (table := MainChildEntry.pid_table children (MainSpawnLoop.spawned_pid_table candidates)) in *.
  change (app_pred (table * (actors * other)) (m_phi final)) in Resources.
  assert (Frame : app_pred (actors * (table * other)) (m_phi final)).
  { eapply WritevMemory.use_derives; [|exact Resources]. cancel. }
  pose proof (run_children_schedules_first_waitpid program spawned pid pr k children producers status te cfg
    count final now sleeps out _ Linked Idle Parent eq_refl ltac:(now rewrite Mapped) Count Config Frame) as Waiting.
  pose proof (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid w init now sleeps out Linked Idle Init) as Started.
  destruct (MainSpawnInitialization.file_c_run _ _ _ Started) as (n & StartTrace).
  destruct (spawn_path_runs_in_timed_file program pid init candidates spawned now sleeps out Linked Idle
    (fun child Member => proj2 (proj2 (Choices child Member))) Spawn) as (forks & ForkTrace & Forks).
  change (ProcessLinuxFile.linux_file_c_steps pid (at_time now sleeps out spawned) (at_time now sleeps out after)) in Waiting.
  destruct (MainSpawnInitialization.file_c_run _ _ _ Waiting) as (m & WaitTrace).
  set (events := repeat (action pid CStep) n ++ forks ++ repeat (action pid CStep) m).
  assert (Trace : file_run (at_time now sleeps out w) events (at_time now sleeps out after)).
  { unfold events. eapply MainSpawnInitialization.file_run_append; [exact StartTrace |]. eapply MainSpawnInitialization.file_run_append; eassumption. }
  destruct (spawn_fills_pid_table candidates) as (Representation & Outstanding).
  exists after, events, final, children, producers, status, te. cbn zeta. split; [exact Trace |]. split.
  - unfold events. now rewrite !MainSpawnInitialization.fork_labels_append, !MainSpawnInitialization.fork_labels_c, app_nil_r.
  - split; [apply PTree.gss |]. split.
    + rewrite Outstanding. intro child.
      change (owned_child (update_life spawned pid pr request) pid child <-> In child candidates).
      rewrite (MainChildLedger.set_life_keeps_parent spawned pid pr pr request pid child Parent eq_refl),
        (spawn_path_installs_children _ _ _ _ _ _ Spawn), (MainChildLedger.c_path_keeps_children _ _ _ _ _ _ Init).
      specialize (InitiallyEmpty child). tauto.
    + split.
      * exact (file_run_preserves_normal_exit_words _ _ _ Trace Normal).
      * split; [exact Mapped |]. split; [exact Sems |]. split; [exact PrivateTable |]. split.
        -- change (private_wait_cell (mapping spawned) (Vptr status Ptrofs.zero)).
           rewrite Mapped. intros current [= <-]. exists status, Ptrofs.zero. exact (conj eq_refl PrivateStatus).
        -- split; [exact Run |]. split; [exact Config |]. split; [exact Reaped |]. split.
           ++ intros n' child AtChild; unfold after, MainSpawnLoop.worker_waiting_with_snapshot.
              assert (Other : child <> pid).
              { intro Eq. subst child.
                apply nth_error_In in AtChild. destruct (Choices _ AtChild) as (_ & Fresh & _). congruence. }
              cbn [update_life replace_processes processes].
              rewrite PTree.gso by exact Other. exact (Workers n' child AtChild).
           ++ split; [exact Current |]. now rewrite Representation.
Qed.
