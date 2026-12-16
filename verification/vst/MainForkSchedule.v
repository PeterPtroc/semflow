From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From compcert Require Smallstep.
From SemFlow Require Import MainClight MainWait MainForkEntry MainForkReturn ProcessCore ProcessSequential.
From SemFlow Require ConfigActors MainChildCounts MainChildEntry MainClose MainIpcReturn.
From SemFlow Require ProcessLinuxFile ProgramLink WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.
Local Definition code := MainIpcReturn.linked_run_children.

Definition initialized_temps run cfg reaped pa pb := PTree.set _i (counter 0)
  (PTree.set _t'28 (MainClose.vint pb) (PTree.set _t'29 (MainClose.vint pa) (MainChildEntry.child_temps run cfg reaped))).

Theorem scheduled_c_path_preserves_peers ge pid w w' peer :
  peer <> pid -> scheduled_c_steps ge pid w w' ->
  PTree.get peer (processes w') = PTree.get peer (processes w).
Proof.
  intros Other Path. induction Path as [w | w m w' Step Rest IH]; [reflexivity |].
  rewrite IH. change (schedule clight_internal_step ge w pid CStep m) in Step.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Import Reduction Export]; subst.
  inversion Reduction; subst; cbn [update_life replace_processes processes]; now rewrite PTree.gso.
Qed.

(* The initializer preserves the same frame used to justify the first
   guard test and to track the per-iteration PID table. *)
Theorem run_children_initializes_spawn_loop program w pid p k jm run cfg reaped view count pa pb ca cb F :
  let groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb in
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program -> PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (Ctypes.Internal code) (MainChildEntry.child_args run cfg reaped) k (m_dry jm)) ->
  mapping w = Some view -> Mem.valid_block (m_dry jm) (shared_block view) ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) -> app_pred (groups * (actors * F)) (m_phi jm) ->
  exists after ready children producers status,
    scheduled_c_steps (globalenv program) pid w after /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (State code spawn_loop (Kseq reap_tail k) (MainChildEntry.child_env children producers status)
        (initialized_temps run cfg reaped pa pb) (m_dry ready)))) /\
    (forall peer, peer <> pid -> PTree.get peer (processes after) = PTree.get peer (processes w)) /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustments after = adjustments w /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\ children <> shared_block view /\
    producers <> shared_block view /\ status <> shared_block view /\
    MainChildEntry.spawn_images (m_dry jm) (m_dry ready) children producers status /\
    app_pred (MainChildEntry.pid_table children MainChildEntry.empty_pids * (actors *
      (MainChildCounts.producers_at producers [MainClose.vint pa; MainClose.vint pb] *
       (groups * (MainChildEntry.child_status_uninit status * F))))) (m_phi ready).
Proof.
  cbn zeta. intros Linked Present Live Map Valid Import Owned.
  set (ge := globalenv program) in *.
  set (groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) pa pb ca cb) in *.
  set (actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero)) in *.
  destruct (MainChildEntry.run_children_initializes_child_table ge w pid p k jm run cfg reaped view _
    Present Live Map Valid Import Owned) as (middle & stack & children & producers & status & Stack & At & M & SameSet & Undo & Sync & Current & C & P & S & Images).
  set (ve := MainChildEntry.child_env children producers status).
  set (te := MainChildEntry.child_temps run cfg reaped).
  set (counted := PTree.set _t'28 (MainClose.vint pb) (PTree.set _t'29 (MainClose.vint pa) te)).
  set (pids := MainChildEntry.pid_table children MainChildEntry.empty_pids) in *.
  set (st := MainChildEntry.child_status_uninit status) in *.
  assert (app_pred (MainChildEntry.producer_counts_uninit producers * (groups * (pids * (actors * (st * F)))))
    (m_phi stack)) as StartCounts.
  { eapply WritevMemory.use_derives; [|exact Current]. cancel. }
  destruct (MainChildCounts.run_children_initializes_producer_counts program k stack children producers status run cfg reaped
    view pa pb ca cb _ Linked P Sync StartCounts) as (ready & Counted & CountSync & Keep & CountImage & CountWrites & Frame).
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _
    (run_children_starts_spawn_loop ge k ve counted (m_dry ready)) CountSync) as Loop.
  assert (Smallstep.star ordinary_view_step ge
    (State code MainChildEntry.after_child_array k ve te (m_dry stack), Some view) E0
    (State code spawn_loop (Kseq reap_tail k) ve (initialized_temps run cfg reaped pa pb) (m_dry ready), Some view)) as Path.
  { eapply Smallstep.star_trans with (t1 := E0) (t2 := E0); [exact Counted | exact Loop | reflexivity]. }
  set (proc := process (parent_pid p) (errno_cell p)
    (Running (State code MainChildEntry.after_child_array k ve te (m_dry stack)))) in At.
  pose proof (ordinary_view_path_schedules _ pid _ _ Path middle proc At eq_refl M) as ToLoop.
  set (after := install_view middle pid proc
    (State code spawn_loop (Kseq reap_tail k) ve (initialized_temps run cfg reaped pa pb) (m_dry ready), Some view)) in ToLoop.
  assert (scheduled_c_steps ge pid w after) as FullPath.
  { apply clos_rt_rt1n. eapply Relation_Operators.rt_trans; apply clos_rt1n_rt; [exact Stack | exact ToLoop]. }
  exists after, ready, children, producers, status. split; [exact FullPath |].
  split; [apply PTree.gss |]. split.
  - intros peer Other. eapply scheduled_c_path_preserves_peers; eassumption.
  - split; [reflexivity |]. split; [exact SameSet |]. split; [exact Undo |]. split; [exact CountSync |].
    split; [exact C |]. split; [exact P |]. split; [exact S |].
    split; [eapply MainChildEntry.spawn_images_trans; [exact Images|exact Keep|exact CountImage|exact CountWrites|now right]|].
    eapply WritevMemory.use_derives; [|exact Frame]. unfold pids, st, groups in *. cancel.
Qed.

Definition successful_fork w pid p child k ve te m :=
  update_life (after_fork w pid child p (fork_cont k ve te) m) pid p
    (Running (Returnstate (pid_result child) (fork_cont k ve te) m)).

(* This is one existing kernel rule at the resolved Clight call site.
   Availability of a PID is a premise of this successful path. *)
Theorem spawn_fork_success_enabled ge w pid p child k ve te m view :
  PTree.get pid (processes w) = Some p -> life p = Running (fork_callstate k ve te m) ->
  mapping w = Some view -> import_shared (Some view) m = Some m ->
  PTree.get child (processes w) = None -> Z.pos child <= Int.max_signed ->
  schedule clight_internal_step ge w pid (Forked child) (successful_fork w pid p child k ve te m).
Proof.
  intros Present Live Map Imported Fresh Fits. unfold successful_fork.
  eapply Scheduled with (original := fork_callstate k ve te m) (synchronized := m)
    (w' := after_fork w pid child p (fork_cont k ve te) m) (region := mapping w).
  - exact Present.
  - exact Live.
  - now rewrite Map.
  - change (reduce clight_internal_step ge pid p w
      (syscall "fork" (mksignature [] AST.Xint cc_default) [] tint cc_default [] (fork_cont k ve te) m)
      (Forked child) (Running (Returnstate (pid_result child) (fork_cont k ve te) m))
      (after_fork w pid child p (fork_cont k ve te) m)).
    now apply ReduceFork.
  - cbn [reconcile after_fork mapping state_mem]. apply (shared_snapshot_round_trip _ m m). now rewrite Map.
Qed.

Definition parent_return p k ve te child m := process (parent_pid p) (errno_cell p)
  (Running (Returnstate (pid_result child) (fork_cont k ve te) m)).
Definition child_return pid p k ve te m := process (Some pid) (errno_cell p)
  (Running (Returnstate (Vint Int.zero) (fork_cont k ve te) m)).
Definition at_loop k ve te m := State code spawn_loop k ve te m.

(* One iteration schedules the actual fork and both branches. The child
   reaches the linked worker function with the parent's loop index and
   the same private snapshot. The parent records that child's PID. *)
Theorem run_children_spawns_one program w pid p k ve te jm view run cfg children i count child ids F :
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  let tested := tested_temps te count in
  let next := next_iteration tested (Int.repr (Z.pos child)) i in
  ProgramLink.linked = Some program -> 0 <= i < count -> count <= 32 -> Z.pos child <= Int.max_signed ->
  PTree.get pid (processes w) = Some p -> life p = Running (at_loop k ve te (m_dry jm)) ->
  PTree.get child (processes w) = None -> mapping w = Some view ->
  import_shared (Some view) (m_dry jm) = Some (m_dry jm) ->
  te ! _run = Some (Vptr run Ptrofs.zero) -> te ! _config = Some (Vptr cfg Ptrofs.zero) ->
  te ! _i = Some (counter i) -> ve ! _fork = None -> ve ! _worker_run = None ->
  ve ! _children = Some (children, MainChildEntry.children_type) -> children <> shared_block view ->
  app_pred (MainChildEntry.pid_table children ids * (actors * F)) (m_phi jm) ->
  exists waiting forked recorded after ready,
    scheduled_c_steps (globalenv program) pid w waiting /\
    schedule clight_internal_step (globalenv program) waiting pid (Forked child) forked /\
    scheduled_c_steps (globalenv program) pid forked recorded /\
    scheduled_c_steps (globalenv program) child recorded after /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (at_loop k ve next (m_dry ready)))) /\
    PTree.get child (processes after) = Some (process (Some pid) (errno_cell p)
      (Running (at_worker_call k ve tested run cfg i (m_dry jm)))) /\
    (forall peer, peer <> pid -> peer <> child -> PTree.get peer (processes after) = PTree.get peer (processes w)) /\
    mapping after = Some view /\ semaphore_set after = semaphore_set w /\ adjustment after child = zero_adj /\
    import_shared (Some view) (m_dry ready) = Some (m_dry ready) /\
    app_pred (MainChildEntry.pid_table children (upd_Znth i ids (pid_result child)) * (actors * F)) (m_phi ready).
Proof.
  cbn zeta. intros Linked Index Count Fits Present Live Fresh Map Imported Run Config Ival ForkSym WorkerSym Children Private Own.
  set (ge := globalenv program) in *.
  set (actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero)) in *.
  set (table := MainChildEntry.pid_table children ids) in *.
  assert (app_pred (actors * (table * F)) (m_phi jm)) as ActorFrame.
  { eapply WritevMemory.use_derives; [|exact Own]. cancel. }
  pose proof (run_children_tests_spawn_loop program k ve te jm cfg count i _ Linked ltac:(lia) Count Config Ival ForkSym ActorFrame) as Test.
  rewrite (proj2 (Z.ltb_lt i count) ltac:(lia)) in Test.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Test Imported) as ForkPath.
  set (tested := tested_temps te count) in *.
  pose proof (ordinary_view_path_schedules _ pid _ _ ForkPath w p Present Live Map) as ToCall.
  set (call := fork_callstate k ve tested (m_dry jm)) in *.
  set (waiting := install_view w pid p (call, Some view)) in *.
  set (awaiting := process (parent_pid p) (errno_cell p) (Running call)).
  assert (Distinct : pid <> child) by congruence.
  assert (Other : child <> pid) by congruence.
  assert (FreshAtWait : PTree.get child (processes waiting) = None).
  { rewrite (scheduled_c_path_preserves_peers _ _ _ _ _ Other ToCall). exact Fresh. }
  pose proof (spawn_fork_success_enabled ge waiting pid awaiting child k ve tested (m_dry jm) view
    (PTree.gss _ _ _) eq_refl eq_refl Imported FreshAtWait Fits) as Fork.
  set (forked := successful_fork waiting pid awaiting child k ve tested (m_dry jm)) in *.
  set (preturn := parent_return p k ve tested child (m_dry jm)).
  set (creturn := child_return pid p k ve tested (m_dry jm)).
  assert (PReturn : PTree.get pid (processes forked) = Some preturn) by apply PTree.gss.
  assert (CReturn : PTree.get child (processes forked) = Some creturn).
  { unfold forked, successful_fork, creturn, child_return. cbn [update_life replace_processes processes].
    rewrite PTree.gso by exact Other.
    exact (proj1 (fork_child_inherits_snapshot waiting pid child awaiting (fork_cont k ve tested) (m_dry jm))). }
  assert (IndexTested : tested ! _i = Some (counter i)) by
    (unfold tested, tested_temps; now rewrite PTree.gso by discriminate).
  assert (RunTested : tested ! _run = Some (Vptr run Ptrofs.zero)) by
    (unfold tested, tested_temps; now rewrite PTree.gso by discriminate).
  assert (ConfigTested : tested ! _config = Some (Vptr cfg Ptrofs.zero)) by
    (unfold tested, tested_temps; now rewrite PTree.gso by discriminate).
  destruct (run_children_records_fork_pid ge k ve tested child jm view children i ids _
    Fits ltac:(lia) IndexTested Children Private Imported Own) as (ready & ParentPath & Sync & Current).
  pose proof (ordinary_view_path_schedules _ pid _ _ ParentPath forked preturn PReturn eq_refl eq_refl) as Parent.
  set (ret := at_loop k ve (next_iteration tested (Int.repr (Z.pos child)) i) (m_dry ready)).
  set (recorded := install_view forked pid preturn (ret, Some view)).
  change (scheduled_c_steps ge pid forked recorded) in Parent.
  assert (CRecorded : PTree.get child (processes recorded) = Some creturn) by
    (rewrite (scheduled_c_path_preserves_peers _ _ _ _ _ Other Parent); exact CReturn).
  pose proof (run_children_dispatches_child program k ve tested run cfg i (m_dry jm)
    Linked WorkerSym RunTested ConfigTested IndexTested) as Dispatch.
  pose proof (ProcessLinuxFile.unchanged_c_steps_view _ _ _ _ Dispatch Imported) as ChildPath.
  pose proof (ordinary_view_path_schedules _ child _ _ ChildPath recorded creturn CRecorded eq_refl eq_refl) as Child.
  set (after := install_view recorded child creturn (at_worker_call k ve tested run cfg i (m_dry jm), Some view)).
  change (scheduled_c_steps ge child recorded after) in Child.
  exists waiting, forked, recorded, after, ready. split; [exact ToCall |]. split; [exact Fork |].
  split; [exact Parent |]. split; [exact Child |]. split.
  - rewrite (scheduled_c_path_preserves_peers _ _ _ _ _ Distinct Child). apply PTree.gss.
  - split; [apply PTree.gss |]. split.
    + intros peer NotParent NotChild.
      rewrite (scheduled_c_path_preserves_peers _ _ _ _ _ NotChild Child),
        (scheduled_c_path_preserves_peers _ _ _ _ _ NotParent Parent).
      unfold forked, successful_fork. cbn [update_life replace_processes processes after_fork].
      rewrite !PTree.gso by assumption. exact (scheduled_c_path_preserves_peers _ _ _ _ _ NotParent ToCall).
    + split; [reflexivity |]. split; [reflexivity |]. split.
      * unfold after, recorded, forked, successful_fork, adjustment.
        cbn [install_view update_life replace_processes after_fork adjustments]. now rewrite PTree.grs.
      * now split.
Qed.
