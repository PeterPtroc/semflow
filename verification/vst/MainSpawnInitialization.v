From Coq Require Import Relation_Operators.
From VST.floyd Require Import proofauto.
From VST.msl Require predicates_hered.
From VST.veric Require juicy_mem.
From compcert Require Import Events Maps Memdata.
From SemFlow Require Import MainClight MainWait ProcessCore ProcessSleep ProcessWritev.
From SemFlow Require MainBufferResources MainChildCounts MainChildEntry MainClose MainForkEntry MainInitialization MainIpcReturn.
From SemFlow Require MainMapRequest MainSharedInit MainSpawnLoop ConfigActors ProcessLinuxFile ProcessProjectionLifecycle ProcessSequential ProgramLink Protocol SharedInit WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.
Local Notation app_pred := predicates_hered.app_pred.
Local Notation m_phi := juicy_mem.m_phi.
Local Notation m_dry := juicy_mem.m_dry.
Local Definition at_time := MainInitialization.at_time.
Local Definition action pid e := FileTimedEvent (ProcessAction pid e).

Inductive file_run : FileHost -> list FileEvent -> FileHost -> Prop :=
| FileRunNil w : file_run w [] w
| FileRunCons w next after e es :
    ProcessLinuxFile.linux_file_step w e next -> file_run next es after -> file_run w (e :: es) after.

Local Lemma file_run_append w middle after a b :
  file_run w a middle -> file_run middle b after -> file_run w (a ++ b) after.
Proof. induction 1; intro Tail; cbn; eauto using FileRunCons. Qed.

Local Lemma file_c_run pid w after :
  ProcessLinuxFile.linux_file_c_steps pid w after -> exists n, file_run w (repeat (action pid CStep) n) after.
Proof.
  induction 1 as [w | w next after Step _ [n Run]].
  - exists 0%nat. constructor.
  - exists (S n). econstructor; eassumption.
Qed.

Fixpoint fork_labels events :=
  match events with
  | [] => []
  | FileTimedEvent (ProcessAction _ (Forked child)) :: tail => child :: fork_labels tail
  | _ :: tail => fork_labels tail
  end.

Local Lemma fork_labels_append a b :
  fork_labels (a ++ b) = fork_labels a ++ fork_labels b.
Proof. induction a as [|[op|reply] a IH]; try destruct op as [|pid e|pid|pid reason]; try destruct e; cbn; congruence. Qed.

Local Lemma fork_labels_c pid n : fork_labels (repeat (action pid CStep) n) = [].
Proof. induction n; cbn; auto. Qed.

Theorem spawn_path_runs_in_timed_file program pid w candidates after now sleeps out :
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  (forall child, In child candidates -> PTree.get child sleeps = None) ->
  MainSpawnLoop.spawn_path (globalenv program) pid w candidates after ->
  exists events, file_run (at_time now sleeps out w) events (at_time now sleeps out after) /\ fork_labels events = candidates.
Proof.
  intros Linked Idle ChildIdle Path. induction Path as [w after Done | w waiting forked recorded ready after child rest Guard Fork Parent Child Tail IH].
  - destruct (file_c_run _ _ _ (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid w after now sleeps out Linked Idle Done))
      as (n & Run). exists (repeat (action pid CStep) n). split; [exact Run | apply fork_labels_c].
  - destruct (file_c_run _ _ _ (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid w waiting now sleeps out Linked Idle Guard))
      as (n & Before).
    destruct (file_c_run _ _ _ (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid forked recorded now sleeps out Linked Idle Parent))
      as (m & Saved).
    assert (PTree.get child sleeps = None) as ChildReady by (apply ChildIdle; now left).
    destruct (file_c_run _ _ _ (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program child recorded ready now sleeps out Linked ChildReady Child))
      as (l & Dispatched).
    destruct IH as (tail & Rest & Labels); [intros peer Member; apply ChildIdle; now right |].
    exists (repeat (action pid CStep) n ++ action pid (Forked child) ::
      repeat (action pid CStep) m ++ repeat (action child CStep) l ++ tail). split.
    + eapply file_run_append; [exact Before |]. eapply FileRunCons with (next := at_time now sleeps out forked).
      * apply (MainInitialization.stock_event_on_file_host pid (Forked child) now sleeps out waiting forked Idle).
        exists program. exact (conj Linked Fork).
      * eapply file_run_append; [exact Saved |]. eapply file_run_append; eassumption.
    + rewrite fork_labels_append, fork_labels_c. cbn. now rewrite !fork_labels_append, !fork_labels_c, Labels.
Qed.

Local Definition participants w := processes (timed_process_host (file_timed_host w)).

Local Lemma initialization_preserves_peer before after pid peer event :
  peer <> pid ->
  (event = CStep \/ (exists sid, event = SemaphoreCreated sid) \/ (exists sems, event = SemaphoreConfigured sems)) ->
  ProcessLinuxFile.linux_file_step before (action pid event) after ->
  PTree.get peer (participants after) = PTree.get peer (participants before).
Proof.
  intros Other Ordinary Step. unfold action in Step. inversion Step; subst.
  match goal with Timed : timed_step _ _ (ProcessAction _ _) _ |- _ => inversion Timed; subst end.
  match goal with Fragment : production_fragment_step _ _ _ _ _ |- _ =>
    destruct Fragment as (program & Linked & Schedule); inversion Schedule; subst
  end.
  destruct Ordinary as [-> | [(sid & ->) | (sems & ->)]];
    match goal with Reduction : reduce _ _ _ _ _ _ _ _ _ |- _ => inversion Reduction; subst end;
    unfold participants; cbn [file_timed_host timed_process_host update_life replace_processes processes replace_set];
    now rewrite PTree.gso.
Qed.

Local Lemma file_c_path_preserves_peer before after pid peer :
  peer <> pid -> ProcessLinuxFile.linux_file_c_steps pid before after ->
  PTree.get peer (participants after) = PTree.get peer (participants before).
Proof.
  intros Other Path. induction Path as [before | before next after Step _ IH]; [reflexivity |].
  rewrite IH. apply (initialization_preserves_peer _ _ _ _ CStep Other); [now left | exact Step].
Qed.

Local Lemma live_pool jm b cap F :
  app_pred (MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero) * F) (m_phi jm) ->
  Mem.valid_block (m_dry jm) b.
Proof.
  intro Owned. destruct (MainBufferResources.trace_count_store_preserves_pool jm b cap F Owned) as (unused & Store & _).
  apply Mem.valid_access_valid_block with (chunk := Mint32) (ofs := 788).
  eapply Mem.valid_access_implies; [eapply Mem.store_valid_access_3; exact Store | constructor].
Qed.

(* The same timed/file scheduler runs the setup and the complete spawn
   phase. Each chosen kernel PID is linked to its actual worker index. *)
Theorem main_mapping_to_spawned_children {Job} program w replied pid p k le te run cfg reaped b cap old sid jm R
    now sleeps out (pa pb : list (list Job)) ca cb count ga gb gc gd candidates :
  let addr := Vptr b Ptrofs.zero in
  let run_addr := Vptr run Ptrofs.zero in
  let capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero) in
  let pool := MainSharedInit.initialized_shared cap addr in
  let groups := MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) ga gb gc gd in
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  let sems := Protocol.permits (Protocol.initial cap pa pb ca cb) in
  let timed := at_time now sleeps out in
  ProgramLink.linked = Some program -> clight_production_fragment w pid (Mapped b SharedInit.shared_size) replied ->
  PTree.get pid (processes w) = Some p -> life p = Running (MainMapRequest.waiting_for_mmap k le te (m_dry jm)) ->
  le ! _run = Some (run, MainClose.t_run) -> le ! _config = Some (cfg, MainClose.t_config) ->
  le ! _all_reaped = Some (reaped, tbool) -> le ! _buffer_init = None -> le ! _ipc_create = None ->
  le ! MainIpcReturn.children_sym = None -> PTree.get pid sleeps = None -> 2 <= cap <= 32 ->
  semaphore_set w = None -> 0 <= Int.signed sid ->
  app_pred (MainClose.run_args Tsh run_addr Vundef old * (capacity * (groups * (actors * R)))) (m_phi jm) ->
  Zlength candidates = count -> count <= 32 -> NoDup candidates ->
  (forall child, In child candidates -> Z.pos child <= Int.max_signed /\
    PTree.get child (processes replied) = None /\ PTree.get child sleeps = None) ->
  exists after events view final children producers status child_temps,
    file_run (timed replied) events (timed after) /\ fork_labels events = candidates /\
    PTree.get pid (processes after) = Some (process (parent_pid p) (errno_cell p)
      (Running (State MainIpcReturn.linked_run_children Sskip
        (Kseq MainForkEntry.reap_tail (MainIpcReturn.children_cont k le te b cap sid))
        (MainChildEntry.child_env children producers status) child_temps (m_dry final)))) /\
    (forall n child, nth_error candidates n = Some child -> MainSpawnLoop.worker_waiting_with_snapshot after pid run cfg child (Z.of_nat n) (actors * R)) /\
    mapping after = Some view /\ shared_block view = b /\ semaphore_set after = Some (sid, sems) /\
    app_pred (MainChildEntry.pid_table children (MainSpawnLoop.spawned_pid_table candidates) * (actors *
      (MainChildCounts.producers_at producers [MainClose.vint ga; MainClose.vint gb] *
       (groups * (MainChildEntry.child_status_uninit status * (MainClose.run_args Tsh run_addr addr sid *
        (capacity * (pool * R)))))))) (m_phi final) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    children <> shared_block view /\ status <> shared_block view /\
    child_temps ! _run = Some run_addr /\ child_temps ! _config = Some (Vptr cfg Ptrofs.zero) /\
    child_temps ! _all_reaped = Some (Vptr reaped Ptrofs.zero).
Proof.
  cbn zeta. intros Linked Mapped Present Live Run Config Reaped Buffer Create Children Idle Bounds NoSet Sid Owned
    Extent Limit Unique Choices.
  set (init_frame := (MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) ga gb gc gd *
    (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * R))) in Owned.
  destruct (MainInitialization.main_mapping_to_children program w replied pid p k le te run cfg reaped b cap old sid jm
    init_frame now sleeps out pa pb ca cb Linked Mapped Present Live Run Config Reaped Buffer Create Children Idle Bounds NoSet Sid Owned)
    as (wait_create & created & wait_set & configured & waiting & ready & view & ToCreate & Created & ToConfigure & Configured &
        ToChildren & AtChildren & SemSet & Mutex & MappedView & Block & Sync & Frame).
  set (capacity := MainSharedInit.capacity_at cap (Vptr cfg Ptrofs.zero)) in *.
  set (pool := MainSharedInit.initialized_shared cap (Vptr b Ptrofs.zero)) in *.
  set (args := MainClose.run_args Tsh (Vptr run Ptrofs.zero) (Vptr b Ptrofs.zero) sid) in *.
  assert (app_pred (pool * (args * (capacity * init_frame))) (m_phi ready)) as PoolFrame.
  { eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
  assert (Mem.valid_block (m_dry ready) (shared_block view)) as Valid by
    (rewrite Block; eapply live_pool; exact PoolFrame).
  assert (app_pred (MainClose.counts_at Tsh (Vptr cfg Ptrofs.zero) ga gb gc gd *
    (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) * (args * (capacity * (pool * R))))) (m_phi ready)) as SpawnFrame.
  { unfold init_frame in Frame. eapply WritevMemory.use_derives; [|exact Frame]. cancel. }
  set (pr := process (parent_pid p) (errno_cell p)
    (Running (MainIpcReturn.main_waits_for_children k le te run cfg reaped b cap sid (m_dry ready)))) in AtChildren.
  assert (Fresh : forall child, In child candidates -> Z.pos child <= Int.max_signed /\ PTree.get child (processes waiting) = None).
  { intros child Member. destruct (Choices child Member) as (Fits & Unused & _). split; [exact Fits |].
    assert (child <> pid) as Other.
    { intro Equal. subst child.
      destruct (ProcessProjectionLifecycle.production_mapping_transition _ _ _ _ _ Mapped)
        as (_ & self & original & allocated & synced & cont & At & _ & _ & _ & Effect).
      rewrite Effect in Unused. cbn [processes update_life replace_processes replace_mapping] in Unused.
      rewrite PTree.gss in Unused. discriminate. }
    change (PTree.get child (participants (MainInitialization.at_time now sleeps out waiting)) = None).
    rewrite (file_c_path_preserves_peer _ _ _ _ Other ToChildren),
      (initialization_preserves_peer _ _ _ _ _ Other ltac:(right; right; eexists; reflexivity) Configured),
      (file_c_path_preserves_peer _ _ _ _ Other ToConfigure),
      (initialization_preserves_peer _ _ _ _ _ Other ltac:(right; left; eexists; reflexivity) Created),
      (file_c_path_preserves_peer _ _ _ _ Other ToCreate).
    exact Unused. }
  destruct (MainSpawnLoop.run_children_reaches_reap_loop program waiting pid pr (MainIpcReturn.children_cont k le te b cap sid)
    ready run cfg reaped view count ga gb gc gd candidates _ Linked AtChildren eq_refl MappedView Valid Sync SpawnFrame Extent Limit Unique Fresh)
    as (started & after & final & children & producers & status & temps & Init & Spawn & Parent & Workers & Map & SameSet & Synced & LastFrame & Private & StatusPrivate & RunTemp & CfgTemp & ReapedTemp).
  assert (LaterIdle : forall child, In child candidates -> PTree.get child sleeps = None) by
    (intros child Member; exact (proj2 (proj2 (Choices child Member)))).
  destruct (spawn_path_runs_in_timed_file program pid started candidates after now sleeps out Linked Idle LaterIdle Spawn)
    as (child_events & RunChildren & Pids).
  pose proof (ProcessLinuxFile.ordinary_c_steps_schedule_with_file program pid waiting started now sleeps out Linked Idle Init) as Started.
  destruct (file_c_run _ _ _ ToCreate) as (n & First).
  destruct (file_c_run _ _ _ ToConfigure) as (m & Second).
  destruct (file_c_run _ _ _ ToChildren) as (l & Third).
  destruct (file_c_run _ _ _ Started) as (j & Fourth).
  exists after, (repeat (action pid CStep) n ++ action pid (SemaphoreCreated sid) ::
    repeat (action pid CStep) m ++ action pid (SemaphoreConfigured (Protocol.permits (Protocol.initial cap pa pb ca cb))) ::
    repeat (action pid CStep) l ++ repeat (action pid CStep) j ++ child_events), view, final, children, producers, status, temps.
  split.
  - eapply file_run_append; [exact First |]. eapply FileRunCons; [exact Created |].
    eapply file_run_append; [exact Second |]. eapply FileRunCons; [exact Configured |].
    eapply file_run_append; [exact Third |]. eapply file_run_append; [exact Fourth | exact RunChildren].
  - split.
    + repeat (rewrite fork_labels_append, fork_labels_c; cbn). exact Pids.
    + split; [exact Parent |]. split.
      * intros index child Found. eapply MainSpawnLoop.worker_snapshot_entails; [|exact (Workers index child Found)]. cancel.
      * split; [exact Map |].
        split; [exact Block |]. split; [congruence |]. split; [exact LastFrame |].
        exact (conj Synced (conj Private (conj StatusPrivate (conj RunTemp (conj CfgTemp ReapedTemp))))).
Qed.

Definition file_event_actor out e :=
  match e with
  | FileTimedEvent Tick => None
  | FileTimedEvent (ProcessAction pid _) | FileTimedEvent (EnteredSleep pid)
  | FileTimedEvent (LeftSleep pid _) => Some pid
  | FileWritev _ => Some (file_owner out)
  end.

Local Lemma file_step_preserves_owner w e after :
  ProcessLinuxFile.linux_file_step w e after -> file_owner (file_output after) = file_owner (file_output w).
Proof. now destruct 1. Qed.

Local Lemma file_peer_preserves_running w e after peer pr s :
  ProcessLinuxFile.linux_file_step w e after -> file_event_actor (file_output w) e <> Some peer ->
  PTree.get peer (participants w) = Some pr -> life pr = Running s ->
  PTree.get peer (participants after) = Some pr.
Proof.
  intros Step Other Present Alive. destruct Step as [w next out op Timed |].
  - destruct Timed; cbn [file_event_actor file_output participants file_timed_host timed_process_host] in *;
      try exact Present.
    + match goal with Run : production_fragment_step _ _ _ _ _ |- _ => destruct Run as (program & _ & Run) end.
      eapply schedule_preserves_running_peer; [eassumption | congruence | exact Present | exact Alive].
    + unfold participants. cbn [file_timed_host timed_process_host update_life replace_processes processes].
      now rewrite PTree.gso by congruence.
  - cbn [file_event_actor file_output participants file_timed_host timed_process_host] in *.
    unfold participants. cbn [file_timed_host timed_process_host update_life replace_processes processes].
    now rewrite PTree.gso by congruence.
Qed.

(* Peers may run, sleep, reap, or write while the worker remains at its
   call. The mapping can change. Its dormant process state stays the same. *)
Theorem file_run_of_peers_preserves_running w events after peer pr s :
  file_run w events after ->
  Forall (fun e => file_event_actor (file_output w) e <> Some peer) events ->
  PTree.get peer (participants w) = Some pr -> life pr = Running s ->
  PTree.get peer (participants after) = Some pr.
Proof.
  induction 1 as [w | w next after e es Step _ IH]; intros Acts Present Alive; [exact Present |].
  inversion Acts as [|? ? Other Others]; subst.
  apply IH; [|eapply file_peer_preserves_running; eassumption | exact Alive].
  apply Forall_forall. intros event Member.
  pose proof (proj1 (Forall_forall _ _) Others event Member) as EventOK.
  destruct event; cbn [file_event_actor] in *; [exact EventOK |].
  now rewrite (file_step_preserves_owner _ _ _ Step).
Qed.
