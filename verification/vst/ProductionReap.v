From SemFlow Require Import ProductionRootSpan ProductionCommitSpan ProductionPrivateSteps.
From SemFlow Require Import ProductionRootActions.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainClight MainForkEntry MainReapTable ProcessCore ProcessSleep ProductionControl
  ProductionExecution ProductionLedger ProductionParent ProductionSpawn ProductionWaitFrame ProductionWaitReturn.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask Input MainChildEntry MainIpcReturn
  MainReapEntry MainReapStart MainSpawnLoop MainWait ProductionComposition ProductionDiagnostics ProductionMainRead ProgramLink Protocol
  SharedInit WorkerSpawnResources WritevMemory.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainIpcReturn.linked_run_children.

Theorem fair_parent_waits points program call run n ep b k children producers status te cfg count ids jm R :
  let pid := root_pid call in let ve := MainChildEntry.child_env children producers status in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  cfg <> b -> 0 < count <= 32 -> PTree.get _config te = Some (Vptr cfg Ptrofs.zero) ->
  (spawn_frame children (pid_cells (map Some ids)) cfg count R * TT)%logic (m_phi jm) ->
  ledger pid ids (at_state run n) ->
  at_control pid None ep b (m_dry jm) (State code Sskip (Kseq reap_tail k) ve te) (at_state run n) ->
  exists j, (n <= j)%nat /\ local_actions run pid n j /\ ledger pid ids (at_state run j) /\
    at_control pid None ep b (m_dry jm) (MainReapStart.at_first_waitpid k ve te count status) (at_state run j).
Proof.
  intros pid ve Linked Exec Fair Healthy Cfg Bounds Config Owned Inv Start.
  assert (Count : (ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) *
    (MainChildEntry.pid_table children (pid_cells (map Some ids)) * (R * TT)))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold spawn_frame, table_frame. cancel. }
  pose proof MainForkEntry.linked_actor_count_layout as Layout. rewrite Linked in Layout.
  eapply deadline_local_guarded_path; [exact Linked|exact Exec|exact Fair|apply ledger_local_frame|exact Inv| | |exact Start].
  2: { apply MainReapStart.first_waitpid_control; [exact Linked|exact Bounds|reflexivity|reflexivity]. }
  intros bytes m Import. apply (MainForkEntry.eval_actor_count _ ve te _ cfg count Layout Config).
  exact (actor_count_guard _ _ _ _ _ Cfg Count bytes m Import).
Qed.

Theorem fair_valid_input_first_waitpid points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists mapped created configured start t j eb eo le regs fd rb cfg reaped b sid actors tasks children producers status ids te jm,
    let pid := root_pid call in let ep := Vptr eb eo in let count := Zlength actors in
    let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid in
    let ve := MainChildEntry.child_env children producers status in
    let R := (spawn_private rb cfg b sid conf actors tasks producers status eb eo * caller_reserve k b ep reaped cfg conf actors tasks)%logic in
    (mapped < created < configured)%nat /\ (configured < start)%nat /\ (t <= j)%nat /\
    action_at run mapped = Some (KernelEvent (ProcessAction pid (Mapped b SharedInit.shared_size))) /\
    action_at run created = Some (KernelEvent (ProcessAction pid (SemaphoreCreated sid))) /\
    action_at run configured = Some (KernelEvent (ProcessAction pid (SemaphoreConfigured (Protocol.permits (Input.input_initial conf records))))) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    PTree.get _output_fd regs = Some (Vint fd) /\ (PTree.get _result regs = Some (Vint Int.one) /\ ProductionMainChildren.main_layout le /\
      ProductionFirstFork.spawn_separation program cfg tasks children producers status /\
      root_entry call run start b k ve le rb cfg reaped fd tasks) /\
    cfg <> b /\ rb <> b /\ children <> b /\ producers <> b /\ status <> b /\ eb <> b /\
    (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) /\
    4 <= count <= 32 /\ Zlength ids = count /\ NoDup ids /\
    launch_history (worker_launch call run ep b (Kseq reap_tail k) ve rb cfg reaped actors tasks) start ids t /\
    launch_projection run pid start t j ids /\ launch_origin program call conf records (at_state run start) b sid cfg tasks /\
    ledger pid ids (at_state run j) /\ spawn_registers te rb cfg reaped count /\ reaped <> b /\
    (spawn_frame children (pid_cells (map Some ids)) cfg count R * TT)%logic (m_phi jm) /\
    at_control pid None ep b (m_dry jm) (MainReapStart.at_first_waitpid k ve te count status) (at_state run j).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_spawns_workers _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (mapped & created & configured & start & t & eb & eo & le & regs & fd & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & ids & te & jm & Order & Later & Mapped & Created & Configured & Prefix & Fd & Result &
        Cfg & Run & Table & Prod & Status & Err & Align & Text & Unique & Bounds & Size & Distinct & History & Before & Origin & Inv & Regs & Flag & Frame & Ended).
  rewrite <- (proj1 (spawn_fills_pid_table ids)) in Frame.
  destruct (fair_parent_waits _ _ _ _ _ _ _ _ _ _ _ _ _ (Zlength actors) _ _ _ Linked Exec (proj1 Allowed) Healthy Cfg
    ltac:(lia) (proj1 (proj2 Regs)) Frame Inv Ended) as (j & Time & After & Ledger & Wait).
  exists mapped, created, configured, start, t, j, eb, eo, le, regs, fd, rb, cfg, reaped, b, sid, actors, tasks,
    children, producers, status, ids, te, jm. cbn zeta.
  refine (conj Order (conj Later (conj Time (conj Mapped (conj Created (conj Configured (conj Prefix (conj Fd (conj Result _))))))))).
  refine (conj Cfg (conj Run (conj Table (conj Prod (conj Status (conj Err (conj Align (conj Text (conj Unique _))))))))).
  exact (conj Bounds (conj Size (conj Distinct (conj History (conj (deadline_launch_tail _ _ _ _ _ _ Before After) (conj Origin (conj Ledger (conj Regs (conj Flag (conj Frame Wait)))))))))).
Qed.

Lemma launched_pids_fit call run ep b k ve rb cfg reaped actors tasks start ids t :
  launch_history (worker_launch call run ep b k ve rb cfg reaped actors tasks) start ids t ->
  Forall (fun child => Z.pos child <= Int.max_signed) ids.
Proof.
  intro History. apply Forall_forall. intros child Member.
  destruct (In_nth_error _ _ Member) as (i & At).
  destruct (proj2 (launch_history_index _ _ _ _ History) _ _ At) as (j & Range & _ & _ & Bound & _). exact Bound.
Qed.

Lemma spawn_frame_outside children ids cfg count b R :
  children <> b -> cfg <> b -> private_to b R -> private_to b (spawn_frame children ids cfg count R).
Proof.
  intros Table Cfg Outside bytes. unfold spawn_frame, table_frame.
  apply WorkerSpawnResources.sepcon_private.
  - apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Table.
  - apply WorkerSpawnResources.sepcon_private; [|apply Outside].
    apply WorkerSpawnResources.actor_field_private. intros view [= <-]. exact Cfg.
Qed.

Theorem fair_parent_collect points program call run n eb eo b k ve te remaining status ids jm old R :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  eb <> b -> status <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> private_to b R ->
  Forall (fun child => Z.pos child <= Int.max_signed) ids ->
  (parent_wait_frame eb eo status old R * TT)%logic (m_phi jm) -> ledger pid ids (at_state run n) ->
  at_control pid None ep b (m_dry jm) (MainReapStart.at_first_waitpid k ve te remaining status) (at_state run n) ->
  exists j child t after, (n <= j < t)%nat /\ root_gap run pid status n t /\ action_at run j = Some (KernelEvent (ProcessAction pid (Reaped child Int.zero))) /\
    In child ids /\ ledger pid (remove Pos.eq_dec child ids) (at_state run t) /\
    at_control pid None ep b (m_dry after) (Returnstate (pid_result child) (MainReapStart.reap_caller_cont k ve te remaining))
      (at_state run t) /\ (parent_wait_frame eb eo status (Vint Int.zero) R * TT)%logic (m_phi after).
Proof.
  intros pid ep Linked Exec Allowed Healthy Err Status Align Outside Fits Frame Inv Start.
  eapply (fair_reap_returns points program call run n eb eo b jm (MainReapStart.reap_caller_cont k ve te remaining)
    (MainReapEntry.wait_temps Int.mone (Vptr status Ptrofs.zero)) status ids old R
    Linked Exec Allowed Healthy Err Status Align Outside I Fits); [| |exact Frame|exact Inv|exact Start].
  - unfold MainReapEntry.wait_temps. rewrite PTree.gso by discriminate. apply PTree.gss.
  - apply PTree.gss.
Qed.

Theorem fair_valid_input_reaps_worker points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists start stop forked j t eb eo le regs rb cfg reaped b sid actors tasks children producers status ids te jm i child,
    let pid := root_pid call in let ep := Vptr eb eo in let count := Zlength actors in
    let k := MainIpcReturn.children_cont (Kseq ProductionMainRead.main_tail Kstop) le regs b (Input.capacity conf) sid in
    let ve := MainChildEntry.child_env children producers status in
    let R := parent_payload rb cfg b sid conf actors tasks producers (initial_counts conf) in
    let launch := worker_launch call run ep b (Kseq reap_tail k) ve rb cfg reaped actors tasks in
    (start <= forked < stop)%nat /\ (stop <= j < t)%nat /\ nth_error ids i = Some child /\
    launch (Z.of_nat i) child forked /\ action_at run j = Some (KernelEvent (ProcessAction pid (Reaped child Int.zero))) /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ rb <> b /\ children <> b /\ producers <> b /\ status <> b /\ eb <> b /\
    (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    (forall a, In a (ConfigTask.known_allocations tasks) -> ConfigOwned.id_block a <> b) /\
    private_to b R /\ 4 <= count <= 32 /\ Zlength ids = count /\ NoDup ids /\
    launch_history launch start ids stop /\ pool_origin call conf records (at_state run start) b sid /\
    ledger pid (remove Pos.eq_dec child ids) (at_state run t) /\
    spawn_registers te rb cfg reaped count /\
    (parent_wait_frame eb eo status (Vint Int.zero) (spawn_frame children (pid_cells (map Some ids)) cfg count R) * TT)%logic (m_phi jm) /\
    at_control pid None ep b (m_dry jm) (Returnstate (pid_result child) (MainReapStart.reap_caller_cont k ve te count)) (at_state run t).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_first_waitpid _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (mapped & created & configured & start & stop & n & eb & eo & le & regs & fd & rb & cfg & reaped & b & sid & actors & tasks &
        children & producers & status & ids & te & base & Order & Later & Time & Mapped & Created & Configured & Prefix & Fd & Result &
        Cfg & Run & Table & Prod & Status & Err & Align & Text & Unique & Bounds & Size & Distinct & History & Before & Origin & Inv & Regs & Flag & Frame & Wait).
  set (R := parent_payload rb cfg b sid conf actors tasks producers (initial_counts conf)).
  assert (Outside : private_to b R) by (apply parent_payload_outside; assumption).
  assert (Owned : (parent_wait_frame eb eo status Vundef (spawn_frame children (pid_cells (map Some ids)) cfg (Zlength actors) R) * TT)%logic
    (m_phi base)).
  { assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Frame]. unfold parent_wait_frame, spawn_frame, table_frame, spawn_private, R.
    change (MainChildEntry.child_status_uninit status) with (@data_at MainWait.CompSpecs Tsh tint Vundef (Vptr status Ptrofs.zero)).
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (fair_parent_collect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Allowed Healthy Err Status Align
    (spawn_frame_outside _ _ _ _ _ _ Table Cfg Outside) (launched_pids_fit _ _ _ _ _ _ _ _ _ _ _ _ _ _ History) Owned Inv Wait)
    as (j & child & t & after & Times & _ & Reap & Member & New & At & Cells).
  destruct (In_nth_error _ _ Member) as (i & Index).
  destruct (proj2 (launch_history_index _ _ _ _ History) _ _ Index) as (forked & Range & Launch).
  exists start, stop, forked, j, t, eb, eo, le, regs, rb, cfg, reaped, b, sid, actors, tasks, children, producers, status,
    ids, te, after, i, child. cbn zeta.
  refine (conj Range (conj _ (conj Index (conj Launch (conj Reap (conj Prefix _)))))); [lia|].
  refine (conj Cfg (conj Run (conj Table (conj Prod (conj Status (conj Err (conj Align (conj Text (conj Outside _))))))))).
  exact (conj Bounds (conj Size (conj Distinct (conj History (conj (proj1 Origin) (conj New (conj Regs (conj Cells At)))))))).
Qed.
