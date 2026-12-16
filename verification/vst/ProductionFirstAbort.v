From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep MainClight MainForkEntry MainForkReturn MainAbortCall
  ProductionExecution ProductionRootKernel ProductionStartupFrame ProductionMainChildren ProductionCleanupWarning
  ProductionFirstFork ProductionForkDenied ProductionForkWarning ProductionInitializeClosed ProductionStartupLedger
  ProductionReportReturn ProductionUnmap.
From SemFlow Require ConfigReadPrefix ConfigReadState ConfigOwned Input MainClose MainIpcReturn MainChildEntry MainReapFinish
  MainSharedInit MainWait ProductionDiagnostics ProductionMainRead ProgramLink Protocol SharedInit WritevMemory.
#[local] Existing Instance MainWait.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation outer := (Kseq ProductionMainRead.main_tail Kstop).

Lemma pre_fork_resources points program call run n w view :
  execution program (linux points) call run -> startup call run n -> attached_root call w (at_state run n) ->
  mapping w = Some view -> no_children (acquired_resources (at_state run n)) /\ mapped_length view = SharedInit.shared_size.
Proof.
  intros Exec (a & d & e & base & setid & sem & Times & T & Led & A & D & E & AD & DE & Tail) At Map.
  assert (Range : setup_span run (S a) n).
  { intros i Time. destruct (Nat.lt_trichotomy i d) as [L|[->|G]].
    - eapply moves_setup; [exact AD|lia].
    - eexists. exact (conj D I).
    - destruct (Nat.lt_trichotomy i e) as [L|[->|H]].
      + eapply moves_setup; [exact DE|lia].
      + eexists. exact (conj E I).
      + eapply moves_setup; [exact Tail|lia]. }
  destruct (startup_frame points program call run a n base Exec Led A ltac:(lia) Range (attached_view _ _ _ At)) as (Empty & v & M & Len).
  rewrite (attached_host _ _ _ At),Map in M. injection M as <-. exact (conj Empty Len).
Qed.

Definition abort_context call conf records run n view le regs rb cfg flag eb eo sid actors tasks :=
  let b := shared_block view in let s := at_state run n in let phase := ConfigReadPrefix.AfterHeader conf records actors tasks in
  no_children (acquired_resources s) /\ mapped_length view = SharedInit.shared_size /\
  aliased_paths call = false /\ disk_output s = Some [] /\
  (exists fd, PTree.get _output_fd regs = Some (Vint fd) /\ output_handle s = Some (output_descriptor (root_pid call) fd) /\
    active_output s = Some (ProcessWritev.output_file (root_pid call) fd [])) /\
  allocations (libc s) = ConfigReadState.phase_ids phase /\
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) phase /\
  NoDup (map ConfigOwned.id_block (ConfigReadState.phase_ids phase)) /\
  (forall a, In a (ConfigReadState.phase_ids phase) -> ConfigOwned.id_block a <> b) /\
  main_layout le /\ PTree.get _run le = Some (rb,MainClose.t_run) /\ PTree.get _config le = Some (cfg,MainClose.t_config) /\
  PTree.get _all_reaped le = Some (flag,tbool) /\ failed_result regs /\ rb <> b /\ cfg <> b /\ flag <> b /\
  eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\ 4 <= Zlength actors <= 32 /\
  semaphore_set (host_of s) = Some (sid,Protocol.permits (Input.input_initial conf records)).

Definition abort_cells b le rb cfg flag eb eo sid conf actors tasks yes := cleanup_owned b eb eo
  (MainSharedInit.initialized_shared (Input.capacity conf) (ptr b) *
    failure_cells b le rb cfg flag sid yes conf actors tasks)%logic.
Definition empty_abort call conf records run :=
  exists n w view jm le regs rb cfg flag eb eo sid actors tasks children producers status te,
  let k := MainIpcReturn.children_cont outer le regs (shared_block view) (Input.capacity conf) sid in
  let ve := MainChildEntry.child_env children producers status in
  attached_root call w (at_state run n) /\ root_alone call (Vptr eb eo) (abort_request k ve te rb cfg children (m_dry jm)) w /\
  mapping w = Some view /\ import_shared (Some view) (m_dry jm) = Some (m_dry jm) /\
  abort_context call conf records run n view le regs rb cfg flag eb eo sid actors tasks /\
  children <> shared_block view /\ producers <> shared_block view /\ status <> shared_block view /\
  PTree.get _all_reaped te = Some (ptr flag) /\
  (spawn_stack children producers status conf * abort_cells (shared_block view) le rb cfg flag eb eo sid conf actors tasks false)%logic (m_phi jm).

Theorem first_denied_aborts points program call conf records run err :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> first_fork_taken points program call conf records run (ForkFailed err) ->
  empty_abort call conf records run.
Proof.
  intros Link Exec Fair (mapped & created & configured & j & after & ep & le & regs & fd & rb & cfg & flag & b & sid & view & w & jm & actors & tasks &
    children & producers & status & eb & eo & Start & _ & _ & _ & _ & _ & _ & At & Alone & Move & Next & Project & Map & Block & SetAt & _ & Sync &
    Rb & Cfg & C & S & Private & Unique & Bounds & Prefix & Fd & (Result & Layout & _) & _ & _ & Disk & Handle & Ids &
    (Writer & Distinct & Run & Config & Flag) & P & -> & Err & Align & _ & _ & _ & _ & _ & Reaped & Owned).
  subst b. set (b := shared_block view) in *.
  destruct (pre_fork_resources _ _ _ _ _ _ _ Exec Start At Map) as (Empty & Len).
  set (F := (spawn_stack children producers status conf * (MainSharedInit.initialized_shared (Input.capacity conf) (ptr b) *
    failure_cells b le rb cfg flag sid false conf actors tasks))%logic).
  assert (Ready : cleanup_owned b eb eo F (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. unfold first_fork_frame,children_resources,cleanup_owned,F,failure_cells. cancel. }
  destruct (first_denied_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ At Alone Move Next Project Map Sync Err Ready)
    as (mid & Only & M1 & Sem & _ & Import & Read & Frame & R1).
  set (k := MainIpcReturn.children_cont outer le regs b (Input.capacity conf) sid).
  set (te := first_test rb cfg flag conf (Zlength actors)).
  destruct (fair_fork_warning points program call run (Datatypes.S j) after view rb cfg eb eo k children producers status te mid (Int.repr err) F
    Link Exec Fair Next Only eq_refl eq_refl eq_refl M1 Import Err Read Align Frame)
    as (n & final & ready & _ & Root & Abort & M2 & Sem' & Import' & Kept & R2).
  exists n, final, view, ready, le, regs, rb, cfg, flag, eb, eo, sid, actors, tasks, children, producers, status, (fork_temps te Int.mone).
  refine (conj Root (conj Abort (conj M2 (conj Import' (conj _ (conj C (conj P (conj S (conj eq_refl _))))))))).
  - destruct (join_writer_frame _ _ _ (attached_writer_frame _ _ R1) R2) as (W & _ & D & _ & A & L & H & _).
    unfold abort_context. cbn zeta. rewrite L,D,A,H,W, (attached_host _ _ _ Root),Sem',Sem.
    refine (conj Empty (conj Len (conj Distinct (conj Disk (conj _ (conj Ids (conj Prefix (conj Unique (conj Private
      (conj Layout (conj Run (conj Config (conj Flag (conj Result (conj Rb (conj Cfg (conj Reaped (conj Err (conj Align (conj Bounds SetAt)))))))))))))))))))).
    exists fd. exact (conj Fd (conj Handle Writer)).
  - eapply WritevMemory.use_derives; [|exact Kept]. unfold abort_cells,cleanup_owned,F,b. cancel.
Qed.
