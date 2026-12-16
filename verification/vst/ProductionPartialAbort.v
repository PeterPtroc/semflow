From Coq Require Import Lia List Strings.String ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep MainClight MainForkEntry MainForkReturn MainAbortCall
  ProductionControl ProductionExecution ProductionRootSpan ProductionActionSpan ProductionParent ProductionLedger
  ProductionSpawn ProductionStartupFrame ProductionPartialDenied ProductionConcurrentReport ProductionTraceStorage ProductionMainLiterals.
From SemFlow Require ProductionMainStack MainChildEntry MainSpawnLoop ConfigActors ConfigWords ProductionDiagnostics ProgramLink WorkerSpawnResources WritevMemory.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation pid_table := MainSpawnLoop.spawned_pid_table.

Definition partial_cells k rb cfg reaped b children producers status eb eo sid conf actors tasks ids :=
  spawn_frame children (pid_table ids) cfg (Zlength actors)
    (spawn_private rb cfg b sid conf actors tasks producers status eb eo *
     caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic.

Definition partial_abort points program call run k rb cfg reaped b children producers status eb eo sid conf actors tasks ids n :=
  let pid := root_pid call in let ep := Vptr eb eo in let ve := MainChildEntry.child_env children producers status in
  let P := partial_cells k rb cfg reaped b children producers status eb eo sid conf actors tasks ids in
  exists te j err t i u ready,
    spawn_registers te rb cfg reaped (Zlength ids) /\ (n <= j < t)%nat /\ (t <= i < u)%nat /\
    not_selected run pid n j /\ action_at run j = Some (KernelEvent (ProcessAction pid (ForkFailed err))) /\
    can_replay (at_state run j) pid /\ local_actions run pid (S j) t /\ not_selected run pid t i /\
    action_at run i = Some (ExternalEvent pid ExternalOK) /\
    (forall h, (t <= h <= i)%nat -> pid_enabled program (linux points) pid (at_state run h)) /\
    local_actions run pid (S i) u /\ ledger pid ids (at_state run u) /\
    at_control pid None ep b (m_dry ready) (abort_request k ve (fork_temps te Int.mone) rb cfg children) (at_state run u) /\
    Mem.valid_block (m_dry ready) b /\ private_to b P /\ (P * (TT : mpred))%logic (m_phi ready).

Theorem partial_denied_aborts points program call run k rb cfg reaped b children producers status eb eo sid conf actors tasks ids n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> call_cont k = k ->
  children <> b -> cfg <> b -> eb <> b -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  private_to b (spawn_private rb cfg b sid conf actors tasks producers status eb eo *
    caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic ->
  denied_iteration points program call run (Kseq reap_tail k) rb cfg reaped b children producers status eb eo sid conf actors tasks ids n ->
  partial_abort points program call run k rb cfg reaped b children producers status eb eo sid conf actors tasks ids n.
Proof.
  intros Link Exec Fair Tail Table Cfg Err Align Outside (te & jm & Regs & Valid & Owned & Denied).
  set (P := partial_cells k rb cfg reaped b children producers status eb eo sid conf actors tasks ids).
  assert (Private : private_to b P).
  { intro bytes. unfold P, partial_cells, spawn_frame, table_frame. apply WorkerSpawnResources.sepcon_private.
    - apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Table.
    - apply WorkerSpawnResources.sepcon_private; [|apply Outside]. apply WorkerSpawnResources.actor_field_private.
      intros view [= <-]. exact Cfg. }
  assert (Shape : exists R, P = (errno_bytes eb eo * R)%logic).
  { exists (spawn_frame children (pid_table ids) cfg (Zlength actors)
      ((parent_payload rb cfg b sid conf actors tasks producers (initial_counts conf) * MainChildEntry.child_status_uninit status) *
        caller_reserve k b (Vptr eb eo) reaped cfg conf actors tasks)%logic).
    unfold P,partial_cells,spawn_frame,table_frame,spawn_private. apply VST.msl.seplog.pred_ext; cancel. }
  destruct Shape as (R & Shape).
  destruct (partial_denied_reply _ _ _ _ _ _ _ _ _ _ _ _ _ P R Denied Err Valid Private Owned Shape)
    as (j & err & after & Time & Wait & Event & Replay & Inv & At & _ & Load & Block & Keep).
  assert (Listed : In (___stringlit_12,ConfigWords.bytes "fork"%string) main_texts) by (do 8 right; left; reflexivity).
  assert (Image : forall mem, (P * (TT : mpred))%logic (m_phi mem) -> trace_image program (Vptr eb eo) (m_dry mem)).
  { intros mem Own. eapply (storage_image program _ mem (TT : mpred) Link).
    eapply WritevMemory.use_derives; [|exact Own].
    apply VST.msl.seplog.derives_trans with (reserved_trace b (Vptr eb eo) * TT)%logic.
    - unfold P,partial_cells,spawn_frame,table_frame,caller_reserve. rewrite <- ProductionMainStack.room at 2.
      cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
    - apply VST.msl.seplog.sepcon_derives; [apply VST.msl.seplog.andp_left2|]; apply VST.msl.seplog.derives_refl. }
  pose proof (proj1 (main_literal _ _ _ _ _ Link (Image after Keep) Listed)) as Symbol.
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair (ledger_local_frame _ _ _ _) Inv
    (fork_warning_path _ (Kseq reap_tail k) children producers status te Link Symbol) At)
    as (t & Later & Before & Ledger & Here).
  destruct (fair_concurrent_perror _ _ _ _ _ _ _ _ _ _ _ _ "fork"%string _ P R Exec Fair Err Align Block Private Keep Shape
    (fun mem Own => proj1 (proj2 (main_literal _ _ _ _ _ Link (Image mem Own) Listed))) Load Ledger Here)
    as (i & ready & Le & Pause & Report & Enabled & New & Replied & Safe & Preserved).
  destruct (deadline_local_control_path _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair (ledger_local_frame _ _ _ _) New
    (fork_warning_abort _ k children producers status te rb cfg Link Tail (proj1 Regs) (proj1 (proj2 Regs))) Replied)
    as (u & End & After & Final & Called).
  exists te,j,err,t,i,u,ready. split; [exact Regs|]. split; [lia|]. split; [lia|].
  exact (conj Wait (conj Event (conj Replay (conj Before (conj Pause (conj Report (conj Enabled (conj After
    (conj Final (conj Called (conj Safe (conj Private Preserved)))))))))))).
Qed.
