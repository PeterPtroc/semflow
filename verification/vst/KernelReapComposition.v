From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem juicy_extspec.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainChildLedger MainReapReport MainReapStart MainReapTable
  ProcessCore ProcessSleep ProcessWritev WaitOracle WaitStatus.
From SemFlow Require ConfigActors KernelCalls KernelOracle MainChildEntry MainReapSearch
  MainWait ProcessLinuxFile ProgramLink WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope logic.

(* The PID-table store preserves slot zero, so the same wait reply can
   update the joint history all the way to the linked trace_event site. *)
Theorem parent_reaps_to_trace_with_kernel_history program w pid p k children producers status cfg run te remaining slots
    archived jm view now sleeps out old err waits semops F child raw after :
  let count := Zlength slots in
  let ve := MainChildEntry.child_env children producers status in
  let dst := Vptr status Ptrofs.zero in
  let table := MainChildEntry.pid_table children (pid_cells slots) in
  let actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_first_waitpid k ve te remaining status archived) ->
  mapping w = Some view -> import_shared (Some view) archived = Some (m_dry jm) ->
  normal_zombies w -> registered_children w pid (outstanding slots) ->
  count <= 32 -> NoDup (outstanding slots) ->
  Forall (fun op => forall x, op = Some x -> Z.pos x <= Int.max_signed) slots ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> te ! _run = Some (Vptr run Ptrofs.zero) ->
  children <> shared_block view ->
  private_wait_cell (mapping w) dst -> private_wait_cell (mapping w) (errno_cell p) ->
  KernelOracle.oracle_at jm (KernelCalls.kernel_history waits semops) ->
  app_pred (has_ext (KernelCalls.kernel_history waits semops) *
    (table * (actors * wait_cells dst old (errno_cell p) err F)))%logic (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid (Reaped child raw))) after ->
  exists code i final temps,
    let next := at_reap_trace (MainReapSearch.after_wait_cont k) ve temps (m_dry final) run cfg i child raw (ExitedWith code) in
    let latest := update_life (after_reap w child) pid p (Running next) in
    let pending := upd_Znth i slots None in
    let history' := KernelCalls.kernel_history (KernelCalls.wait_attempt Int.mone (Some (child, ExitedWith code)) err :: waits) semops in
    raw = wait_word (ExitedWith code) /\ 0 <= i < count /\ Znth i slots = Some child /\
    ProcessLinuxFile.linux_file_c_steps pid after (file_host (timed_host latest now sleeps) out) /\
    registered_children latest pid (outstanding pending) /\
    import_shared (Some view) (m_dry final) = Some (m_dry final) /\ KernelOracle.oracle_at final history' /\
    app_pred (has_ext history' * (MainChildEntry.pid_table children (pid_cells pending) *
      (actors * wait_cells dst (Vint raw) (errno_cell p) err F)))%logic (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Present At Map Import Normal Registry Count Unique Bounds Config Run Private
    StatusPrivate ErrnoPrivate Oracle Own Step.
  set (dst := Vptr status Ptrofs.zero) in *.
  set (table := MainChildEntry.pid_table children (pid_cells slots)) in *.
  set (actors := ConfigActors.actor_count (Zlength slots) (Vptr cfg Ptrofs.zero)) in *.
  destruct (KernelOracle.switch_history jm _ (KernelCalls.wait_only waits) _ Oracle Own)
    as (active & Dry & Active & Frame).
  assert (Imported : import_shared (Some view) archived = Some (m_dry active)) by now rewrite Dry.
  assert (WaitOwn : app_pred (wait_resources dst old (errno_cell p) err waits (table * (actors * F))) (m_phi active)).
  { eapply WritevMemory.use_derives; [|exact Frame]. unfold wait_resources, wait_cells, MainWait.wait_history. cancel. }
  destruct (parent_reaps_and_calls_trace program w pid p k children producers status cfg run te remaining slots
    archived active view now sleeps out old err waits F child raw after Linked Idle Present At Map Imported Normal
    Registry Count Unique Bounds Config Run Private StatusPrivate ErrnoPrivate Active WaitOwn Step)
    as (code & i & reported & temps & Raw & Range & Entry & Path & Registry' & Current & History & Resources).
  set (waits' := KernelCalls.wait_attempt Int.mone (Some (child, ExitedWith code)) err :: waits).
  change (wait_oracle_at reported waits') in History.
  change (app_pred (MainChildEntry.pid_table children (pid_cells (upd_Znth i slots None)) *
    (actors * wait_resources dst (Vint raw) (errno_cell p) err waits' F)) (m_phi reported)) in Resources.
  set (Keep := (MainChildEntry.pid_table children (pid_cells (upd_Znth i slots None)) *
    (actors * wait_cells dst (Vint raw) (errno_cell p) err F))%logic).
  assert (KeepOwn : app_pred (has_ext (KernelCalls.wait_only waits') * Keep)%logic (m_phi reported)).
  { eapply WritevMemory.use_derives; [|exact Resources]. unfold Keep, wait_resources, wait_cells, MainWait.wait_history. cancel. }
  destruct (KernelOracle.switch_history reported _ (KernelCalls.kernel_history waits' semops) Keep History KeepOwn)
    as (final & Dry' & Final & Post).
  exists code, i, final, temps. cbn zeta. fold waits' actors. rewrite Dry'.
  exact (conj Raw (conj Range (conj Entry (conj Path (conj Registry' (conj Current (conj Final Post))))))).
Qed.
