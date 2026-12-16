From Coq Require Import Lia Relation_Operators Operators_Properties.
From VST.floyd Require Import proofauto.
From VST.msl Require Import predicates_hered.
From VST.veric Require Import juicy_mem.
From compcert Require Import Events Maps.
From SemFlow Require Import MainClight MainWait MainReapEntry MainReapStart MainReapReturn MainReapTable
  MainReapSearch MainChildLedger ProcessCore ProcessSleep ProcessWritev WaitOracle WaitStatus.
From SemFlow Require ConfigActors MainChildEntry MainForkEntry ProcessLinuxFile ProgramLink WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Open Scope logic.

Local Definition at_parent_reply k ve te remaining m child :=
  Returnstate (pid_result child) (MainReapStart.reap_caller_cont k ve te remaining) m.

(* Tie the PID recorded in the parent's private table to the zombie that
   the same waitpid step removed from the scheduler, then clear that slot.
   The remaining slots stand for exactly the still-owned child PIDs. *)
Theorem parent_reaps_and_clears_pid program w pid p k children producers status cfg te remaining slots
    archived jm view now sleeps out old err h F child raw after :
  let count := Zlength slots in
  let ve := MainChildEntry.child_env children producers status in
  let dst := Vptr status Ptrofs.zero in
  let table := MainChildEntry.pid_table children (pid_cells slots) in
  let actor_count := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero) in
  ProgramLink.linked = Some program -> PTree.get pid sleeps = None ->
  PTree.get pid (processes w) = Some p ->
  life p = Running (at_first_waitpid k ve te remaining status archived) ->
  mapping w = Some view -> import_shared (Some view) archived = Some (m_dry jm) ->
  normal_zombies w -> registered_children w pid (outstanding slots) ->
  count <= 32 -> NoDup (outstanding slots) ->
  Forall (fun op => forall x, op = Some x -> Z.pos x <= Int.max_signed) slots ->
  te ! _config = Some (Vptr cfg Ptrofs.zero) -> children <> shared_block view ->
  private_wait_cell (mapping w) dst -> private_wait_cell (mapping w) (errno_cell p) ->
  wait_oracle_at jm h -> app_pred (wait_resources dst old (errno_cell p) err h (table * (actor_count * F))) (m_phi jm) ->
  ProcessLinuxFile.linux_file_step (file_host (timed_host w now sleeps) out)
    (FileTimedEvent (ProcessAction pid (Reaped child raw))) after ->
  exists code i final temps,
    let next := cleared_entry (MainReapSearch.after_wait_cont k) ve temps (m_dry final) in
    let latest := update_life (after_reap w child) pid p (Running next) in
    let pending := upd_Znth i slots None in
    let hist := wait_attempt Int.mone (Some (child, ExitedWith code)) err :: h in
    raw = wait_word (ExitedWith code) /\ 0 <= i < count /\ Znth i slots = Some child /\
    ProcessLinuxFile.linux_file_c_steps pid after (file_host (timed_host latest now sleeps) out) /\
    registered_children latest pid (outstanding pending) /\
    temps ! _index = Some (MainForkEntry.counter i) /\ temps ! _pid__1 = Some (pid_result child) /\
    temps ! _remaining = Some (MainForkEntry.counter remaining) /\
    preserved_temps reap_lookup_changes te temps /\ import_shared (Some view) (m_dry final) = Some (m_dry final) /\
    wait_oracle_at final hist /\
    app_pred (MainChildEntry.pid_table children (pid_cells pending) *
      (actor_count * wait_resources dst (Vint raw) (errno_cell p) err hist F)) (m_phi final).
Proof.
  cbn zeta. intros Linked Idle Present At Mapped Import Normal Registry Count Unique Bounds Config TablePrivate
    StatusPrivate ErrnoPrivate Oracle Own Step.
  set (ve := MainChildEntry.child_env children producers status) in *.
  set (dst := Vptr status Ptrofs.zero) in *.
  set (count := Zlength slots) in *.
  set (table := MainChildEntry.pid_table children (pid_cells slots)) in *.
  set (actors := ConfigActors.actor_count count (Vptr cfg Ptrofs.zero)) in *.
  assert (Fits : wait_pids_fit w pid).
  { eapply registered_children_fit; [exact Registry |]. apply Forall_forall.
    intros x Member. apply outstanding_iff in Member. rewrite Forall_forall in Bounds.
    exact (Bounds (Some x) Member x eq_refl). }
  set (caller := MainReapStart.reap_caller_cont k ve te remaining).
  set (wait_te := MainReapEntry.wait_temps Int.mone dst).
  assert (IsCaller : is_call_cont caller) by (unfold caller, MainReapStart.reap_caller_cont; exact I).
  change (life p = Running (at_waitpid_with_temps caller wait_te Int.mone dst archived)) in At.
  assert (Wanted : wait_te ! _expected = Some (Vint Int.mone)).
  { unfold wait_te, MainReapEntry.wait_temps. rewrite PTree.gso by discriminate. apply PTree.gss. }
  assert (Status : wait_te ! _status = Some dst) by (unfold wait_te, MainReapEntry.wait_temps; apply PTree.gss).
  rewrite <- Mapped in Import.
  destruct (linked_reap_attempt program w now sleeps out pid p caller wait_te Int.mone dst archived jm old err h
    (table * (actors * F)) (Reaped child raw) after Linked Idle IsCaller Present At
    Wanted Status Import Normal Fits StatusPrivate ErrnoPrivate Oracle Own Step)
    as (reply & e & waited & next & Outcome & Good & Returned & Route & Current & History & Cells).
  assert (Observed : exists code, reply = Some (child, ExitedWith code) /\ e = err /\
    raw = wait_word (ExitedWith code) /\ In child (outstanding slots)).
  { inversion Outcome as [observed proc code NotSelf Found Parent Target Zombie Valid | |]; subst.
    exists code. split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    apply (proj1 (Registry child)). exists proc. exact (conj Found Parent). }
  destruct Observed as (code & -> & -> & -> & Member).
  cbn [after_reap_route reap_retry pid_of] in Route. subst next.
  set (raw := wait_word (ExitedWith code)) in *.
  set (history := wait_attempt Int.mone (Some (child, ExitedWith code)) err :: h) in *.
  set (reply_state := at_parent_reply k ve te remaining (m_dry waited) child) in *.
  set (base := after_reap w child) in *.
  set (reply_host := update_life base pid p (Running reply_state)) in *.
  set (reaper := process (parent_pid p) (errno_cell p) (Running reply_state)) in *.
  rewrite Mapped in Current.
  assert (Framed : app_pred (table * (actors * wait_resources dst (Vint raw) (errno_cell p) err history F))
    (m_phi waited)).
  { eapply WritevMemory.use_derives; [|exact Cells]. unfold wait_resources, wait_cells. cancel. }
  assert (Map : mapping reply_host = Some view) by exact Mapped.
  destruct (run_children_clears_reaped_pid program reply_host pid reaper k children producers status cfg te remaining slots
    waited view now sleeps out child (ExitedWith code) err _ Linked Idle (PTree.gss _ _ _) eq_refl Good
    Count Unique Bounds Member Config Map TablePrivate Current Framed)
    as (index & final & temps & Range & Entry & Cleared & Index & Pid & Remaining & Kept & Pending & Synced & Ghost & Resource).
  set (next := cleared_entry (MainReapSearch.after_wait_cont k) ve temps (m_dry final)) in *.
  assert (Latest : update_life reply_host pid reaper (Running next) = update_life base pid p (Running next)).
  { unfold reply_host, reaper, update_life, replace_processes. cbn. now rewrite PTree.set2. }
  change (ProcessLinuxFile.linux_file_c_steps pid (file_host (timed_host reply_host now sleeps) out)
    (file_host (timed_host (update_life reply_host pid reaper (Running next)) now sleeps) out)) in Cleared.
  rewrite Latest in Cleared.
  exists code, index, final, temps. cbn zeta. split; [reflexivity |]. split; [exact Range |]. split; [exact Entry |]. split.
  - apply clos_rt_rt1n. eapply Relation_Operators.rt_trans;
      [exact (clos_rt1n_rt _ _ _ _ Returned) | exact (clos_rt1n_rt _ _ _ _ Cleared)].
  - split.
    + rewrite Pending. exact (wait_removes_registered_child w pid p _ err _ _ _ (Running next) Present Registry Outcome).
    + assert (LatestHistory : wait_oracle_at final history) by (unfold wait_oracle_at; now rewrite Ghost).
      exact (conj Index (conj Pid (conj Remaining (conj Kept (conj Synced (conj LatestHistory Resource)))))).
Qed.
