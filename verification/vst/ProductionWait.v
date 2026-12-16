From SemFlow Require Import ProductionRootSpan ProductionCommitSpan ProductionPrivateSteps.
From SemFlow Require Import ProductionRootActions.
From Coq Require Import Lia List PArith ZArith.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl MainChildLedger MainReapEntry ProcessCore ProcessSleep ProductionConcurrentFork
  ProductionControl ProductionExecution ProductionLedger ProductionRootKernel WaitOracle WaitStatus.
From SemFlow Require MainWait MmapGuard ProcessPrivateStore ProductionComposition ProductionDiagnostics
  ProductionProgress ProgramLink SharedProjection.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Select the requesting process, retaining both its archived memory and
   the synchronized memory actually inspected by the system call. *)
Theorem fair_root_kernel points program call run n ep b base c F :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  local_frame program (linux points) pid F -> F (at_state run n) ->
  at_control pid None ep b base c (at_state run n) ->
  (forall m, kernel_control (c m)) -> (forall m v mem, c m <> Returnstate v Kstop mem) ->
  (forall w bytes m fresh, PTree.get pid (processes w) = Some (process None ep (Running (c m))) ->
    mapping w = Some (shared_view b bytes) -> import_shared (Some (shared_view b bytes)) base = Some fresh ->
    import_shared (Some (shared_view b bytes)) m = Some fresh ->
    exists op next, schedule MmapGuard.linux_step (globalenv program) w pid op next) ->
  exists j op bytes m fresh,
    let s := at_state run j in let after := at_state run (S j) in let w := host_of s in
    (n <= j)%nat /\ not_selected run pid n j /\ can_replay s pid /\ F s /\ action_at run j = Some (KernelEvent (ProcessAction pid op)) /\
    ~ fault_event (KernelEvent (ProcessAction pid op)) /\
    PTree.get pid (processes w) = Some (process None ep (Running (c m))) /\ mapping w = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) base = Some fresh /\ import_shared (Some (shared_view b bytes)) m = Some fresh /\
    schedule MmapGuard.linux_step (globalenv program) w pid op (host_of after) /\
    PTree.get pid (pending_sleeps (runtime after)) = None /\ uses_shared_view after (Some pid) = true.
Proof.
  intros pid Linked Exec Fair Healthy Stable Inv At Control Active Enabled.
  set (phase := fun s => F s /\ at_control pid None ep b base c s).
  assert (Ready : forall s, phase s -> ~ returned call s /\ pid_enabled program (linux points) pid s).
  { intros s [_ (old & current & m & Found & Idle & Map & Size & Import)]. split.
    - intros (status & pr & mem & Present & _ & Return). unfold pid in Found.
      rewrite Found in Present. injection Present as <-. injection Return as Eq. exact (Active _ _ _ Eq).
    - destruct (SharedProjection.import_new_backing b old current base m Size Import) as (fresh & Direct & Refresh).
      unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
      destruct (Enabled _ _ _ _ Found Map Direct Refresh) as (op & next & Step).
      eapply attached_schedule_enabled; eassumption. }
  assert (Peers : forall s event s', phase s -> production_step program (linux points) s event s' ->
    event_process event <> Some pid -> phase s').
  { intros s event s' [Frame Here] Step Other. split.
    - eapply Stable; [exact Frame|exact Step|now left].
    - eapply at_control_peer; eassumption. }
  destruct (first_fair_selection _ _ _ _ _ _ phase Exec Fair (conj Inv At) Ready Peers)
    as (j & event & Later & Wait & [Frame (old & current & m & Found & Idle & Map & Size & Import)] & Action & Selected & Move).
  assert (Replay : can_replay (at_state run j) pid).
  { eapply (replay_kernel program pid None ep b base c); [exact Linked| |exact Enabled].
    exists old,current,m. exact (conj Found (conj Idle (conj Map (conj Size Import)))). }
  pose proof (execution_reaches_states _ _ _ _ Exec j) as Reach.
  set (s := at_state run j) in *.
  pose proof (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _ Reach)) as Launch.
  unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  assert (Attached : root_mapping_detached s = false).
  { unfold uses_shared_view, pid in Uses. rewrite Launch, Pos.eqb_refl in Uses. now destruct (root_mapping_detached s). }
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  destruct (selected_attached_kernel points program s pid _ (c m) event _ Linked Found eq_refl
    Idle Uses (Control m) Move Selected Clean) as (op & next & -> & Step & Project).
  destruct (SharedProjection.import_new_backing b old current base m Size Import) as (fresh & Direct & Refresh).
  exists j, op, current, m, fresh. cbn zeta.
  split; [exact Later|]. split; [exact Wait|]. refine (conj Replay (conj Frame (conj Action (conj Clean (conj Found (conj Map (conj Direct (conj Refresh _)))))))).
  rewrite Project. split; [|exact (conj Idle Uses)]. unfold projected_action, host_of.
  cbn [project_kernel runtime merge_runtime timed_process_host]. rewrite Attached. destruct next. exact Step.
Qed.

Local Notation waiting k te status := (at_waitpid_with_temps k te Int.mone (Vptr status Ptrofs.zero)).

Definition wait_effect children status eb eo fresh op (reply : MainWait.WaitResult) out :=
  (op = WaitFailed 4 /\ reply = None /\ Mem.store Mint32 fresh eb (Ptrofs.unsigned eo) (int_arg 4) = Some out) \/
  (exists child, In child children /\ op = Reaped child Int.zero /\ reply = Some (child, ExitedWith Int.zero) /\
    Mem.store Mint32 fresh status 0 (Vint Int.zero) = Some out).

Lemma wait_interrupt_enabled ge w pid eb eo k te status archived fresh b bytes :
  let p := process None (Vptr eb eo) (Running (waiting k te status archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some (shared_view b bytes) -> eb <> b ->
  import_shared (Some (shared_view b bytes)) archived = Some fresh ->
  Mem.valid_access fresh Mint32 eb (Ptrofs.unsigned eo) Writable ->
  exists next, schedule MmapGuard.linux_step ge w pid (WaitFailed 4) next.
Proof.
  intros p Found Map Private Import Access.
  destruct (Mem.valid_access_store _ _ _ _ (int_arg 4) Access) as (out & Store).
  eexists. eapply Scheduled with (p := p) (original := waiting k te status archived)
    (synchronized := fresh) (w' := w) (region := mapping w)
    (l := Running (Returnstate (int_arg (-1)) (wait_dispatch_cont k te) out)).
  - exact Found.
  - reflexivity.
  - now rewrite Map.
  - unfold at_waitpid_with_temps, wait_call. cbn [with_mem]. apply ReduceWaitFailure; [now left|exact Store].
  - cbn [reconcile state_mem]. rewrite Map. unfold export_shared. cbn [shared_block shared_bytes].
    rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Store) by (left; congruence).
    exact (shared_snapshot_round_trip _ _ _ Import).
Qed.

Definition remaining_after children (reply : MainWait.WaitResult) :=
  match reply with Some (child, _) => remove Pos.eq_dec child children | None => children end.

Theorem wait_schedule_effect ge w pid eb eo k te status archived fresh b bytes children op after :
  let p := process None (Vptr eb eo) (Running (waiting k te status archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some (shared_view b bytes) -> eb <> b -> status <> b ->
  import_shared (Some (shared_view b bytes)) archived = Some fresh -> registered_children w pid children ->
  Forall (fun child => Z.pos child <= Int.max_signed) children ->
  schedule MmapGuard.linux_step ge w pid op after -> ~ fault_event (KernelEvent (ProcessAction pid op)) ->
  exists reply out,
    wait_effect children status eb eo fresh op reply out /\
    registered_children after pid (remaining_after children reply) /\ mapping after = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) out = Some out /\
    PTree.get pid (processes after) = Some (process None (Vptr eb eo)
      (Running (Returnstate (Vint (MainWait.pid_of reply)) (wait_dispatch_cont k te) out))).
Proof.
  intros p Found Map Private Status Import Ledger Fits Step Clean.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  change (Running (waiting k te status archived) = Running original) in Live. injection Live as <-.
  change (import_shared (mapping w) archived = Some synchronized) in Imported.
  assert (synchronized = fresh) as -> by congruence.
  change (reduce MmapGuard.linux_step ge pid p w (waiting k te status fresh) op next reduced) in Reduce.
  assert (Finish : forall reply err out,
    wait_outcome w pid Int.mone Int.zero op reply err -> wait_effect children status eb eo fresh op reply out ->
    next = Running (Returnstate (Vint (MainWait.pid_of reply)) (wait_dispatch_cont k te) out) ->
    reduced = wait_host_after w reply -> import_shared (Some (shared_view b bytes)) out = Some out ->
    region = mapping reduced /\ registered_children (update_life reduced pid p next) pid (remaining_after children reply)).
  { intros reply err out Outcome Effect Returned Host Current. subst reduced next.
    split; [|eapply wait_removes_registered_child; eassumption].
    assert (View : mapping (wait_host_after w reply) = Some (shared_view b bytes)) by (destruct reply as [[? ?]|]; exact Map).
    cbn [reconcile state_mem] in Export. rewrite View in Export |- *.
    pose proof (shared_snapshot_round_trip _ _ _ Current). congruence. }
  inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  - assert (Zero : status0 = Int.zero) by (destruct (Int.eq_dec status0 Int.zero); [assumption|exfalso; exact (Clean n)]).
    subst status0. set (reply := Some (child, ExitedWith Int.zero)).
    assert (Member : In child children) by (apply Ledger; exists c; now split).
    assert (Outcome : wait_outcome w pid Int.mone Int.zero (Reaped child Int.zero) reply Int.zero).
    { apply (ObservedExit w pid Int.mone Int.zero child c Int.zero); try assumption.
      now apply Forall_forall with (x := child) in Fits. }
    assert (Effect : wait_effect children status eb eo fresh (Reaped child Int.zero) reply m').
    { right. exists child. refine (conj Member (conj eq_refl (conj eq_refl _))). assumption. }
    assert (Current : import_shared (Some (shared_view b bytes)) m' = Some m').
    { eapply ProcessPrivateStore.private_store_keeps_import with (chunk := Mint32) (ofs := 0) (v := Vint Int.zero);
        [exact Import|exact Status|assumption]. }
    destruct (Finish _ _ _ Outcome Effect eq_refl eq_refl Current) as (-> & New).
    exists reply, m'. refine (conj Effect (conj New (conj Map (conj Current _)))). apply PTree.gss.
  - rename reduced into w.
    assert (Interrupted : err = 4) by (destruct (Z.eq_dec err 4); [assumption|exfalso; exact (Clean n)]).
    subst err. assert (Effect : wait_effect children status eb eo fresh (WaitFailed 4) None m') by (left; now repeat split).
    assert (Current : import_shared (Some (shared_view b bytes)) m' = Some m').
    { eapply ProcessPrivateStore.private_store_keeps_import with (chunk := Mint32) (ofs := Ptrofs.unsigned eo) (v := int_arg 4);
        [exact Import|exact Private|assumption]. }
    destruct (Finish _ _ _ (ObservedInterrupt _ _ _ _) Effect eq_refl eq_refl Current) as (-> & New).
    exists None, m'. refine (conj Effect (conj New (conj Map (conj Current _)))). apply PTree.gss.
Qed.

Theorem fair_wait_attempt points program call run n eb eo b base k te status children :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  eb <> b -> status <> b -> Mem.valid_access base Mint32 eb (Ptrofs.unsigned eo) Writable ->
  Forall (fun child => Z.pos child <= Int.max_signed) children -> ledger pid children (at_state run n) ->
  at_control pid None ep b base (waiting k te status) (at_state run n) ->
  exists j op bytes fresh reply out,
    (n <= j)%nat /\ root_gap run pid status n (S j) /\ action_at run j = Some (KernelEvent (ProcessAction pid op)) /\
    import_shared (Some (shared_view b bytes)) base = Some fresh /\ wait_effect children status eb eo fresh op reply out /\
    ledger pid (remaining_after children reply) (at_state run (S j)) /\
    at_control pid None ep b out (Returnstate (Vint (MainWait.pid_of reply)) (wait_dispatch_cont k te)) (at_state run (S j)).
Proof.
  intros pid ep Linked Exec Fair Healthy Private Status Access Fits Ledger Start.
  assert (Enabled : forall w bytes m fresh, PTree.get pid (processes w) = Some (process None ep (Running (waiting k te status m))) ->
    mapping w = Some (shared_view b bytes) -> import_shared (Some (shared_view b bytes)) base = Some fresh ->
    import_shared (Some (shared_view b bytes)) m = Some fresh ->
    exists op next, schedule MmapGuard.linux_step (globalenv program) w pid op next).
  { intros w bytes m fresh Found Map Direct Refresh. exists (WaitFailed 4).
    exact (wait_interrupt_enabled _ _ _ _ _ _ _ _ _ _ _ _ Found Map Private Refresh
      (Mem.storebytes_valid_access_1 _ _ _ _ _ Direct _ _ _ _ Access)). }
  destruct (fair_root_kernel _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Healthy (ledger_local_frame _ _ _ _) Ledger Start
    ltac:(intro; do 4 right; now left) ltac:(intros; discriminate) Enabled)
    as (j & op & bytes & archived & fresh & Later & Wait & Replay & Inv & Action & Clean & Found & Map & Direct & Refresh & Step & Idle & Uses).
  destruct (wait_schedule_effect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Found Map Private Status Refresh Inv Fits Step Clean)
    as (reply & out & Effect & New & Region & Current & At).
  exists j, op, bytes, fresh, reply, out. split; [exact Later|]. split.
  { split.
    - eapply quiet_selected; [exact Wait|exact Action|]. intros batch Eq.
    destruct Effect as [(-> & _)|(child & _ & -> & _)]; discriminate Eq.
    - intros i e Range Act Self. destruct (Nat.eq_dec i j) as [->|Other];
        [|exfalso; exact (Wait i e ltac:(lia) Act Self)].
      rewrite Action in Act. injection Act as <-.
      destruct Effect as [(-> & _)|(child & _ & -> & _)]; [exact Replay|split; [exact Replay|]].
      intros p st AtPid Live. unfold current_process, pid in AtPid. rewrite Found in AtPid.
      injection AtPid as <-. injection Live as <-. do 5 eexists. reflexivity. }
  refine (conj Action (conj Direct (conj Effect (conj New _)))).
  exists bytes, bytes, out. refine (conj At (conj Idle (conj _ (conj eq_refl Current)))).
  unfold visible_mapping, pid. now rewrite Uses.
Qed.
