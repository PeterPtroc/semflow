From SemFlow Require Import ProductionRootSpan ProductionActionSpan.
From Coq Require Import Lia List PArith Strings.String ZArith.
From compcert Require Import AST Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import MainForkEntry MainForkSchedule ProcessCore ProcessSleep ProductionControl
  ProductionExecution ProductionFirstFork ProductionLedger ProductionRootKernel.
From SemFlow Require MmapGuard ProcessLinuxFile ProcessWritev ProductionComposition ProductionDiagnostics
  ProductionProgress ProductionRuntimeInvariant ProgramLink SharedProjection.

Import ListNotations.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition projected_action ext s pid op w := project_kernel ext s (ProcessAction pid op)
  (timed_host w (monotonic_now (runtime s)) (pending_sleeps (runtime s))).

Lemma attached_schedule_enabled program ext s pid action next :
  ProgramLink.linked = Some program -> uses_shared_view s (Some pid) = true ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  schedule MmapGuard.linux_step (globalenv program) (host_of s) pid action next ->
  pid_enabled program ext pid s.
Proof.
  intros Linked Visible Idle Step. exists (KernelEvent (ProcessAction pid action)), (projected_action ext s pid action next).
  split; [reflexivity|]. unfold projected_action. apply ProductionKernel. unfold runtime_for, host_of in *. cbn [timed_actor].
  rewrite Visible. destruct (runtime s). apply ScheduleOrdinary; [exact Idle|exists program; now split].
Qed.

Local Lemma refreshed_control st m : kernel_control (with_mem st m) = kernel_control st.
Proof. destruct st; reflexivity. Qed.

Theorem kernel_unless_killed points program s pid p st event after :
  ProgramLink.linked = Some program -> current_process s pid = Some p -> life p = Running st ->
  PTree.get pid (pending_sleeps (runtime s)) = None -> uses_shared_view s (Some pid) = true ->
  kernel_control st -> production_step program (linux points) s event after -> event_process event = Some pid ->
  event <> SigkillDelivered pid -> exists op next, event = KernelEvent (ProcessAction pid op) /\
    schedule MmapGuard.linux_step (globalenv program) (host_of s) pid op next /\
    after = projected_action (linux points) s pid op next.
Proof.
  intros Linked Found Live Idle Visible Control Step Selected Healthy.
  destruct Step as [s op next Timed | s file next file' result Open Write |
    s after who reply pr ef args ret cc operands k m Present At Free Clock External |
    s who pr source Signal Other Present Parent At].
  - change (timed_actor op = Some pid) in Selected. rewrite Selected in Timed.
    unfold runtime_for in Timed. rewrite Visible in Timed.
    unfold current_process, host_of in Found. unfold projected_action, host_of.
    remember (runtime s) as rt eqn:Runtime in *.
    destruct Timed as [w now sleeps future Advance | w now sleeps kind who w' Free Move |
      w now sleeps who pr src synced req Free Present At Import Enter |
      w now sleeps who pr src synced req wake out view Waiting Present At Import Wake Export];
      try discriminate Selected; injection Selected as ->.
    + destruct Move as (linked & Link & Move). assert (linked = program) as -> by congruence.
      exists kind, w'. exact (conj eq_refl (conj Move eq_refl)).
    + cbn [timed_process_host] in Found. assert (pr = p) as -> by congruence.
      assert (src = st) as -> by congruence. rewrite <- (refreshed_control _ synced) in Control.
      destruct Enter; simpl in Control; intuition discriminate.
    + cbn [pending_sleeps] in Idle. congruence.
  - cbn [event_process] in Selected. injection Selected as Owner. rewrite Owner in Write.
    unfold runtime_for in Write. rewrite Visible in Write. unfold current_process, host_of in Found.
    inversion Write as [|w now sleeps out pr src synced answer dest bytes region Free Present At Import Call Export]; subst.
    match goal with Eq : timed_host _ _ _ = runtime s |- _ => rewrite <- Eq in Found end.
    cbn [timed_process_host] in Found. assert (pr = p) as -> by congruence.
    assert (src = st) as -> by congruence. rewrite <- (refreshed_control _ synced) in Control.
    destruct Call; simpl in Control; intuition discriminate.
  - cbn [event_process] in Selected. injection Selected as ->. exfalso.
    eapply linux_external_excludes_kernel_control; [|exact External]. intros proc source Here Run.
    assert (proc = p) as -> by congruence. now replace source with st by congruence.
  - exfalso. apply Healthy. cbn [event_process] in Selected. congruence.
Qed.

Theorem selected_attached_kernel points program s pid p st event after :
  ProgramLink.linked = Some program -> current_process s pid = Some p -> life p = Running st ->
  PTree.get pid (pending_sleeps (runtime s)) = None -> uses_shared_view s (Some pid) = true ->
  kernel_control st -> production_step program (linux points) s event after -> event_process event = Some pid ->
  ~ fault_event event -> exists op next, event = KernelEvent (ProcessAction pid op) /\
    schedule MmapGuard.linux_step (globalenv program) (host_of s) pid op next /\
    after = projected_action (linux points) s pid op next.
Proof.
  intros Linked Found Live Idle Visible Control Step Selected Clean. eapply kernel_unless_killed; try eassumption.
  intro Killed. subst event. exact (Clean I).
Qed.

(* A legal failure witnesses enabledness even if the PID namespace is full.
   Only the actual step, selected below, is subject to fault freedom. *)
Lemma fork_failure_enabled ge w pid eb eo k ve te archived snapshot b bytes :
  let p := process None (Vptr eb eo) (Running (fork_callstate k ve te archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some (shared_view b bytes) -> eb <> b ->
  import_shared (Some (shared_view b bytes)) archived = Some snapshot ->
  Mem.valid_access snapshot Mint32 eb (Ptrofs.unsigned eo) Writable ->
  exists next, schedule MmapGuard.linux_step ge w pid (ForkFailed 11) next.
Proof.
  intros p Found Map Private Import Access.
  destruct (Mem.valid_access_store _ _ _ _ (int_arg 11) Access) as (out & Store).
  eexists. eapply Scheduled with (p := p) (original := fork_callstate k ve te archived)
    (synchronized := snapshot) (w' := w) (region := mapping w)
    (l := Running (Returnstate (int_arg (-1)) (fork_cont k ve te) out)).
  - exact Found.
  - reflexivity.
  - now rewrite Map.
  - unfold fork_callstate, fork_external. cbn [with_mem]. apply ReduceForkFailure; [now left|exact Store].
  - cbn [reconcile state_mem]. rewrite Map. unfold export_shared. cbn [shared_block shared_bytes].
    rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Store) by (left; congruence).
    exact (shared_snapshot_round_trip _ _ _ Import).
Qed.

Lemma replay_kernel program pid parent ep b base c s :
  ProgramLink.linked = Some program -> at_control pid parent ep b base c s ->
  (forall w bytes m fresh, PTree.get pid (processes w) = Some (process parent ep (Running (c m))) ->
    mapping w = Some (shared_view b bytes) -> import_shared (Some (shared_view b bytes)) base = Some fresh ->
    import_shared (Some (shared_view b bytes)) m = Some fresh ->
    exists op next, schedule MmapGuard.linux_step (globalenv program) w pid op next) ->
  can_replay s pid.
Proof.
  intros Linked Start Enabled prog ext before Link Context. assert (prog = program) as -> by congruence.
  destruct (ProductionCFrame.replay_control _ _ _ _ _ _ _ _ Start Context) as (old & bytes & m & Found & Idle & Map & Size & Import).
  unfold visible_mapping in Map. destruct (uses_shared_view before (Some pid)) eqn:Uses; [|discriminate Map].
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (Enabled _ _ _ _ Found Map Direct Refresh) as (op & next & Step).
  exact (attached_schedule_enabled _ _ _ _ _ _ Linked Uses Idle Step).
Qed.

Definition concurrent_denial points program call run n eb eo b base k ve te children :=
  let pid := root_pid call in
  exists j err next, (n <= j)%nat /\ not_selected run pid n j /\
    action_at run j = Some (KernelEvent (ProcessAction pid (ForkFailed err))) /\
    can_replay (at_state run j) pid /\ ledger pid children (at_state run j) /\
    at_control pid None (Vptr eb eo) b base (fork_callstate k ve te) (at_state run j) /\
    root_mapping_detached (at_state run j) = false /\
    schedule MmapGuard.linux_step (globalenv program) (host_of (at_state run j)) pid (ForkFailed err) next /\
    at_state run (S j) = projected_action (linux points) (at_state run j) pid (ForkFailed err) next.

Theorem concurrent_fork_choice points program call run n eb eo b base k ve te children :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  eb <> b -> Mem.valid_access base Mint32 eb (Ptrofs.unsigned eo) Writable ->
  ledger pid children (at_state run n) ->
  at_control pid None ep b base (fork_callstate k ve te) (at_state run n) ->
  concurrent_denial points program call run n eb eo b base k ve te children \/
  exists j child, (n <= j)%nat /\ not_selected run pid n j /\ action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) /\
    can_replay (at_state run j) pid /\ child <> pid /\ Z.pos child <= Int.max_signed /\ ~ In child children /\
    ledger pid (children ++ [child]) (at_state run (S j)) /\
    at_control pid None ep b base (Returnstate (pid_result child) (fork_cont k ve te)) (at_state run (S j)) /\
    at_control child (Some pid) ep b base (Returnstate (Vint Int.zero) (fork_cont k ve te)) (at_state run (S j)).
Proof.
  intros pid ep Linked Exec Fair Private Access Inv At.
  set (phase := fun s => ledger pid children s /\ at_control pid None ep b base (fork_callstate k ve te) s).
  assert (Active : forall s, phase s -> ~ returned call s /\ pid_enabled program (linux points) pid s).
  { intros s [_ (old & current & m & Found & Idle & Map & Size & Import)]. split.
    - intros (status & pr & mem & Present & _ & Return). unfold pid in Found.
      rewrite Found in Present. injection Present as <-. discriminate Return.
    - destruct (SharedProjection.import_new_backing b old current base m Size Import) as (fresh & Direct & Refresh).
      unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
      destruct (fork_failure_enabled (globalenv program) (host_of s) pid eb eo k ve te m fresh b current
        Found Map Private Refresh (Mem.storebytes_valid_access_1 _ _ _ _ _ Direct _ _ _ _ Access)) as (next & Move).
      eapply attached_schedule_enabled; eassumption. }
  assert (Peers : forall s event s', phase s -> production_step program (linux points) s event s' ->
    event_process event <> Some pid -> phase s').
  { intros s event s' [Frame Here] Step Other. split.
    - eapply ledger_local_frame; [exact Frame|exact Step|now left].
    - eapply at_control_peer; eassumption. }
  destruct (first_fair_selection _ _ _ _ _ _ phase Exec Fair (conj Inv At) Active Peers)
    as (j & event & Later & Wait & [Ledger (old & current & m & Found & Idle & Map & Size & Import)] & Action & Selected & Move).
  assert (Here : at_control pid None ep b base (fork_callstate k ve te) (at_state run j)).
  { exists old,current,m. exact (conj Found (conj Idle (conj Map (conj Size Import)))). }
  assert (Replay : can_replay (at_state run j) pid).
  { eapply (replay_kernel program pid None ep b base (fork_callstate k ve te)); [exact Linked| |].
    - exists old, current, m. exact (conj Found (conj Idle (conj Map (conj Size Import)))).
    - intros w bytes a fresh Proc Back Direct Refresh. exists (ForkFailed 11).
      exact (fork_failure_enabled _ _ _ _ _ _ _ _ _ _ _ _ Proc Back Private Refresh
        (Mem.storebytes_valid_access_1 _ _ _ _ _ Direct _ _ _ _ Access)). }
  pose proof (execution_reaches_states _ _ _ _ Exec j) as Reach.
  set (s := at_state run j) in *.
  pose proof (proj1 (ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _ Reach)) as Launch.
  unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  assert (Attached : root_mapping_detached s = false).
  { unfold uses_shared_view, pid in Uses. rewrite Launch, Pos.eqb_refl in Uses. now destruct (root_mapping_detached s). }
  assert (Clean : event <> SigkillDelivered pid) by (intro Bad; subst event; exact (linux_root_immune _ _ _ _ Exec j Action)).
  set (p := process None ep (Running (fork_callstate k ve te m))) in *.
  destruct (kernel_unless_killed points program s pid p (fork_callstate k ve te m) event _ Linked Found eq_refl
    Idle Uses (or_introl eq_refl) Move Selected Clean) as (op & next & -> & Step & Project).
  destruct (SharedProjection.import_new_backing b old current base m Size Import) as (fresh & Direct & Refresh).
  pose proof Step as Actual.
  destruct (fork_schedule_outcomes program _ pid p k ve te m fresh _ _ _ Found eq_refl Map Refresh Step)
    as [(err & ->)|(child & -> & Fresh & Bound & ->)].
  { left. exists j,err,next. refine (conj Later (conj Wait (conj Action (conj Replay (conj Ledger (conj _
      (conj Attached (conj Actual Project)))))))).
    exact Here. }
  right.
  destruct (scheduled_fork_extends_ledger _ _ _ _ _ _ _ Ledger Step) as (Unused & New).
  assert (Other : child <> pid) by (intros ->; unfold current_process in Found; congruence).
  assert (Awake : PTree.get child (pending_sleeps (runtime s)) = None).
  { destruct (PTree.get child (pending_sleeps (runtime s))) as [req|] eqn:Ticket; [|reflexivity].
    destruct (ProductionRuntimeInvariant.linux_reachable_sleepers_live _ _ _ _ Reach child req Ticket)
      as (_ & proc & state & Present & _). unfold host_of in Fresh. congruence. }
  exists j, child. split; [exact Later|]. split.
  { exact Wait. }
  split; [exact Action|]. split; [exact Replay|]. refine (conj Other (conj Bound (conj Unused _))).
  set (after := successful_fork (host_of s) pid p child k ve te fresh) in *.
  assert (Host : host_of (at_state run (S j)) = after).
  { rewrite Project. unfold projected_action, host_of. cbn [project_kernel runtime merge_runtime timed_process_host].
    rewrite Attached. now destruct after. }
  assert (Visible : forall who, visible_mapping (at_state run (S j)) (Some who) = Some (shared_view b current)).
  { intro who. unfold visible_mapping, uses_shared_view. rewrite Host.
    replace (root_mapping_detached (at_state run (S j))) with false by (rewrite Project; symmetry; exact Attached).
    exact Map. }
  split; [unfold ledger; now rewrite Host|]. split; exists current, current, fresh;
    unfold current_process; rewrite Host; split.
  - apply PTree.gss.
  - split; [rewrite Project; exact Idle|]. exact (conj (Visible pid) (conj eq_refl Direct)).
  - unfold after, successful_fork. cbn [update_life replace_processes processes]. rewrite PTree.gso by exact Other.
    apply PTree.gss.
  - split; [rewrite Project; exact Awake|]. exact (conj (Visible child) (conj eq_refl Direct)).
Qed.

Theorem fair_concurrent_fork points program call run n eb eo b base k ve te children :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  eb <> b -> Mem.valid_access base Mint32 eb (Ptrofs.unsigned eo) Writable ->
  ledger pid children (at_state run n) ->
  at_control pid None ep b base (fork_callstate k ve te) (at_state run n) ->
  exists j child, (n <= j)%nat /\ not_selected run pid n j /\ action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) /\
    can_replay (at_state run j) pid /\ child <> pid /\ Z.pos child <= Int.max_signed /\ ~ In child children /\
    ledger pid (children ++ [child]) (at_state run (S j)) /\
    at_control pid None ep b base (Returnstate (pid_result child) (fork_cont k ve te)) (at_state run (S j)) /\
    at_control child (Some pid) ep b base (Returnstate (Vint Int.zero) (fork_cont k ve te)) (at_state run (S j)).
Proof.
  intros pid ep Linked Exec Fair Healthy Private Access Inv At.
  destruct (concurrent_fork_choice _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Fair Private Access Inv At)
    as [(j & err & next & _ & _ & Action & _)|Success]; [|exact Success].
  exfalso. apply Healthy. exists j,(KernelEvent (ProcessAction pid (ForkFailed err))). exact (conj Action I).
Qed.
