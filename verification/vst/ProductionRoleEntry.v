From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem juicy_mem_ops semax_call.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSequential ProcessSleep ProductionControl ProductionExecution
  ProductionParent ProductionReap ProductionSpawn ProductionWorkerBound ProductionWorkerDispatch
  ProductionWorkerRole ProductionWorkerStartup ProductionWorkerSymbols WorkerClight.
From SemFlow Require Buffer ClightLocal ConfigActors ConfigReadPrefix Input MainForkEntry MainForkReturn
  ProcessStackView ProductionComposition ProductionDiagnostics ProgramLink WorkerActorResources WorkerGet.

Import JuicyMemOps.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation consume := WorkerGet.consume_code.

Definition producer_temps rb cfg i pid := PTree.set _pid (pid_result pid)
  (PTree.set _index (MainForkEntry.counter i) (PTree.set _config (Vptr cfg Ptrofs.zero)
    (PTree.set _run (Vptr rb Ptrofs.zero) (create_undef_temps (fn_temps produce_code))))).
Definition consumer_temps rb cfg i pid := PTree.set _pid (pid_result pid) (PTree.set _actor (actor_at cfg i)
  (PTree.set _run (Vptr rb Ptrofs.zero) (create_undef_temps (fn_temps consume)))).
Definition consumer_env slot := PTree.set _task (slot, Buffer.t_task) empty_env.
Definition role_entry k rb cfg i ms pid (slot : option block) :=
  match slot with
  | None => State produce_code (fn_body produce_code) (role_cont k rb cfg i ms pid true)
      empty_env (producer_temps rb cfg i pid)
  | Some x => State consume (fn_body consume) (role_cont k rb cfg i ms pid false)
      (consumer_env x) (consumer_temps rb cfg i pid)
  end.
Definition role_slot b produces (slot : option block) :=
  match slot with None => produces = true | Some x => produces = false /\ x <> b end.
Definition role_frame (P : mpred) (slot : option block) :=
  match slot with None => P | Some x => (memory_block Tsh 24 (Vptr x Ptrofs.zero) * P)%logic end.

Local Lemma linked_task_size : match ProgramLink.linked with Some program =>
  @Ctypes.sizeof (globalenv program) Buffer.t_task = 24 | None => False end.
Proof. vm_compute. reflexivity. Qed.

Local Ltac check_entry :=
  apply function_entry2_intro;
  [repeat (apply list_norepet_cons; [simpl; intuition discriminate|]); apply list_norepet_nil
  |vm_compute; repeat (apply list_norepet_cons; [simpl; intuition discriminate|]); apply list_norepet_nil
  |unfold list_disjoint; vm_compute; intros x y X Y ->; intuition congruence
  | |reflexivity].

Theorem role_entry_contract program ext pid parent ep b base k rb cfg i ms produces P :
  ProgramLink.linked = Some program -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  local_step_contract program ext pid (at_control pid parent ep b (m_dry base) (at_role_call k rb cfg i ms pid produces))
    (fun s => exists slot, role_slot b produces slot /\ owned_control pid parent ep b (m_dry base)
      (role_entry k rb cfg i ms pid slot) (role_frame P slot) s).
Proof.
  intros Linked Live Private Owned.
  eapply indexed_private_effect with (Q := role_frame P);
    [destruct produces; intro; now split|intros [x|] m; now split|exact Private|exact Owned|].
  intros bytes jm view Sync Own Blocks. destruct produces.
  - exists None, jm. split; [reflexivity|]. split; [|exact (conj Sync Own)].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Sync)].
    apply ClightLocal.step_internal_function. check_entry. constructor.
  - pose proof linked_task_size as Size. rewrite Linked in Size.
    destruct (juicy_mem_alloc jm 0 24) as (stack & slot) eqn:Alloc.
    assert (Juicy : alloc_juicy_variables (globalenv program) empty_env jm (fn_vars consume) = (consumer_env slot, stack)).
    { change (alloc_juicy_variables (globalenv program) empty_env jm [(_task, Buffer.t_task)] = (consumer_env slot, stack)).
      cbn [alloc_juicy_variables]. now rewrite Size, Alloc. }
    pose proof (proj1 (alloc_juicy_variables_e _ _ _ _ _ _ Juicy)) as Dry.
    assert (Valid : Mem.valid_block (m_dry jm) b) by (unfold Mem.valid_block; now rewrite Blocks).
    pose proof (ProcessStackView.stack_allocation_preserves_view _ _ _ _ _ _ (shared_view b bytes) Dry Valid Sync) as Current.
    exists (Some slot), stack. split.
    + split; [reflexivity|]. intro Eq. subst slot.
      apply (Mem.fresh_block_alloc _ _ _ _ _ (eq_sym (juicy_mem_alloc_succeeds _ _ _ _ _ Alloc))).
      exact Valid.
    + split.
      * apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
        apply ClightLocal.step_internal_function. check_entry. exact Dry.
      * split; [exact Current|]. cbn [role_frame].
        rewrite VST.msl.seplog.sepcon_assoc, VST.msl.seplog.sepcon_comm.
        exact (juicy_mem_alloc_block _ _ _ _ _ Alloc Own ltac:(vm_compute; split; congruence)).
Qed.

Definition role_snapshot ep b rb cfg actors tasks slot jm :=
  Mem.valid_block (m_dry jm) b /\ exists eb eo sid conf producers status children cells,
    let R := spawn_private rb cfg b sid conf actors tasks producers status eb eo in
    ep = Vptr eb eo /\ eb <> b /\ (align_chunk Mint32 | Ptrofs.unsigned eo) /\
    children <> b /\ cfg <> b /\ private_to b R /\
    (role_frame (spawn_frame children cells cfg (Zlength actors) R) slot * TT)%logic (m_phi jm).

Theorem deadline_role_entry points program call run n stop pid parent ep b base k rb cfg i ms produces actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> worker_snapshot ep b rb cfg actors tasks base ->
  at_control pid parent ep b (m_dry base) (at_role_call k rb cfg i ms pid produces) (at_state run n) ->
  exists j slot stack, (n <= j)%nat /\ (S j <= stop)%nat /\ no_commit run pid n (S j) /\ role_slot b produces slot /\
    action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    role_snapshot ep b rb cfg actors tasks slot stack /\
    at_control pid parent ep b (m_dry stack) (role_entry k rb cfg i ms pid slot) (at_state run (S j)).
Proof.
  intros Linked Exec Healthy Time End (Live & eb & eo & sid & conf & producers & status & children & cells &
    Ptr & Err & Align & Table & Cfg & Private & Owned) Start.
  pose proof (spawn_frame_outside children cells cfg (Zlength actors) b _ Table Cfg Private) as Outside.
  pose proof (role_entry_contract program (linux points) pid parent ep b base k rb cfg i ms produces _
    Linked Live Outside Owned) as Contract.
  destruct (deadline_quiet_contract _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start
    (at_control_peer points program _ _ _ _ _ _) ltac:(apply edit_source; intros m fresh a H Bad; exact Bad) Contract) as (j & Later & Quiet & Action & slot & Kind & stack & Next & Frame & Valid).
  exists j, slot, stack. split; [lia|]. split; [lia|]. refine (conj Quiet (conj Kind (conj Action (conj _ Next)))).
  split; [exact (Valid Live)|]. exists eb, eo, sid, conf, producers, status, children, cells.
  exact (conj Ptr (conj Err (conj Align (conj Table (conj Cfg (conj Private Frame)))))).
Qed.

Theorem bounded_role_entry points program call run n stop pid parent ep b base k rb cfg i ms produces actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> worker_snapshot ep b rb cfg actors tasks base ->
  at_control pid parent ep b (m_dry base) (at_role_call k rb cfg i ms pid produces) (at_state run n) ->
  exists j slot stack, (n <= j)%nat /\ (S j < stop)%nat /\ no_commit run pid n (S j) /\ role_slot b produces slot /\
    action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    role_snapshot ep b rb cfg actors tasks slot stack /\
    at_control pid parent ep b (m_dry stack) (role_entry k rb cfg i ms pid slot) (at_state run (S j)).
Proof. 
  intros L E H T D R A.
  destruct (deadline_role_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) R A)
    as (j & slot & stack & B & Bound & Post).
  assert (S j <> stop) by (intro Eq; subst stop; apply D; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 Post))))).
  exists j,slot,stack. split; [exact B|]. split; [lia|exact Post].
 Qed.

Definition entered_role call run ep b k ve rb cfg reaped actors tasks i child forked stop :=
  exists te base stack slot dispatch j,
    let parent := Some (root_pid call) in let a := Znth i actors in let cont := MainForkReturn.worker_cont k ve te in
    (forked < dispatch <= j)%nat /\ (S j < stop)%nat /\ spawn_registers te rb cfg reaped i /\
    worker_snapshot ep b rb cfg actors tasks base /\ role_slot b (role a) slot /\
    at_control child parent ep b (m_dry base) (at_role_call cont rb cfg i (start a) child (role a)) (at_state run dispatch) /\
    action_at run j = Some (KernelEvent (ProcessAction child CStep)) /\ role_snapshot ep b rb cfg actors tasks slot stack /\
    at_control child parent ep b (m_dry stack) (role_entry cont rb cfg i (start a) child slot) (at_state run (S j)).

Theorem reaped_worker_enters_role points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  worker_role_request call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  entered_role call run ep b k ve rb cfg reaped actors tasks i child forked stop.
Proof.
  intros Linked Exec Healthy (te & before & base & request & done & identity & dispatch & First & Later & Limit &
    Regs & _ & _ & _ & Snapshot & _ & _ & _ & _ & At) Reap.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  destruct (bounded_role_entry _ _ _ _ dispatch stop _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Snapshot At)
    as (j & slot & stack & Order & Last & _ & Kind & Action & Frame & Next).
  exists te, base, stack, slot, dispatch, j. cbn zeta. split; [lia|].
  exact (conj Last (conj Regs (conj Snapshot (conj Kind (conj At (conj Action (conj Frame Next))))))).
Qed.

Theorem fair_valid_input_role_entry points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists forked stop ep b k ve rb cfg reaped actors tasks ids i child,
    let index := Z.of_nat i in
    nth_error ids i = Some child /\ Zlength ids = Zlength actors /\ NoDup ids /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ 0 <= index < Zlength actors /\ 4 <= Zlength actors <= 32 /\
    ProductionWorkerEntry.bounded_delay (ConfigActors.actor_delay (Znth index actors)) /\
    worker_launch call run ep b k ve rb cfg reaped actors tasks index child forked /\
    worker_role_request call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    entered_role call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_worker_role _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (forked & stop & ep & b & k & ve & rb & cfg & reaped & actors & tasks & ids & i & child & At & Size &
        Distinct & Prefix & Cfg & Index & Bounds & Delay & Launch & Request & Reap).
  exists forked, stop, ep, b, k, ve, rb, cfg, reaped, actors, tasks, ids, i, child. cbn zeta.
  refine (conj At (conj Size (conj Distinct (conj Prefix (conj Cfg (conj Index (conj Bounds _))))))).
  refine (conj Delay (conj Launch (conj Request (conj _ Reap)))).
  eapply reaped_worker_enters_role; eassumption.
Qed.
