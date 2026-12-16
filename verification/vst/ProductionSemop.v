From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionConcurrentFork ProductionControl ProductionExecution
  ProductionParent ProductionPrivateSteps ProductionRootKernel ProductionSpawn ProductionStartupFrame ProductionWaitFrame ProductionWorkerBound SysV.
From SemFlow Require Ipc IpcApply MmapGuard ProcessPrivateStore ProcessProjectionLifecycle ProductionComposition
  ProductionDiagnostics ProductionUnmap ProgramLink SemopMemory SemopOracle SharedProjection WorkerSpawnResources WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation "'ptr' x" := (Vptr x Ptrofs.zero) (at level 10, only parsing).

Definition batch_frame slot batch eb eo (P : mpred) :=
  (Ipc.batch_at Tsh batch (ptr slot) * (errno_bytes eb eo * P))%logic.

Lemma batch_frame_private b slot batch eb eo P :
  slot <> b -> private_to b (errno_bytes eb eo * P)%logic -> private_to b (batch_frame slot batch eb eo P).
Proof.
  intros Different Private bytes. apply WorkerSpawnResources.sepcon_private.
  - unfold Ipc.batch_at. destruct batch as [|op [|op' tail]]; apply WorkerSpawnResources.data_at_private;
      intros view [= <-]; exact Different.
  - apply Private.
Qed.

Definition semop_request k te sid slot (batch : list SemOp) := IpcApply.at_apply_semop k te sid (ptr slot) (Zlength batch).
Definition semop_reply k te result := IpcApply.after_apply_reply k te (Int.repr (SemopOracle.semop_code result)).

(* The scheduler may leave the request pending. When it selects this call,
   the decoded batch must be exactly the one in the private stack frame. *)
Lemma selected_semop_effect ge w pid parent eb eo k te sid slot batch archived fresh b bytes op next :
  let p := process parent (Vptr eb eo) (Running (semop_request k te sid slot batch archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) archived = Some fresh -> eb <> b ->
  Ipc.request_good batch -> read_batch fresh slot 0 (length batch) = Some batch ->
  schedule MmapGuard.linux_step ge w pid op next ->
  exists result before values adj raw out,
    op = SemopEnded batch result /\ semaphore_set w = Some (sid, before) /\
    semop_finish batch before (adjustment w pid) result values adj /\ errno_after_semop p fresh result raw out /\
    import_shared (Some (shared_view b bytes)) out = Some out /\
    next = update_life (after_semop w pid sid values adj) pid p (Running (semop_reply k te result out)).
Proof.
  intros p Found Map Refresh Err Range Read Step.
  assert (Decode : read_batch fresh slot (Ptrofs.unsigned Ptrofs.zero)
    (Z.to_nat (Int64.unsigned (Int64.repr (Zlength batch)))) = Some batch).
  { unfold Ipc.request_good in Range. rewrite Int64.unsigned_repr by rep_lia. now rewrite Zlength_correct, Nat2Z.id. }
  inversion Step as [w0 reduced self proc original synchronized event life' region Present Active Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  change (Running (semop_request k te sid slot batch archived) = Running original) in Active. injection Active as <-.
  change (import_shared (mapping w) archived = Some synchronized) in Imported.
  assert (synchronized = fresh) as -> by congruence.
  change (reduce MmapGuard.linux_step ge pid p w (semop_request k te sid slot batch fresh) op life' reduced) in Reduce.
  unfold semop_request, IpcApply.at_apply_semop, SemopOracle.semop_call in Reduce.
  inversion Reduce; subst; try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  match goal with Actual : read_batch _ _ _ _ = Some ?actual |- _ =>
    assert (actual = batch) as -> by congruence
  end.
  assert (Sync := ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Refresh).
  lazymatch goal with
  | Effect : errno_after_semop p fresh ?result ?raw ?out,
    Finish : semop_finish batch ?before (adjustment w pid) ?result ?values ?undo |- _ =>
    assert (Current : import_shared (Some (shared_view b bytes)) out = Some out) by
      (destruct result; cbn [errno_after_semop] in Effect;
       [now rewrite Effect|destruct Effect as [_ Store]|destruct Effect as (_ & _ & Store)];
       exact (ProcessPrivateStore.private_store_keeps_import _ _ _ _ _ _ _ _ Sync Err Store));
    exists result, before, values, undo, raw, out;
    refine (conj eq_refl (conj _ (conj Finish (conj Effect (conj Current _))))); [assumption|];
    cbn [reconcile state_mem after_semop mapping] in Export;
    rewrite Map, (shared_snapshot_round_trip _ _ _ Current) in Export; injection Export as <-;
    rewrite <- Map; destruct result; reflexivity
  end.
Qed.

Lemma projected_running_view ext s pid op w p st b bytes :
  uses_shared_view s (Some pid) = true -> mapping w = Some (shared_view b bytes) ->
  visible_mapping (projected_action ext s pid op (update_life w pid p (Running st))) (Some pid) = Some (shared_view b bytes).
Proof.
  intros Uses Map. set (next := update_life w pid p (Running st)).
  change ((if uses_shared_view s (Some pid) then mapping (timed_process_host
    (merge_runtime s (Some pid) (timed_host next (monotonic_now (runtime s)) (pending_sleeps (runtime s))))) else None)
    = Some (shared_view b bytes)).
  rewrite Uses. unfold merge_runtime. cbn [timed_process_host host_mapping mapping].
  destruct (root_mapping_detached s) eqn:Detached; [|exact Map].
  assert (Active : has_running_child (launch s) next = true).
  { apply ProductionUnmap.running_child_characterizes_mapping_retention.
    exists pid, (process (parent_pid p) (errno_cell p) (Running st)), st.
    split; [|split; [apply PTree.gss|reflexivity]]. intro Eq.
    unfold uses_shared_view in Uses. rewrite Detached, Eq, Pos.eqb_refl in Uses. discriminate. }
  unfold retain_child_mapping. rewrite Active, Uses. exact Map.
Qed.

Lemma projected_running_control ext s pid op w p c base m b bytes :
  uses_shared_view s (Some pid) = true -> PTree.get pid (pending_sleeps (runtime s)) = None ->
  mapping w = Some (shared_view b bytes) -> import_shared (Some (shared_view b bytes)) base = Some m ->
  at_control pid (parent_pid p) (errno_cell p) b base c
    (projected_action ext s pid op (update_life w pid p (Running (c m)))).
Proof.
  intros Uses Idle Map Sync. exists bytes, bytes, m. split; [apply PTree.gss|]. split; [exact Idle|].
  split; [now apply projected_running_view|now split].
Qed.

Lemma semop_interrupt_enabled ge w pid parent eb eo k te sid slot batch archived fresh b bytes before :
  let p := process parent (Vptr eb eo) (Running (semop_request k te sid slot batch archived)) in
  PTree.get pid (processes w) = Some p -> mapping w = Some (shared_view b bytes) -> eb <> b ->
  import_shared (Some (shared_view b bytes)) archived = Some fresh ->
  Mem.valid_access fresh Mint32 eb (Ptrofs.unsigned eo) Writable ->
  Ipc.request_good batch -> read_batch fresh slot 0 (length batch) = Some batch ->
  semaphore_set w = Some (sid, before) ->
  exists next, schedule MmapGuard.linux_step ge w pid (SemopEnded batch Interrupted) next.
Proof.
  intros p Found Map Err Import Access Range Read SetBefore.
  destruct (Mem.valid_access_store _ _ _ _ (int_arg 4) Access) as (out & Store).
  eexists. eapply Scheduled with (p := p) (original := semop_request k te sid slot batch archived)
    (synchronized := fresh) (w' := after_semop w pid sid before (adjustment w pid)) (region := mapping w)
    (l := Running (Returnstate (semop_return Interrupted) (IpcApply.apply_dispatch_cont k te) out)).
  - exact Found.
  - reflexivity.
  - now rewrite Map.
  - unfold semop_request, IpcApply.at_apply_semop, SemopOracle.semop_call. cbn [with_mem].
    unfold Ipc.request_good in Range. eapply ReduceSemop with (err:=4) (before:=before).
    + rewrite Int64.unsigned_repr by rep_lia. exact Range.
    + rewrite Int64.unsigned_repr by rep_lia. rewrite Zlength_correct, Nat2Z.id. exact Read.
    + exact SetBefore.
    + destruct batch; [rewrite Zlength_nil in Range; lia|apply BatchEINTR].
    + exact (conj eq_refl Store).
  - cbn [reconcile state_mem after_semop mapping]. rewrite Map. unfold export_shared. cbn [shared_block shared_bytes].
    rewrite (Mem.loadbytes_store_other _ _ _ _ _ _ Store) by (left; congruence).
    exact (shared_snapshot_round_trip _ _ _ Import).
Qed.

Local Lemma replay_semop s pid parent eb eo b base k te sid slot batch P :
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent (Vptr eb eo) b (m_dry base) (semop_request k te sid slot batch) s ->
  (exists values, semaphore_set (host_of s) = Some (sid, values)) -> batch_replay s pid.
Proof.
  intros Slot Err Private Range Deltas Owned Here (values & SetNow) program ext before Link Context Aligned Sets.
  destruct (Sets _ _ SetNow) as (prev & Current).
  assert (Align : (align_chunk Mint32 | Ptrofs.unsigned eo)).
  { destruct Here as (a & d & m & Present & _). exact (Aligned _ _ _ Present eq_refl). }
  destruct (ProductionCFrame.replay_control _ _ _ _ _ _ _ _ Here Context) as (old & bytes & archived & Found & Idle & Map & Size & Import).
  unfold visible_mapping in Map. destruct (uses_shared_view _ _) eqn:Uses; [|discriminate Map].
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct
    (batch_frame_private b slot batch eb eo P Slot Private bytes) Owned) as (jm & <- & Frame).
  change ((batch_frame slot batch eb eo P * TT)%logic (m_phi jm)) in Frame.
  assert (Access : Mem.valid_access (m_dry jm) Mint32 eb (Ptrofs.unsigned eo) Writable).
  { apply (errno_bytes_access jm eb eo (Ipc.batch_at Tsh batch (ptr slot) * (P * TT))%logic Align).
    eapply WritevMemory.use_derives; [|exact Frame]. unfold batch_frame. cancel. }
  unfold batch_frame in Frame. rewrite VST.msl.seplog.sepcon_assoc in Frame.
  pose proof (SemopMemory.read_owned_semop_batch jm Tsh batch slot Ptrofs.zero _ readable_share_top Deltas Frame) as Read.
  destruct (semop_interrupt_enabled (globalenv program) _ _ _ _ _ k te sid slot batch _ _ _ _ _ Found Map
    Err Refresh Access Range Read Current) as (next & Step).
  exact (attached_schedule_enabled _ _ _ _ _ _ Link Uses Idle Step).
Qed.

Definition batch_event run j pid sid batch result :=
  let w := host_of (at_state run j) in let next := host_of (at_state run (S j)) in
  action_at run j = Some (KernelEvent (ProcessAction pid (SemopEnded batch result))) /\
  exists before values, semaphore_set w = Some (sid, before) /\ semaphore_set next = Some (sid, values) /\
    semop_finish batch before (adjustment w pid) result values (adjustment next pid) /\ batch_replay (at_state run j) pid.

Theorem selected_semop_attempt points program run j event pid parent eb eo b base k te sid slot batch P :
  ProgramLink.linked = Some program -> ~ fault_event event ->
  action_at run j = Some event -> event_process event = Some pid ->
  production_step program (linux points) (at_state run j) event (at_state run (S j)) -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent (Vptr eb eo) b (m_dry base) (semop_request k te sid slot batch) (at_state run j) ->
  exists result after, batch_event run j pid sid batch result /\
    visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid) /\
    (result = Committed \/ (result = Interrupted /\ Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg 4))) /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid parent (Vptr eb eo) b (m_dry after) (semop_reply k te result) (at_state run (S j)).
Proof.
  intros Linked Clean Action Selected Move Live Slot Err Private Range Deltas Owned Here.
  pose proof Here as (old & bytes & archived & Found & Idle & Map & Size & Import).
  set (s := at_state run j) in *. unfold visible_mapping in Map.
  destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  set (c := semop_request k te sid slot batch) in *.
  set (p := process parent (Vptr eb eo) (Running (c archived))) in *.
  assert (Kernel : kernel_control (c archived)) by (do 10 right; now left).
  destruct (selected_attached_kernel points program s pid p (c archived) event _ Linked Found eq_refl Idle Uses
    Kernel Move Selected Clean) as (op & next & -> & Schedule & Project).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Direct
    (batch_frame_private b slot batch eb eo P Slot Private bytes) Owned) as (jm & Dry & Frame).
  subst fresh. assert (Valid : Mem.valid_block (m_dry jm) b) by
    (unfold Mem.valid_block; now rewrite (Mem.nextblock_storebytes _ _ _ _ _ Direct)).
  assert (Read : read_batch (m_dry jm) slot 0 (length batch) = Some batch).
  { unfold batch_frame in Frame. rewrite VST.msl.seplog.sepcon_assoc in Frame.
    exact (SemopMemory.read_owned_semop_batch jm Tsh batch slot Ptrofs.zero _ readable_share_top Deltas Frame). }
  destruct (selected_semop_effect _ _ pid parent eb eo k te sid slot batch _ _ _ _ _ _ Found Map Refresh Err Range Read Schedule)
    as (result & before & values & adj & raw & out & -> & SetBefore & Finish & Effect & Current & ->).
  assert (Record : batch_event run j pid sid batch result).
  { split; [exact Action|]. exists before, values. rewrite Project. split; [exact SetBefore|]. split; [reflexivity|].
    split; [|eapply replay_semop; [exact Slot|exact Err|exact Private|exact Range|exact Deltas|exact Owned|exact Here|now exists before]].
    change (semop_finish batch before (adjustment (host_of s) pid) result values
      (adjustment (after_semop (host_of s) pid sid values adj) pid)).
    unfold adjustment at 2. cbn [after_semop adjustments]. now rewrite PTree.gss. }
  assert (At : at_control pid parent (Vptr eb eo) b out (semop_reply k te result) (at_state run (S j))).
  { rewrite Project. exact (projected_running_control (linux points) s pid (SemopEnded batch result)
      (after_semop (host_of s) pid sid values adj) p (semop_reply k te result) out out b bytes Uses Idle Map Current). }
  assert (Same : visible_mapping (at_state run (S j)) (Some pid) = visible_mapping s (Some pid)).
  { rewrite Project. unfold visible_mapping at 2. rewrite Uses, Map. apply projected_running_view; [exact Uses|exact Map]. }
  destruct result.
  - change (out = m_dry jm) in Effect. subst out. exists Committed, jm.
    exact (conj Record (conj Same (conj (or_introl eq_refl) (conj Valid (conj Frame At))))).
  - destruct Effect as [-> Store]. change (Mem.store Mint32 (m_dry jm) eb (Ptrofs.unsigned eo) (int_arg 4) = Some out) in Store.
    set (Q := (Ipc.batch_at Tsh batch (ptr slot) * (P * TT))%logic).
    assert (Reorder : (batch_frame slot batch eb eo P * TT)%logic = (errno_bytes eb eo * Q)%logic).
    { unfold Q, batch_frame. rewrite !VST.msl.seplog.sepcon_assoc.
      rewrite <- !VST.msl.seplog.sepcon_assoc. rewrite (VST.msl.seplog.sepcon_comm (Ipc.batch_at _ _ _) (errno_bytes _ _)).
      reflexivity. }
    change ((batch_frame slot batch eb eo P * TT)%logic (m_phi jm)) in Frame. rewrite Reorder in Frame.
    destruct (errno_bytes_store _ _ _ _ _ _ Frame Store) as (after & DryAfter & Updated).
    exists Interrupted, after. refine (conj Record (conj Same (conj (or_intror (conj eq_refl _)) (conj _ (conj _ _))))).
    + rewrite DryAfter, (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
    + unfold Mem.valid_block. now rewrite DryAfter, (Mem.nextblock_store _ _ _ _ _ _ Store).
    + now rewrite Reorder.
    + now rewrite DryAfter.
  - exfalso. exact (Clean I).
Qed.

Theorem deadline_semop_attempt points program call run n stop pid parent eb eo b base k te sid slot batch P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent (Vptr eb eo) b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j result after, (n <= j <= stop)%nat /\ (result = Interrupted -> (j < stop)%nat) /\ batch_event run j pid sid batch result /\
    not_selected run pid n j /\ visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid) /\
    (result = Committed \/ (result = Interrupted /\ Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg 4))) /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid parent (Vptr eb eo) b (m_dry after) (semop_reply k te result) (at_state run (S j)).
Proof.
  intros Linked Exec Healthy Time End Live Slot Err Private Range Deltas Owned Start.
  destruct (deadline_selection _ _ _ _ _ _ _ _ Exec Time End Start (at_control_peer points program _ _ _ _ _ _)
    ltac:(intros s H; eapply control_running; exact H)) as (j & event & Bounds & Wait & Here & Action & Selected & Move & Limit).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  destruct (selected_semop_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Clean Action Selected Move
    Live Slot Err Private Range Deltas Owned Here) as (result & after & Record & Rest).
  exists j, result, after. split; [exact Bounds|]. split; [|exact (conj Record (conj Wait Rest))].
  intros ->. apply Limit. destruct Record as (Eq & v & a & _ & _ & _ & Replay). rewrite Action in Eq. injection Eq as ->. exact Replay.
Qed.

Theorem bounded_semop_attempt points program call run n stop pid parent eb eo b base k te sid slot batch P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent (Vptr eb eo) b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j result after, (n <= j < stop)%nat /\ batch_event run j pid sid batch result /\
    not_selected run pid n j /\ visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid) /\
    (result = Committed \/ (result = Interrupted /\ Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg 4))) /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid parent (Vptr eb eo) b (m_dry after) (semop_reply k te result) (at_state run (S j)).
Proof. 
  intros L E H T D V S0 Err Priv R Delta O A.
  destruct (deadline_semop_attempt _ _ _ _ _ _ _ _ _ _ _ _ k te sid slot batch _ L E H T (or_introl D) V S0 Err Priv R Delta O A)
    as (j & result & after & Bounds & _ & Record & Wait & Post).
  assert (j <> stop).
  { intro Eq. subst j. destruct (prefix_selection _ _ _ _ _ _ _ _ E T A (at_control_peer points program _ _ _ _ _ _))
      as [(_ & Alive)|(u & e & Time & _ & _ & Act & Sel & _)].
    - apply D. eapply control_running; exact Alive.
    - exact (Wait u e Time Act Sel). }
  exists j,result,after. split; [lia|exact (conj Record (conj Wait Post))].
 Qed.
