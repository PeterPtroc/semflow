From Coq Require Import Classical_Prop Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionConcurrentFork ProductionControl ProductionExecution
  ProductionParent ProductionPrivateSteps ProductionSemop ProductionStartupFrame SysV.
From SemFlow Require Ipc IpcApply MmapGuard ProductionComposition ProductionDiagnostics ProgramLink SemopMemory
  SemopOracle SharedProjection WorkerSpawnResources WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero).

(* Readiness need only hold on the actual prefix before the first selection.
   This permits a resource invariant indexed by the history of peer actions. *)
Lemma fair_pending_selection program ext call run n pid (P : ProductionState -> Prop) :
  execution program ext call run -> fairly_scheduled program ext call run -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  (forall j, (n <= j)%nat -> not_selected run pid n j -> P (at_state run j) ->
    ~ returned call (at_state run j) /\ pid_enabled program ext pid (at_state run j)) ->
  exists j event, (n <= j)%nat /\ not_selected run pid n j /\ P (at_state run j) /\ action_at run j = Some event /\
    event_process event = Some pid /\ production_step program ext (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec Fair Start Peer Ready. apply NNPP. intro Never.
  assert (Pending : forall j, (n <= j)%nat -> not_selected run pid n j /\ P (at_state run j)).
  { intros j Time. destruct (prefix_selection _ _ _ _ _ _ _ P Exec Time Start Peer) as [Here|(k & e & Bounds & Rest)].
    - exact Here.
    - exfalso. apply Never. exists k,e. split; [lia|exact Rest]. }
  destruct (Fair pid n) as [(j & Time & Done)|(j & e & Time & A & Sel)].
  - intros j Time _. destruct (Pending j Time) as [Wait Here]. exact (proj2 (Ready j Time Wait Here)).
  - destruct (Pending j Time) as [Wait Here]. exact (proj1 (Ready j Time Wait Here) Done).
  - exact (proj1 (Pending (S j) ltac:(lia)) j e ltac:(lia) A Sel).
Qed.

Definition private_set run pid n sid := forall j, (n <= j)%nat -> private_span run pid n j ->
  exists values, semaphore_set (host_of (at_state run j)) = Some (sid, values).

Lemma private_set_suffix run pid n t sid :
  private_set run pid n sid -> (n <= t)%nat -> private_span run pid n t -> private_set run pid t sid.
Proof. intros SetAt Time L j Later R. apply SetAt; [lia|exact (span_join _ _ _ _ _ L R)]. Qed.

Theorem fair_semop_attempt points program call run n eb eo b base k te sid slot batch P :
  let pid := root_pid call in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> ProductionComposition.fault_free run ->
  private_set run pid n sid -> Mem.valid_block (m_dry base) b -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid None (Vptr eb eo) b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j result after, (n <= j)%nat /\ batch_event run j pid sid batch result /\
    not_selected run pid n j /\ visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid) /\
    (result = Committed \/ (result = Interrupted /\ Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg 4))) /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid None (Vptr eb eo) b (m_dry after) (semop_reply k te result) (at_state run (S j)).
Proof.
  intros pid Linked Exec Fair Healthy Sets Live Align Slot Err Private Range Deltas Owned Start.
  set (phase := at_control pid None (Vptr eb eo) b (m_dry base) (semop_request k te sid slot batch)).
  assert (Ready : forall j, (n <= j)%nat -> not_selected run pid n j -> phase (at_state run j) ->
      ~ returned call (at_state run j) /\ pid_enabled program (linux points) pid (at_state run j)).
  { intros j Time Wait (old & bytes & archived & Found & Idle & Map & Size & Import). split.
    - intros (status & pr & mem & Present & _ & Return). unfold pid in Found. rewrite Found in Present.
      injection Present as <-. discriminate Return.
    - unfold visible_mapping in Map. destruct (uses_shared_view _ _) eqn:Uses; [|discriminate Map].
      destruct (Sets j Time (span_wait _ _ _ _ Wait)) as (before & Current).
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
      eapply attached_schedule_enabled; eassumption. }
  destruct (fair_pending_selection _ _ _ _ _ _ phase Exec Fair Start (at_control_peer points program _ _ _ _ _ _) Ready)
    as (j & event & Time & Wait & Here & Action & Selected & Move).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j,event; now split).
  destruct (selected_semop_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Clean Action Selected Move
    Live Slot Err Private Range Deltas Owned Here) as (result & after & Record & Rest).
  exists j,result,after. exact (conj Time (conj Record (conj Wait Rest))).
Qed.
