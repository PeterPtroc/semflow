From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ClightControl MainClight ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionParent ProductionReap ProductionRoleEntry ProductionRoleHead ProductionSpawn ProductionWorkerBound
  ProductionStartupFrame ProductionWorkerDispatch.
From SemFlow Require MainChildEntry MainClose MainMapOwnership MainReapReport MainWait ProductionComposition ProductionDiagnostics ProductionWorkerStartup
  ProgramLink ScalarStore TraceCall WorkerActorResources WorkerSpawnResources WritevMemory.

#[local] Existing Instance MainWait.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero).

Definition run_loads rb b sid m := Mem.load Mptr m rb 0 = Some (ptr b) /\ TraceCall.semid_load rb sid m.

Lemma owned_run_loads jm rb b sid F :
  (MainClose.run_args Tsh (ptr rb) (ptr b) sid * F)%logic (m_phi jm) -> run_loads rb b sid (m_dry jm).
Proof.
  intro Own. split; [exact (MainMapOwnership.load_mapped_reply _ _ _ _ _ Own)|].
  rewrite MainMapOwnership.split_run_args in Own. unfold MainMapOwnership.run_trailing in Own.
  rewrite (VST.msl.seplog.sepcon_comm (@field_at MainWait.CompSpecs Tsh MainClose.t_run MainMapOwnership.shared_field (ptr b) (ptr rb))),
    VST.msl.seplog.sepcon_assoc, VST.msl.seplog.sepcon_assoc in Own.
  pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh MainClose.t_run
    [StructField _semid] (Vint sid) (ptr rb)) Own) as (p & r & _ & [Field _] & _).
  rewrite field_at_data_at, field_compatible_field_address in Own by exact Field.
  exact (ScalarStore.load_owned_scalar jm tint Mint32 (Vptr rb (Ptrofs.repr 8)) (Vint sid) _ (Vint sid)
    eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Own).
Qed.

Lemma private_frame_guard b base P (G : mem -> Prop) :
  private_to b P -> (P * TT)%logic (m_phi base) ->
  (forall jm, (P * TT)%logic (m_phi jm) -> G (m_dry jm)) -> refresh_guard b (m_dry base) G.
Proof.
  intros Private Own Read bytes m Import.
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import (Private bytes) Own)
    as (jm & <- & Frame). now apply Read.
Qed.

(* Keep the original assertion, including the task slot, across mutex stack
   allocation and release. A refreshed image may have different trace bytes. *)
Definition trace_frame b rb sid P := private_to b P /\
  forall jm, (P * TT)%logic (m_phi jm) -> run_loads rb b sid (m_dry jm).

Theorem role_snapshot_errno_frame ep b rb cfg actors tasks slot jm produces :
  role_snapshot ep b rb cfg actors tasks slot jm -> role_slot b produces slot ->
  exists eb eo sid F, let P := (errno_bytes eb eo * F)%logic in
    ep = Vptr eb eo /\ eb <> b /\ trace_frame b rb sid P /\ (P * TT)%logic (m_phi jm) /\
    (forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) ->
      role_snapshot ep b rb cfg actors tasks slot after).
Proof.
  intros [Live (eb & eo & sid & conf & producers & status & children & cells & Ptr & Err & Align & Table & Cfg & Private & Own)] Kind.
  set (R := spawn_private rb cfg b sid conf actors tasks producers status eb eo) in *.
  set (P := role_frame (spawn_frame children cells cfg (Zlength actors) R) slot) in *.
  set (F := role_frame (spawn_frame children cells cfg (Zlength actors)
    (parent_payload rb cfg b sid conf actors tasks producers (initial_counts conf) * MainChildEntry.child_status_uninit status)%logic) slot).
  assert (Expose : P = (errno_bytes eb eo * F)%logic).
  { unfold P, R, F, spawn_private. rewrite ProductionWorkerStartup.expose_errno.
    destruct slot; cbn [role_frame]; [|reflexivity].
    rewrite <- VST.msl.seplog.sepcon_assoc, (VST.msl.seplog.sepcon_comm (memory_block _ _ _) (errno_bytes _ _)),
      VST.msl.seplog.sepcon_assoc. reflexivity. }
  exists eb, eo, sid, F. cbn zeta. rewrite <- Expose. refine (conj Ptr (conj Err _)). split.
  - split.
    + pose proof (spawn_frame_outside children cells cfg (Zlength actors) b R Table Cfg Private) as Outside.
      unfold P. destruct slot as [x|]; [|exact Outside]. intro bytes. apply WorkerSpawnResources.sepcon_private.
      * apply WorkerSpawnResources.memory_block_private; [lia|intros view [= <-]; exact (proj2 Kind)].
      * apply Outside.
    + intros after Frame. eapply owned_run_loads with (F := TT).
      assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
      rewrite <- Room. eapply WritevMemory.use_derives; [|exact Frame].
      unfold P, R, spawn_frame, table_frame, spawn_private, parent_payload.
      destruct slot; cbn [role_frame]; cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - split; [exact Own|]. intros after Valid Frame. split; [exact Valid|].
    exists eb, eo, sid, conf, producers, status, children, cells.
    exact (conj Ptr (conj Err (conj Align (conj Table (conj Cfg (conj Private Frame)))))).
Qed.

Theorem role_snapshot_frame ep b rb cfg actors tasks slot jm produces :
  role_snapshot ep b rb cfg actors tasks slot jm -> role_slot b produces slot ->
  exists sid P, trace_frame b rb sid P /\ (P * TT)%logic (m_phi jm) /\
    (forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) ->
      role_snapshot ep b rb cfg actors tasks slot after).
Proof.
  intros Frame Kind. destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ _ Frame Kind)
    as (eb & eo & sid & F & _ & _ & Rest). now exists sid, (errno_bytes eb eo * F)%logic.
Qed.

Theorem bounded_trace_call points program call run n stop pid parent ep b base k rb ev actor who task code sid P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> trace_frame b rb sid P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base)
    (Callstate (Ctypes.Internal MainReapReport.log_fn) [ptr rb; ev; actor; who; task; code] k) (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ at_control pid parent ep b (m_dry base)
    (TraceCall.at_trace_lock k (ptr rb) ev actor who task code sid) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End [Private Read] Own At.
  eapply bounded_guarded_path with (P := TraceCall.semid_load rb sid);
    [exact Linked|exact Exec|exact Healthy|exact Time|exact End| | |exact At].
  - eapply private_frame_guard; [exact Private|exact Own|]. intros jm Frame. exact (proj2 (Read jm Frame)).
  - now apply TraceCall.trace_event_lock_path.
Qed.

Definition request_lock k rb cfg i a pid x sid := TraceCall.at_trace_lock (request_cont k rb cfg i a pid x)
  (ptr rb) (Vint (Int.repr 2)) (actor_at cfg i) (pid_result pid) nullval (Vint Int.zero) sid.

Theorem consumer_request_calls_lock points program call run n stop pid parent ep b base k rb cfg i a x actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg i a pid x) (at_state run n) ->
  exists j sid P, (n <= j < stop)%nat /\ trace_frame b rb sid P /\ (P * TT)%logic (m_phi base) /\
    (forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) ->
      role_snapshot ep b rb cfg actors tasks (Some x) after) /\
    at_control pid parent ep b (m_dry base) (request_lock k rb cfg i a pid x sid) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Slot Frame At.
  destruct (role_snapshot_frame _ _ _ _ _ _ _ _ false Frame (conj eq_refl Slot)) as (sid & P & Private & Own & Back).
  destruct (bounded_trace_call _ _ _ _ n stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Private Own At)
    as (j & Order & Next). exists j, sid, P. exact (conj Order (conj Private (conj Own (conj Back Next)))).
Qed.
