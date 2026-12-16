From Coq Require Import Lia Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl IpcMutexEntry ProcessCore ProcessSequential ProductionControl
  ProductionExecution ProductionParent ProductionPrivateProgress ProductionPrivateSteps ProductionWorkerBound.
From SemFlow Require ClightLocal Ipc IpcApply IpcMutexComposition ProcessStackView ProductionComposition
  ProductionDiagnostics ProgramLink WorkerSpawnResources.

#[local] Existing Instance Ipc.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation body := IpcMutexEntry.at_mutex_body.

Definition mutex_cell slot contents (P : mpred) :=
  (data_at Tsh Ipc.t_sembuf contents (Vptr slot Ptrofs.zero) * P)%logic.

Lemma mutex_cell_private slot contents b P :
  slot <> b -> private_to b P -> private_to b (mutex_cell slot contents P).
Proof.
  intros Different Outside bytes. apply WorkerSpawnResources.sepcon_private; [|apply Outside].
  apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Different.
Qed.

Theorem progress_mutex_entry points program run n cut pid parent ep b base k unlock sid P :
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut ->
  cut n -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j slot stack, (n < j)%nat /\ cut j /\ private_span run pid n j /\ slot <> b /\ Mem.valid_block (m_dry stack) b /\
    (mutex_cell slot (default_val Ipc.t_sembuf) P * TT)%logic (m_phi stack) /\
    at_control pid parent ep b (m_dry stack) (body k unlock sid slot (IpcMutexEntry.field_initializers unlock)) (at_state run j).
Proof.
  intros Linked Progress Time Live Private Owned Start.
  assert (Entry : private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (at_mutex k unlock sid))
    (fun s => exists slot, slot <> b /\ owned_control pid parent ep b (m_dry base)
      (body k unlock sid slot (fn_body (mutex_function unlock))) (mutex_cell slot (default_val Ipc.t_sembuf) P) s)).
  { eapply indexed_framed_effect with (Q := fun slot => mutex_cell slot (default_val Ipc.t_sembuf) P);
      [intro; now split|intros x m; now split|exact Private|exact Owned|].
    intros bytes jm view Sync Own Blocks.
    destruct (IpcMutexEntry.allocate_mutex_frame program unlock sid jm (P * TT)%logic Linked Own)
      as (stack & slot & Enter & Fresh & _ & Frame).
    assert (Valid : Mem.valid_block (m_dry jm) b) by (unfold Mem.valid_block; now rewrite Blocks).
    assert (Current : import_shared view (m_dry stack) = Some (m_dry stack)).
    { inversion Enter; subst. eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
    exists slot, stack. split; [congruence|]. split.
    - apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
      exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Enter).
    - split; [exact Current|]. unfold mutex_cell. rewrite VST.msl.seplog.sepcon_assoc. exact Frame. }
  destruct (Progress _ _ _ _ _ _ Time Start ltac:(apply edit_source; intros m fresh a H Bad; exact Bad) Entry) as (j & Later & CutLater & Span & slot & Fresh & stack & Next & Frame & Valid).
  rewrite IpcMutexEntry.mutex_body_code in Next.
  exists (S j), slot, stack. split; [lia|]. split; [exact CutLater|]. split; [exact Span|exact (conj Fresh (conj (Valid Live) (conj Frame Next)))].
Qed.

Theorem bounded_mutex_entry points program call run n stop pid parent ep b base k unlock sid P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j slot stack, (n < j <= stop)%nat /\ private_span run pid n j /\ slot <> b /\ Mem.valid_block (m_dry stack) b /\
    (mutex_cell slot (default_val Ipc.t_sembuf) P * TT)%logic (m_phi stack) /\
    at_control pid parent ep b (m_dry stack) (body k unlock sid slot (IpcMutexEntry.field_initializers unlock)) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Private Owned Start.
  pose proof (worker_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  destruct (progress_mutex_entry points program run n (fun t => (t <= stop)%nat) pid parent ep b base k unlock sid P
    Linked Progress Time Live Private Owned Start)
    as (j & slot & stack & Later & Limit & Span & Fresh & V & Own & Next).
  exists j,slot,stack. split; [|exact (conj Span (conj Fresh (conj V (conj Own Next))))].
  lia.
Qed.

Lemma bounded_control_path points program call run n stop pid parent ep b base c d :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> control_path (globalenv program) c d ->
  at_control pid parent ep b base c (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ at_control pid parent ep b base d (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Path Start.
  exact (bounded_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Path) Start).
Qed.

Definition updated_cell unlock fld contents := upd_reptype Ipc.t_sembuf (IpcMutexEntry.member_path fld)
  contents (IpcMutexEntry.member_value unlock fld).

Lemma progress_mutex_field points program run n cut pid parent ep b base k unlock sid slot fld contents tail P :
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut ->
  cut n -> Mem.valid_block (m_dry base) b ->
  slot <> b -> private_to b P -> (mutex_cell slot contents P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base)
    (body k unlock sid slot (Ssequence (IpcMutexEntry.write_change unlock fld) tail)) (at_state run n) ->
  exists j after, (n < j)%nat /\ cut j /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\
    (mutex_cell slot (updated_cell unlock fld contents) P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (body k unlock sid slot tail) (at_state run j).
Proof.
  intros Linked Progress Time Live Fresh Private Owned Start.
  assert (Before : control_path (globalenv program)
    (body k unlock sid slot (Ssequence (IpcMutexEntry.write_change unlock fld) tail))
    (body (Kseq tail k) unlock sid slot (IpcMutexEntry.write_change unlock fld))).
  { unfold body. next_control ltac:(apply ClightLocal.step_seq). constructor. }
  destruct (progress_path _ _ _ _ _ _ _ _ _ _ _ _ Progress Time Before Start) as (i & First & CutBefore & BeforeSpan & At).
  assert (Store : private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (body (Kseq tail k) unlock sid slot (IpcMutexEntry.write_change unlock fld)))
    (owned_control pid parent ep b (m_dry base) (body (Kseq tail k) unlock sid slot Sskip)
      (mutex_cell slot (updated_cell unlock fld contents) P))).
  { eapply framed_effect_contract; [intro; now split|intro; now split|exact (mutex_cell_private _ contents _ _ Fresh Private)|exact Owned|].
    intros bytes jm view Sync Own. unfold mutex_cell in *. rewrite VST.msl.seplog.sepcon_assoc in Own.
    destruct (mutex_field_store program k unlock sid slot jm (shared_view b bytes) fld contents tail (P * TT)%logic
      Linked Fresh Sync Own) as (after & Step & Current & _ & Frame).
    exists after. split; [exact Step|]. split; [exact Current|]. rewrite VST.msl.seplog.sepcon_assoc. exact Frame. }
  destruct (Progress _ _ _ _ _ _ CutBefore At
    ltac:(apply edit_source; intro m; eapply stack_store with (slot:=slot) (id:=IpcClight._change);
      [destruct unlock; intro Eq; discriminate Eq|apply PTree.gss|
       pose proof (IpcMutexEntry.linked_member_layout fld) as Layout; rewrite Linked in Layout;
       exact (fun fresh => IpcMutexEntry.evaluate_member _ slot (mutex_temps unlock sid) fresh fld Layout)]) Store) as (j & Later & CutLater & StoreSpan & after & Next & Frame & Valid).
  assert (After : control_path (globalenv program) (body (Kseq tail k) unlock sid slot Sskip) (body k unlock sid slot tail)).
  { unfold body. next_control ltac:(apply ClightLocal.step_skip_seq). constructor. }
  destruct (progress_path _ _ _ _ _ _ _ _ _ _ _ _ Progress CutLater After Next)
    as (t & Last & CutLast & AfterSpan & Final).
  exists t, after. split; [lia|]. split; [exact CutLast|]. split; [|exact (conj (Valid Live) (conj Frame Final))].
  exact (span_join _ _ _ _ _ BeforeSpan (span_join _ _ _ _ _ StoreSpan AfterSpan)).
Qed.

Lemma bounded_mutex_field points program call run n stop pid parent ep b base k unlock sid slot fld contents tail P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  slot <> b -> private_to b P -> (mutex_cell slot contents P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base)
    (body k unlock sid slot (Ssequence (IpcMutexEntry.write_change unlock fld) tail)) (at_state run n) ->
  exists j after, (n < j < stop)%nat /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\
    (mutex_cell slot (updated_cell unlock fld contents) P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (body k unlock sid slot tail) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Fresh Private Owned Start.
  pose proof (worker_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  destruct (progress_mutex_field points program run n (fun t => (t <= stop)%nat) pid parent ep b base k unlock sid slot fld contents tail P
    Linked Progress Time Live Fresh Private Owned Start)
    as (j & after & Later & Limit & Span & V & Own & Next).
  exists j,after. split; [|exact (conj Span (conj V (conj Own Next)))].
  assert (j <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next). lia.
Qed.

Definition first_mutex_request k unlock sid slot := IpcMutexComposition.mutex_request k unlock sid slot
  (IpcApply.apply_temps sid (Vptr slot Ptrofs.zero) 1).

Theorem progress_mutex_request points program run n cut pid parent ep b base k unlock sid P :
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut ->
  cut n -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j slot after, (n < j)%nat /\ cut j /\ private_span run pid n j /\ slot <> b /\ Mem.valid_block (m_dry after) b /\
    (Ipc.batch_at Tsh (mutex_batch unlock) (Vptr slot Ptrofs.zero) * (P * TT))%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (first_mutex_request k unlock sid slot) (at_state run j).
Proof.
  intros Linked Progress Time Live Private Owned Start.
  destruct (progress_mutex_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Progress Time Live Private Owned Start)
    as (t & slot & stack & T & CT & L1 & Fresh & V & Own & Entry).
  destruct (progress_mutex_field _ _ _ _ _ _ _ _ _ _ k unlock sid slot Number _
    (Ssequence (IpcMutexEntry.write_change unlock Delta)
      (Ssequence (IpcMutexEntry.write_change unlock Flags) IpcMutexEntry.after_fields)) _
    Linked Progress CT V Fresh Private Own Entry) as (u & num & U & CU & L2 & VN & Num & Next).
  destruct (progress_mutex_field _ _ _ u cut _ _ _ _ _ k unlock sid slot Delta _
    (Ssequence (IpcMutexEntry.write_change unlock Flags) IpcMutexEntry.after_fields) _
    Linked Progress CU VN Fresh Private Num Next) as (v & delta & D & CD & L3 & VD & Op & More).
  destruct (progress_mutex_field _ _ _ v cut _ _ _ _ _ k unlock sid slot Flags _ IpcMutexEntry.after_fields _
    Linked Progress CD VD Fresh Private Op More) as (w & after & W & CW & L4 & VA & Initialized & Done).
  destruct (progress_path _ _ _ _ _ _ w _ _ _ _ _ Progress CW
    (mutex_apply_path program k unlock sid slot Linked) Done) as (z & Z & CZ & L5 & Apply).
  destruct (progress_path _ _ _ _ _ _ z _ _ _ _ _ Progress CZ
    (IpcApply.apply_request_path program (mutex_cont k unlock sid slot) sid (Vptr slot Ptrofs.zero) 1 Linked I) Apply)
    as (j & J & CJ & L6 & Request).
  exists j, slot, after. split; [lia|]. split; [exact CJ|]. split.
  { exact (span_join _ _ _ _ _ L1 (span_join _ _ _ _ _ L2 (span_join _ _ _ _ _ L3
      (span_join _ _ _ _ _ L4 (span_join _ _ _ _ _ L5 L6))))). }
  split; [exact Fresh|]. split; [exact VA|]. split; [|exact Request].
  unfold mutex_cell in Initialized. rewrite VST.msl.seplog.sepcon_assoc in Initialized. destruct unlock; exact Initialized.
Qed.

Theorem bounded_mutex_request points program call run n stop pid parent ep b base k unlock sid P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j slot after, (n < j < stop)%nat /\ private_span run pid n j /\ slot <> b /\ Mem.valid_block (m_dry after) b /\
    (Ipc.batch_at Tsh (mutex_batch unlock) (Vptr slot Ptrofs.zero) * (P * TT))%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (first_mutex_request k unlock sid slot) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Private Owned Start.
  pose proof (worker_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  destruct (progress_mutex_request points program run n (fun t => (t <= stop)%nat) pid parent ep b base k unlock sid P
    Linked Progress Time Live Private Owned Start)
    as (j & slot & stack & Later & Limit & Span & Fresh & V & Own & Next).
  exists j,slot,stack. split; [|exact (conj Span (conj Fresh (conj V (conj Own Next))))].
  assert (j <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next). lia.
Qed.
