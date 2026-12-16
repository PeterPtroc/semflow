From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import IpcPublishEntry ProcessCore ProductionApply ProductionBatch ProductionControl ProductionExecution
  ProductionMutexEntry ProductionParent ProductionPrivateProgress ProductionFairSemop ProductionPrivateSteps ProductionSemop ProductionStartupFrame ProductionWorkerBound SysV.
From SemFlow Require Ipc IpcPublishReturn ProductionComposition ProductionDiagnostics ProgramLink SemopMemory WorkerSpawnResources.

#[local] Existing Instance Ipc.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ty := IpcPublishEntry.publish_array.
Local Notation body := IpcPublishEntry.publish_body.
Local Notation script := IpcPublishEntry.writes.
Local Notation tail := IpcPublishEntry.after_fields.

(* Both a producer's single permit and the parent's close permits go
   through the same actual two-operation wrapper. *)
Local Lemma prepared_publish points program run n (cut : nat -> Prop) pid parent eb eo b base k sid lane count P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut ->
  cut n -> Mem.valid_block (m_dry base) b -> private_to b R -> 1 <= count <= 8 -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (publish_begin k sid lane count) (at_state run n) ->
  exists w slot ready, (n < w)%nat /\ cut w /\ private_span run pid n w /\ slot <> b /\ Mem.valid_block (m_dry ready) b /\
    (Ipc.batch_at Tsh (publish_batch lane count) (Vptr slot Ptrofs.zero) * (R * TT))%logic (m_phi ready) /\
    at_control pid parent ep b (m_dry ready) (IpcApply.at_ipc_apply
      (batch_caller publish_func (publish_env slot) (publish_regs sid lane count) k) sid (Vptr slot Ptrofs.zero)
      (Zlength (publish_batch lane count))) (at_state run w).
Proof.
  intros ep R Linked Progress Time Live Private Range Owned Start.
  destruct (progress_array_entry _ _ _ n cut _ _ _ _ _ k publish_func _ publish_env (publish_regs sid lane count) ty R
    Linked Time Progress Live Private Owned
    ltac:(intros jm Frame; destruct (IpcPublishEntry.allocate_publish_array program jm sid lane count (R * TT)%logic Linked Frame)
         as (stack & slot & Entry & Fresh & _ & Cells & _); exists stack, slot; exact (conj Entry (conj Fresh Cells))) Start)
    as (u & slot & stack & U & C1 & L1 & Fresh & Valid & Init & Enter).
  set (cell := fun contents => data_at Tsh ty contents (Vptr slot Ptrofs.zero)).
  assert (Outside : forall contents, private_to b (cell contents)).
  { intros c bytes. apply WorkerSpawnResources.data_at_private. intros view [= <-]. exact Fresh. }
  set (write := fun '(second, fld) => IpcPublishEntry.store_field second fld).
  destruct (progress_private_writes _ _ _ cut pid parent ep b publish_func k (publish_env slot) (publish_regs sid lane count)
    write (IpcPublishEntry.advance_contents lane count) cell R Linked Progress Private Outside
    ltac:(intros [second fld] rest m; eapply stack_store with (slot:=slot) (id:=IpcClight._changes);
      [intro Eq; discriminate Eq|apply PTree.gss|
       exact (fun fresh => IpcPublishEntry.eval_publish_lhs program slot (publish_regs sid lane count) fresh second fld Linked)])
    ltac:(intros bytes jm [second fld] c rest view Sync Own;
       destruct (publish_field_store program k sid lane count slot jm (shared_view b bytes) second fld c rest
         (R * TT)%logic Linked Range Fresh Sync Own) as (after & Step & Current & _ & Post);
       exists after; exact (conj Step (conj Current Post)))
    script tail u stack (default_val ty) C1 Valid Init Enter) as (v & ready & V & C2 & L2 & Now & Initialized & Done).
  destruct (progress_path _ _ _ _ _ _ v _ _ _ _ _ Progress C2
    (publish_apply_path program k sid lane count slot Linked) Done) as (w & W & C3 & L3 & Apply).
  assert (Batch : (Ipc.batch_at Tsh (publish_batch lane count) (Vptr slot Ptrofs.zero) * (R * TT))%logic (m_phi ready))
    by (destruct lane; exact Initialized).
  exists w,slot,ready. split; [lia|]. exact (conj C3 (conj (span_join _ _ _ _ _ L1 (span_join _ _ _ _ _ L2 L3))
    (conj Fresh (conj Now (conj Batch Apply))))).
Qed.

Theorem progress_publish points program call run n (cut : nat -> Prop) pid parent eb eo b base k sid lane count P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  cut n -> batch_progress program (linux points) call run pid parent eb eo n sid cut -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> 1 <= count <= 8 -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (publish_begin k sid lane count) (at_state run n) ->
  exists j t after, (n < j < t)%nat /\ cut t /\ batch_event run j pid sid (publish_batch lane count) Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time Mode Live Caller Err Private Range Owned Start.
  pose proof (batch_private_progress _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Mode) as Progress.
  destruct (prepared_publish _ _ _ n _ pid parent eb eo b base k sid lane count P Linked Progress Time Live Private Range Owned Start)
    as (w & slot & ready & W & C3 & Enter & Fresh & Now & Batch & Apply).
  pose proof IpcPublishReturn.linked_publish_ranges as Layout. rewrite Linked in Layout.
  pose proof (SemopMemory.production_semop_batches_fit lane count Range) as Bounds. rewrite Forall_forall in Bounds.
  destruct (Bounds (publish_batch lane count) ltac:(cbn; auto)) as (Good & Deltas).
  destruct (progress_batch_apply _ _ _ _ w cut pid parent eb eo b ready k publish_func (publish_env slot)
    (publish_regs sid lane count) slot 12 (publish_batch lane count) sid P Linked Exec Healthy C3
    (batch_suffix _ _ _ _ _ _ _ _ n _ _ w Mode ltac:(lia) Enter) Now
    Caller Fresh Err Private ltac:(lia) ltac:(intro Eq; discriminate Eq) eq_refl (Layout slot) (IpcPublishReturn.publish_owns_stack lane count slot)
    Good Deltas Batch Apply) as (j & t & after & J & Limit & Event & L4 & Post).
  exists j, t, after. split; [lia|]. exact (conj Limit (conj Event
    (conj (span_join _ _ _ _ _ Enter L4) Post))).
Qed.

Theorem deadline_publish points program call run n stop pid parent eb eo b base k sid lane count P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> 1 <= count <= 8 -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (publish_begin k sid lane count) (at_state run n) ->
  exists j, (n < j <= stop)%nat /\ batch_event run j pid sid (publish_batch lane count) Committed /\ private_span run pid n j /\
    after_commit run pid j (fun t => exists after, Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err Private Range Owned Start.
  pose proof (deadline_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  destruct (prepared_publish _ _ _ n _ pid parent eb eo b base k sid lane count P Linked Progress Time Live Private Range Owned Start)
    as (w & slot & ready & W & C3 & Enter & Fresh & Now & Batch & Apply).
  pose proof IpcPublishReturn.linked_publish_ranges as Layout. rewrite Linked in Layout.
  pose proof (SemopMemory.production_semop_batches_fit lane count Range) as Bounds. rewrite Forall_forall in Bounds.
  destruct (Bounds (publish_batch lane count) ltac:(cbn; auto)) as (Good & Deltas).
  destruct (deadline_batch_apply _ _ _ _ w stop pid parent eb eo b ready k publish_func (publish_env slot)
    (publish_regs sid lane count) slot 12 (publish_batch lane count) sid P Linked Exec Healthy C3 End Now
    Caller Fresh Err Private ltac:(lia) ltac:(intro Eq; discriminate Eq) eq_refl (Layout slot) (IpcPublishReturn.publish_owns_stack lane count slot)
    Good Deltas Batch Apply) as (j & J & Event & L4 & Post).
  exists j. split; [lia|]. exact (conj Event (conj (span_join _ _ _ _ _ Enter L4) Post)).
Qed.

Theorem bounded_publish points program call run n stop pid parent eb eo b base k sid lane count P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> 1 <= count <= 8 -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (publish_begin k sid lane count) (at_state run n) ->
  exists j t after, (n < j < t)%nat /\ (t < stop)%nat /\ batch_event run j pid sid (publish_batch lane count) Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err Private Range Owned Start.
  destruct (progress_publish points program call run n (fun t => (t <= stop)%nat) pid parent eb eo b base k sid lane count P
    Linked Exec Healthy Time (or_introl (ex_intro _ stop (conj eq_refl End))) Live Caller Err Private Range Owned Start)
    as (j & t & after & Times & Limit & Event & Left & Right & V & Own & Next).
  exists j,t,after. split; [exact Times|]. split; [|exact (conj Event (conj Left (conj Right (conj V (conj Own Next)))))].
  assert (t <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next). lia.
Qed.
