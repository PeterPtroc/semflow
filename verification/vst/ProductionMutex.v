From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl IpcMutexEntry ProcessCore ProcessSequential ProductionApply ProductionControl
  ProductionExecution ProductionFairSemop ProductionMutexEntry ProductionParent ProductionPrivateProgress ProductionPrivateSteps ProductionSemop ProductionStartupFrame ProductionWorkerBound SysV.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack Ipc IpcApply IpcMutexReturn ProcessStackView
  ProductionComposition ProductionDiagnostics ProgramLink SemopMemory WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation slots := IpcMutexReturn.stack_slots.
Local Notation received := IpcMutexReturn.mutex_value.

Theorem progress_mutex_return points program run n cut pid parent eb eo b base k unlock sid slot P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut ->
  cut n -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> slot <> b -> private_to b R ->
  (batch_frame slot (mutex_batch unlock) eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (mutex_cont k unlock sid slot)) (at_state run n) ->
  exists j after, (n < j)%nat /\ cut j /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run j).
Proof.
  intros ep R Linked Progress Time Live Caller Fresh Private Owned Start.
  assert (Path : control_path (globalenv program) (Returnstate (Vint Int.zero) (mutex_cont k unlock sid slot))
    (received k unlock sid slot Int.zero)).
  { unfold mutex_cont, received. next_control ltac:(apply ClightLocal.step_returnstate).
    next_control ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl. }
  destruct (progress_path _ _ _ _ _ _ _ _ _ _ _ _ Progress Time Path Start) as (t & Order & CutBefore & BeforeSpan & At).
  assert (Release : private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (received k unlock sid slot Int.zero))
    (owned_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) k) R)).
  { eapply framed_effect_contract; [intro; now split|intro; now split|
      exact (batch_frame_private _ _ (mutex_batch unlock) eb eo P Fresh Private)|exact Owned|].
    intros bytes jm view Sync Own. unfold batch_frame in Own. rewrite VST.msl.seplog.sepcon_assoc in Own.
    assert (Stack : (ConfigOwned.owned (slots slot) * (R * TT))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. apply VST.msl.seplog.sepcon_derives;
        [apply IpcMutexReturn.batch_owns_stack|apply VST.msl.seplog.derives_refl]. }
    destruct (ConfigReadStack.free_owned_stack (slots slot) jm _ ltac:(repeat constructor; cbn; lia) Stack)
      as (after & Free & _ & _ & Post).
    assert (Outside : Forall (fun range => fst (fst range) <> shared_block (shared_view b bytes))
      (map ConfigReadStack.stack_range (slots slot))) by (repeat constructor; assumption).
    pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Outside Free Sync) as Current.
    exists after. split; [|exact (conj Current Post)].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
    pose proof IpcMutexReturn.linked_mutex_ranges as Layout. rewrite Linked in Layout.
    assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
    rewrite <- Call at 2. unfold received, IpcMutexEntry.mutex_return.
    eapply ClightLocal.step_return_1 with (v := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss|now destruct unlock|now rewrite Layout]. }
  destruct (Progress _ _ _ _ _ _ CutBefore At
    ltac:(apply edit_source; intro m; apply stack_return; destruct unlock; intro Eq; discriminate Eq) Release) as (j & Later & CutLater & StoreSpan & after & Next & Frame & Valid).
  exists (S j), after. split; [lia|]. split; [exact CutLater|]. split; [exact (span_join _ _ _ _ _ BeforeSpan StoreSpan)|exact (conj (Valid Live) (conj Frame Next))].
Qed.

Theorem bounded_mutex_return points program call run n stop pid parent eb eo b base k unlock sid slot P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> slot <> b -> private_to b R ->
  (batch_frame slot (mutex_batch unlock) eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (mutex_cont k unlock sid slot)) (at_state run n) ->
  exists j after, (n < j < stop)%nat /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run j).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Fresh Private Owned Start.
  pose proof (worker_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  destruct (progress_mutex_return points program run n (fun t => (t <= stop)%nat) pid parent eb eo b base k unlock sid slot P
    Linked Progress Time Live Caller Fresh Private Owned Start)
    as (j & after & Later & Limit & Span & V & Own & Next).
  exists j,after. split; [|exact (conj Span (conj V (conj Own Next)))].
  assert (j <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next). lia.
Qed.

Local Lemma prepared_mutex points program run n cut pid parent eb eo b base k unlock sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut ->
  cut n -> Mem.valid_block (m_dry base) b -> private_to b R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists u slot stack te, (n < u)%nat /\ cut u /\ private_span run pid n u /\ Mem.valid_block (m_dry stack) b /\
    slot <> b /\ Ipc.request_good (mutex_batch unlock) /\ Forall SemopMemory.delta_fits (mutex_batch unlock) /\
    IpcApply.apply_operands te sid (Vptr slot Ptrofs.zero) (Zlength (mutex_batch unlock)) /\
    (batch_frame slot (mutex_batch unlock) eb eo P * TT)%logic (m_phi stack) /\
    at_control pid parent ep b (m_dry stack) (semop_request (mutex_cont k unlock sid slot) te sid slot (mutex_batch unlock))
      (at_state run u).
Proof.
  intros ep R Linked Progress Time Live Private Owned Start.
  destruct (progress_mutex_request _ _ _ _ _ _ _ _ _ _ k unlock sid R Linked Progress Time Live Private Owned Start)
    as (u & slot & stack & U & CU & Enter & Fresh & V & Frame & Request).
  pose proof (SemopMemory.production_semop_batches_fit Protocol.A 1 ltac:(lia)) as Bounds.
  rewrite Forall_forall in Bounds.
  destruct (Bounds (mutex_batch unlock) ltac:(destruct unlock; cbn; auto)) as (Good & Deltas).
  assert (Len : Zlength (mutex_batch unlock) = 1) by now destruct unlock.
  set (te := IpcApply.apply_temps sid (Vptr slot Ptrofs.zero) 1) in *.
  assert (Params : IpcApply.apply_operands te sid (Vptr slot Ptrofs.zero) (Zlength (mutex_batch unlock))).
  { rewrite Len. unfold te, IpcApply.apply_operands, IpcApply.apply_temps. repeat split;
      repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity. }
  assert (At : at_control pid parent ep b (m_dry stack)
    (semop_request (mutex_cont k unlock sid slot) te sid slot (mutex_batch unlock)) (at_state run u)).
  { unfold semop_request. rewrite Len. exact Request. }
  rewrite <- VST.msl.seplog.sepcon_assoc in Frame.
  exists u,slot,stack,te. exact (conj U (conj CU (conj Enter (conj V (conj Fresh (conj Good
    (conj Deltas (conj Params (conj Frame At))))))))).
Qed.

Theorem progress_mutex points program run n cut pid parent eb eo b base k unlock sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut ->
  (forall u slot stack te, (n < u)%nat -> cut u -> private_span run pid n u -> Mem.valid_block (m_dry stack) b ->
    slot <> b -> Ipc.request_good (mutex_batch unlock) -> Forall SemopMemory.delta_fits (mutex_batch unlock) ->
    IpcApply.apply_operands te sid (Vptr slot Ptrofs.zero) (Zlength (mutex_batch unlock)) ->
    (batch_frame slot (mutex_batch unlock) eb eo P * TT)%logic (m_phi stack) ->
    at_control pid parent ep b (m_dry stack) (semop_request (mutex_cont k unlock sid slot) te sid slot (mutex_batch unlock))
      (at_state run u) ->
    exists j v after, (u <= j < v)%nat /\ cut v /\ batch_event run j pid sid (mutex_batch unlock) Committed /\
      private_span run pid u j /\ private_span run pid (S j) v /\ Mem.valid_block (m_dry after) b /\
      (batch_frame slot (mutex_batch unlock) eb eo P * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (mutex_cont k unlock sid slot)) (at_state run v)) ->
  cut n -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j t after, (n < j < t)%nat /\ cut t /\ batch_event run j pid sid (mutex_batch unlock) Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Progress Apply Time Live Caller Err Private Owned Start.
  destruct (prepared_mutex _ _ _ _ _ pid parent eb eo b base k unlock sid P Linked Progress Time Live Private Owned Start)
    as (u & slot & stack & te & U & CU & Enter & V & Fresh & Good & Deltas & Params & Frame & At).
  destruct (Apply u slot stack te U CU Enter V Fresh Good Deltas Params Frame At)
    as (j & v & written & J & W & Event & Left & Right & Valid & Cells & Returned).
  destruct (progress_mutex_return _ _ _ v cut pid parent eb eo b written k unlock sid slot P
    Linked Progress W Valid Caller Fresh Private Cells Returned) as (t & after & Order & CT & Exit & Post).
  exists j, t, after. split; [lia|]. exact (conj CT (conj Event
    (conj (span_join _ _ _ _ _ Enter Left) (conj (span_join _ _ _ _ _ Right Exit) Post)))).
Qed.

Theorem deadline_mutex points program call run n stop pid parent eb eo b base k unlock sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j, (n < j <= stop)%nat /\ batch_event run j pid sid (mutex_batch unlock) Committed /\ private_span run pid n j /\
    after_commit run pid j (fun t => exists after, Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err Private Owned Start.
  pose proof (deadline_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  destruct (prepared_mutex _ _ _ _ _ pid parent eb eo b base k unlock sid P Linked Progress Time Live Private Owned Start)
    as (u & slot & stack & te & U & CU & Enter & V & Fresh & Good & Deltas & Params & Frame & At).
  destruct (deadline_apply_loop _ _ _ _ u stop pid parent eb eo b stack (mutex_cont k unlock sid slot) te sid slot
    (mutex_batch unlock) P Linked Exec Healthy CU End V Fresh Err Private Good Deltas I Params Frame At)
    as (j & J & Event & Left & Resume).
  exists j. split; [lia|]. split; [exact Event|]. split; [exact (span_join _ _ _ _ _ Enter Left)|].
  intros limit Later Done. destruct (Resume limit Later Done) as (v & W & Right & written & Valid & Cells & Returned).
  destruct (progress_mutex_return _ _ _ v _ pid parent eb eo b written k unlock sid slot P Linked
    (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy Done) (proj2 W) Valid Caller Fresh Private Cells Returned)
    as (t & after & Order & CT & Exit & Post).
  exists t. split; [lia|]. split; [exact (span_join _ _ _ _ _ Right Exit)|]. exists after. exact Post.
Qed.

Theorem bounded_mutex points program call run n stop pid parent eb eo b base k unlock sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j t after, (n < j < t)%nat /\ (t < stop)%nat /\ batch_event run j pid sid (mutex_batch unlock) Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err Private Owned Start.
  destruct (deadline_mutex _ _ _ _ n stop pid parent eb eo b base k unlock sid P Linked Exec Healthy
    Time (or_introl End) Live Caller Err Private Owned Start)
    as (j & J & Event & Left & Resume).
  assert (j <> stop) by (intro Eq; subst j; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (t & T & Right & after & V & Own & Next).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact Next).
  exists j,t,after. split; [lia|]. split; [lia|exact (conj Event (conj Left (conj Right (conj V (conj Own Next)))))].
Qed.

Theorem fair_mutex points program call run n eb eo b base k unlock sid P :
  let pid := root_pid call in let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  private_set run pid n sid -> (Memdata.align_chunk Mint32 | Ptrofs.unsigned eo)%Z -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> private_to b R -> (R * TT)%logic (m_phi base) ->
  at_control pid None ep b (m_dry base) (at_mutex k unlock sid) (at_state run n) ->
  exists j t after, (n < j < t)%nat /\ batch_event run j pid sid (mutex_batch unlock) Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid None ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros pid ep R Linked Exec Allowed Healthy Sets Align Live Caller Err Private Owned Start.
  pose proof (root_private_progress points program call run Linked Exec (proj1 Allowed) Healthy) as Progress.
  destruct (progress_mutex _ _ _ n _ pid None eb eo b base k unlock sid P Linked Progress
    ltac:(intros u slot stack te U _ Enter V Fresh Good Deltas Params Frame At;
      destruct (fair_apply_loop _ _ _ _ u eb eo b stack (mutex_cont k unlock sid slot) te sid slot (mutex_batch unlock) P
      Linked Exec Allowed Healthy (private_set_suffix run pid n u sid Sets ltac:(lia) Enter) Align V Fresh Err Private
      Good Deltas I Params Frame At) as (j & v & written & J & Post); exists j,v,written; exact (conj J (conj I Post))) I Live Caller Err Private Owned Start) as (j & t & after & Times & _ & Post).
  - exists j,t,after. exact (conj Times Post).
Qed.
