From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSequential ProductionApply ProductionControl
  ProductionExecution ProductionMutexEntry ProductionParent ProductionFairSemop ProductionPrivateProgress ProductionPrivateSteps ProductionSemop ProductionStartupFrame ProductionWorkerBound SysV.
From SemFlow Require ClightLocal ConfigOwned ConfigReadStack Ipc IpcApply IpcClight IpcMutexEntry ProcessStackView
  ProductionComposition ProductionDiagnostics ProgramLink SemopMemory WorkerSpawnResources WritevMemory.

#[local] Existing Instance Ipc.CompSpecs.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero) (only parsing).

Definition batch_progress program ext call run pid (parent : option positive) (eb : block) eo n sid (cut : nat -> Prop) :=
  (exists stop, cut = (fun t => (t <= stop)%nat) /\ ~ running_at pid (at_state run stop)) \/
  (cut = (fun _ => True) /\ pid = root_pid call /\ parent = None /\ allowed_schedule program ext call run /\
    private_set run pid n sid /\ (Memdata.align_chunk Mint32 | Ptrofs.unsigned eo)).

Lemma batch_private_progress points program call run pid parent eb eo n sid cut :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  batch_progress program (linux points) call run pid parent eb eo n sid cut ->
  private_progress program (linux points) run pid parent cut.
Proof.
  intros Linked Exec Healthy [(stop & -> & End)|(-> & -> & -> & Allowed & _)].
  - exact (worker_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End).
  - exact (root_private_progress _ _ _ _ Linked Exec (proj1 Allowed) Healthy).
Qed.

Lemma batch_suffix program ext call run pid parent eb eo n sid cut t :
  batch_progress program ext call run pid parent eb eo n sid cut -> (n <= t)%nat -> private_span run pid n t ->
  batch_progress program ext call run pid parent eb eo t sid cut.
Proof.
  intros [End|(Eq & Root & Parent & Allowed & Sets & Align)] Time Span; [now left|].
  right. exact (conj Eq (conj Root (conj Parent (conj Allowed (conj (private_set_suffix _ _ _ _ _ Sets Time Span) Align))))).
Qed.

(* Contiguous private initializers are not atomic. Each store uses the
   refreshed memory at its own selected step, with the original frame. *)
Definition write_list {A} (write : A -> statement) (fields : list A) tail :=
  fold_right (fun field rest => Ssequence (write field) rest) tail fields.

Theorem progress_private_writes {A B : Type} points program run (cut : nat -> Prop) pid parent ep b f k ve te
    (write : A -> statement) (advance : B -> A -> B) (cell : B -> mpred) P :
  ProgramLink.linked = Some program -> private_progress program (linux points) run pid parent cut -> private_to b P -> (forall c, private_to b (cell c)) ->
  (forall field rest m, stack_edit (globalenv program) (State f (write field) (Kseq rest k) ve te m)) ->
  (forall bytes jm field c rest, let view := Some (shared_view b bytes) in
    import_shared view (m_dry jm) = Some (m_dry jm) -> (cell c * (P * TT))%logic (m_phi jm) ->
    exists after, ordinary_view_step (globalenv program)
      (State f (write field) (Kseq rest k) ve te (m_dry jm), view) E0
      (State f Sskip (Kseq rest k) ve te (m_dry after), view) /\
      import_shared view (m_dry after) = Some (m_dry after) /\ (cell (advance c field) * (P * TT))%logic (m_phi after)) ->
  forall fields tail n base contents, cut n -> Mem.valid_block (m_dry base) b ->
    (cell contents * (P * TT))%logic (m_phi base) ->
    at_control pid parent ep b (m_dry base) (State f (write_list write fields tail) k ve te) (at_state run n) ->
    exists j after, (n <= j)%nat /\ cut j /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\
      (cell (fold_left advance fields contents) * (P * TT))%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (State f tail k ve te) (at_state run j).
Proof.
  intros Linked Progress Private Outside Edit Write fields tail.
  induction fields as [|field fields IH]; intros n base c Time Live Owned Start.
  - exists n, base. split; [lia|]. split; [exact Time|]. split; [intros j e Bounds; lia|exact (conj Live (conj Owned Start))].
  - set (rest := write_list write fields tail).
    assert (Before : control_path (globalenv program) (State f (Ssequence (write field) rest) k ve te)
      (State f (write field) (Kseq rest k) ve te)).
    { next_control ltac:(apply ClightLocal.step_seq). constructor. }
    destruct (progress_path _ _ _ _ _ _ n _ _ _ _ _ Progress Time Before Start) as (u & U & C1 & L1 & At).
    assert (Store : private_step program (linux points) pid
      (at_control pid parent ep b (m_dry base) (State f (write field) (Kseq rest k) ve te))
      (owned_control pid parent ep b (m_dry base) (State f Sskip (Kseq rest k) ve te) (cell (advance c field) * P)%logic)).
    { rewrite <- VST.msl.seplog.sepcon_assoc in Owned.
      eapply framed_effect_contract with (P := (cell c * P)%logic); [intro; now split|intro; now split| |exact Owned|].
      - intro bytes. apply WorkerSpawnResources.sepcon_private; [apply Outside|apply Private].
      - intros bytes jm view Sync Own. rewrite VST.msl.seplog.sepcon_assoc in Own.
        destruct (Write bytes jm field c rest Sync Own) as (after & Step & Current & Post).
        exists after. split; [exact Step|]. split; [exact Current|]. now rewrite VST.msl.seplog.sepcon_assoc. }
    destruct (Progress _ _ _ _ _ _ C1 At (edit_source _ _ _ _ _ _ _ (Edit field rest)) Store) as (v & V & C2 & L2 & next & Next & Frame & Valid).
    assert (After : control_path (globalenv program) (State f Sskip (Kseq rest k) ve te) (State f rest k ve te)).
    { next_control ltac:(apply ClightLocal.step_skip_seq). constructor. }
    destruct (progress_path _ _ _ _ _ _ (S v) _ _ _ _ _ Progress C2 After Next)
      as (t & T & C3 & L3 & Ready). rewrite VST.msl.seplog.sepcon_assoc in Frame.
    destruct (IH t next _ C3 (Valid Live) Frame Ready) as (j & after & J & C4 & L4 & Post).
    exists j, after. split; [lia|]. split; [exact C4|]. split; [|exact Post].
    exact (span_join _ _ _ _ _ L1 (span_join _ _ _ _ _ L2 (span_join _ _ _ _ _ L3 L4))).
Qed.

Theorem bounded_private_writes {A B : Type} points program call run stop pid parent ep b f k ve te
    (write : A -> statement) (advance : B -> A -> B) (cell : B -> mpred) P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> private_to b P -> (forall c, private_to b (cell c)) ->
  (forall field rest m, stack_edit (globalenv program) (State f (write field) (Kseq rest k) ve te m)) ->
  (forall bytes jm field c rest, let view := Some (shared_view b bytes) in
    import_shared view (m_dry jm) = Some (m_dry jm) -> (cell c * (P * TT))%logic (m_phi jm) ->
    exists after, ordinary_view_step (globalenv program)
      (State f (write field) (Kseq rest k) ve te (m_dry jm), view) E0
      (State f Sskip (Kseq rest k) ve te (m_dry after), view) /\
      import_shared view (m_dry after) = Some (m_dry after) /\ (cell (advance c field) * (P * TT))%logic (m_phi after)) ->
  forall fields tail n base contents, (n <= stop)%nat -> Mem.valid_block (m_dry base) b ->
    (cell contents * (P * TT))%logic (m_phi base) ->
    at_control pid parent ep b (m_dry base) (State f (write_list write fields tail) k ve te) (at_state run n) ->
    exists j after, (n <= j < stop)%nat /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\
      (cell (fold_left advance fields contents) * (P * TT))%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (State f tail k ve te) (at_state run j).
Proof.
  intros Linked Exec Healthy End Private Outside Edit Write fields tail n base contents Time Live Frame Start.
  destruct (progress_private_writes points program run (fun t => (t <= stop)%nat) pid parent ep b f k ve te write advance cell P
    Linked (worker_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) Private Outside Edit Write fields tail n base contents Time Live Frame Start)
    as (j & after & Later & Limit & Span & V & Own & Next).
  exists j,after. split; [|exact (conj Span (conj V (conj Own Next)))].
  assert (j <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next). lia.
Qed.

Definition batch_caller f ve te k := Kcall (Some IpcClight._t'1) f ve te (Kseq IpcMutexEntry.mutex_return k).
Definition batch_value f ve te k := State f IpcMutexEntry.mutex_return k ve (PTree.set IpcClight._t'1 (Vint Int.zero) te).
Definition slots slot bytes := [ConfigOwned.id_allocation slot bytes].

Theorem progress_array_entry points program run n (cut : nat -> Prop) pid parent ep b base k f args ve te ty P :
  ProgramLink.linked = Some program -> cut n -> private_progress program (linux points) run pid parent cut -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  (forall jm, (P * TT)%logic (m_phi jm) -> exists stack slot,
    function_entry2 (globalenv program) f args (m_dry jm) (ve slot) te (m_dry stack) /\
    ~ Mem.valid_block (m_dry jm) slot /\ (data_at_ Tsh ty (ptr slot) * (P * TT))%logic (m_phi stack)) ->
  at_control pid parent ep b (m_dry base) (Callstate (Ctypes.Internal f) args k) (at_state run n) ->
  exists j slot stack, (n < j)%nat /\ cut j /\ private_span run pid n j /\ slot <> b /\ Mem.valid_block (m_dry stack) b /\
    (data_at_ Tsh ty (ptr slot) * (P * TT))%logic (m_phi stack) /\
    at_control pid parent ep b (m_dry stack) (State f (fn_body f) k (ve slot) te) (at_state run j).
Proof.
  intros Linked Time Progress Live Private Owned Allocate Start.
  assert (Entry : private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (Callstate (Ctypes.Internal f) args k))
    (fun s => exists slot, slot <> b /\ owned_control pid parent ep b (m_dry base)
      (State f (fn_body f) k (ve slot) te) (data_at_ Tsh ty (ptr slot) * P)%logic s)).
  { eapply indexed_framed_effect with (Q := fun slot => (data_at_ Tsh ty (ptr slot) * P)%logic);
      [intro; now split|intros x m; now split|exact Private|exact Owned|].
    intros bytes jm view Sync Own Blocks. destruct (Allocate jm Own) as (stack & slot & Enter & Fresh & Frame).
    assert (Valid : Mem.valid_block (m_dry jm) b) by (unfold Mem.valid_block; now rewrite Blocks).
    assert (Current : import_shared view (m_dry stack) = Some (m_dry stack)).
    { inversion Enter; subst. eapply ProcessStackView.stack_allocation_preserves_view; eassumption. }
    exists slot, stack. split; [congruence|]. split.
    - apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
      exact (ClightLocal.step_internal_function _ _ _ _ _ _ _ _ Enter).
    - split; [exact Current|]. now rewrite VST.msl.seplog.sepcon_assoc. }
  destruct (Progress _ _ _ _ _ _ Time Start ltac:(apply edit_source; intros m fresh a H Bad; exact Bad) Entry) as (j & Later & Limit & Span & slot & Fresh & stack & Next & Frame & Valid).
  rewrite VST.msl.seplog.sepcon_assoc in Frame.
  exists (S j), slot, stack. split; [lia|]. split; [exact Limit|]. split; [exact Span|exact (conj Fresh (conj (Valid Live) (conj Frame Next)))].
Qed.

Theorem bounded_array_entry points program call run n stop pid parent ep b base k f args ve te ty P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  (forall jm, (P * TT)%logic (m_phi jm) -> exists stack slot,
    function_entry2 (globalenv program) f args (m_dry jm) (ve slot) te (m_dry stack) /\
    ~ Mem.valid_block (m_dry jm) slot /\ (data_at_ Tsh ty (ptr slot) * (P * TT))%logic (m_phi stack)) ->
  at_control pid parent ep b (m_dry base) (Callstate (Ctypes.Internal f) args k) (at_state run n) ->
  exists j slot stack, (n < j <= stop)%nat /\ private_span run pid n j /\ slot <> b /\ Mem.valid_block (m_dry stack) b /\
    (data_at_ Tsh ty (ptr slot) * (P * TT))%logic (m_phi stack) /\
    at_control pid parent ep b (m_dry stack) (State f (fn_body f) k (ve slot) te) (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Live Private Owned Allocate Start.
  destruct (progress_array_entry points program run n (fun t => (t <= stop)%nat) pid parent ep b base k f args ve te ty P
    Linked Time (worker_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) Live Private Owned Allocate Start)
    as (j & slot & stack & Later & Limit & Post).
  exists j,slot,stack. split; [lia|exact Post].
Qed.

(* All wrappers return the result of apply and free one private array. *)
Theorem progress_batch_return points program run n (cut : nat -> Prop) pid parent eb eo b base k f ve te slot bytes batch P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> cut n -> private_progress program (linux points) run pid parent cut -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> slot <> b -> private_to b R -> 0 < bytes -> below_main f -> fn_return f = tint ->
  blocks_of_env (globalenv program) ve = map ConfigReadStack.stack_range (slots slot bytes) ->
  VST.msl.seplog.derives (Ipc.batch_at Tsh batch (ptr slot)) (ConfigOwned.owned (slots slot bytes)) ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (batch_caller f ve te k)) (at_state run n) ->
  exists j after, (n < j)%nat /\ cut j /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run j).
Proof.
  intros ep R Linked Time Progress Live Caller Fresh Private Positive Below TypeOf Layout Owns Owned Start.
  assert (Path : control_path (globalenv program) (Returnstate (Vint Int.zero) (batch_caller f ve te k))
    (batch_value f ve te k)).
  { unfold batch_caller, batch_value. next_control ltac:(apply ClightLocal.step_returnstate).
    next_control ltac:(apply ClightLocal.step_skip_seq). constructor. }
  destruct (progress_path _ _ _ _ _ _ n _ _ _ _ _ Progress Time Path Start) as (t & T & C1 & BeforeSpan & At).
  assert (Release : private_step program (linux points) pid
    (at_control pid parent ep b (m_dry base) (batch_value f ve te k))
    (owned_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) k) R)).
  { eapply framed_effect_contract; [intro; now split|intro; now split|
      exact (batch_frame_private _ _ batch eb eo P Fresh Private)|exact Owned|].
    intros bytes' jm view Sync Own. unfold batch_frame in Own. rewrite VST.msl.seplog.sepcon_assoc in Own.
    assert (Stack : (ConfigOwned.owned (slots slot bytes) * (R * TT))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Own]. apply VST.msl.seplog.sepcon_derives;
        [exact Owns|apply VST.msl.seplog.derives_refl]. }
    destruct (ConfigReadStack.free_owned_stack (slots slot bytes) jm _ ltac:(repeat constructor; cbn; lia) Stack)
      as (after & Free & _ & _ & Post).
    assert (Outside : Forall (fun range => fst (fst range) <> shared_block (shared_view b bytes'))
      (map ConfigReadStack.stack_range (slots slot bytes))) by (repeat constructor; assumption).
    pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Outside Free Sync) as Current.
    exists after. split; [|exact (conj Current Post)].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
    assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
    rewrite <- Call at 2. unfold batch_value, IpcMutexEntry.mutex_return.
    eapply ClightLocal.step_return_1 with (v := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss|now rewrite TypeOf|now rewrite Layout]. }
  destruct (Progress _ _ _ _ _ _ C1 At ltac:(apply edit_source; intro m; apply stack_return; exact Below) Release) as (j & Later & C2 & StoreSpan & after & Next & Frame & Valid).
  exists (S j), after. split; [lia|]. split; [exact C2|]. split; [exact (span_join _ _ _ _ _ BeforeSpan StoreSpan)|exact (conj (Valid Live) (conj Frame Next))].
Qed.

Theorem bounded_batch_return points program call run n stop pid parent eb eo b base k f ve te slot bytes batch P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> slot <> b -> private_to b R -> 0 < bytes -> below_main f -> fn_return f = tint ->
  blocks_of_env (globalenv program) ve = map ConfigReadStack.stack_range (slots slot bytes) ->
  VST.msl.seplog.derives (Ipc.batch_at Tsh batch (ptr slot)) (ConfigOwned.owned (slots slot bytes)) ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (batch_caller f ve te k)) (at_state run n) ->
  exists j after, (n < j < stop)%nat /\ private_span run pid n j /\ Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run j).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Fresh Private Positive Below TypeOf Layout Owns Owned Start.
  destruct (progress_batch_return points program run n (fun t => (t <= stop)%nat) pid parent eb eo b base k f ve te slot bytes batch P
    Linked Time (worker_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) Live Caller Fresh Private Positive Below TypeOf Layout Owns Owned Start)
    as (j & after & Later & Limit & Span & V & Own & Next).
  exists j,after. split; [|exact (conj Span (conj V (conj Own Next)))].
  assert (j <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next). lia.
Qed.

Theorem progress_batch_apply points program call run n (cut : nat -> Prop) pid parent eb eo b base k f ve te slot bytes batch sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  cut n -> batch_progress program (linux points) call run pid parent eb eo n sid cut -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> slot <> b -> eb <> b -> private_to b R -> 0 < bytes -> below_main f -> fn_return f = tint ->
  blocks_of_env (globalenv program) ve = map ConfigReadStack.stack_range (slots slot bytes) ->
  VST.msl.seplog.derives (Ipc.batch_at Tsh batch (ptr slot)) (ConfigOwned.owned (slots slot bytes)) ->
  Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (Ipc.batch_at Tsh batch (ptr slot) * (R * TT))%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base)
    (IpcApply.at_ipc_apply (batch_caller f ve te k) sid (ptr slot) (Zlength batch)) (at_state run n) ->
  exists j t after, (n <= j < t)%nat /\ cut t /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time Mode Live Caller Fresh Err Private Positive Below TypeOf Layout Owns Good Deltas Frame Start.
  pose proof (batch_private_progress _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Mode) as Progress.
  set (cont := batch_caller f ve te k) in *.
  destruct (progress_path _ _ _ _ _ _ n _ _ _ _ _ Progress Time
    (IpcApply.apply_request_path program cont sid (ptr slot) (Zlength batch) Linked I) Start) as (u & U & Cu & Enter & Request).
  set (regs := IpcApply.apply_temps sid (ptr slot) (Zlength batch)) in *.
  assert (Params : IpcApply.apply_operands regs sid (ptr slot) (Zlength batch)).
  { unfold regs, IpcApply.apply_operands, IpcApply.apply_temps. repeat split;
      repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity. }
  rewrite <- VST.msl.seplog.sepcon_assoc in Frame.
  assert (Apply : exists j v written, (u <= j < v)%nat /\ cut v /\ batch_event run j pid sid batch Committed /\
    private_span run pid u j /\ private_span run pid (S j) v /\ Mem.valid_block (m_dry written) b /\
    (batch_frame slot batch eb eo P * TT)%logic (m_phi written) /\
    at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.zero) cont) (at_state run v)).
  { destruct Mode as [(stop & -> & End)|(-> & -> & -> & Allowed & Sets & Align)].
    - destruct (bounded_apply_loop _ _ _ _ u stop pid parent eb eo b base cont regs sid slot batch P Linked Exec Healthy
        Cu End Live Fresh Err Private Good Deltas I Params Frame Request) as (j & v & written & J & W & Post).
      exists j,v,written. split; [exact J|]. split; [lia|exact Post].
    - destruct (fair_apply_loop _ _ _ _ u eb eo b base cont regs sid slot batch P Linked Exec Allowed Healthy
        (private_set_suffix _ _ _ _ _ Sets U Enter) Align Live Fresh Err Private Good Deltas I Params Frame Request)
        as (j & v & written & J & Post). exists j,v,written. exact (conj J (conj I Post)). }
  destruct Apply as (j & v & written & J & W & Event & Left & Right & Valid & Cells & Returned).
  destruct (progress_batch_return points program run v cut pid parent eb eo b written k f ve te slot bytes batch P
    Linked W Progress Valid Caller Fresh Private Positive Below TypeOf Layout Owns Cells Returned)
    as (t & after & Order & Limit & Exit & Post).
  exists j, t, after. split; [lia|]. exact (conj Limit (conj Event
    (conj (span_join _ _ _ _ _ Enter Left) (conj (span_join _ _ _ _ _ Right Exit) Post)))).
Qed.

Theorem deadline_batch_apply points program call run n stop pid parent eb eo b base k f ve te slot bytes batch sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> slot <> b -> eb <> b -> private_to b R -> 0 < bytes -> below_main f -> fn_return f = tint ->
  blocks_of_env (globalenv program) ve = map ConfigReadStack.stack_range (slots slot bytes) ->
  VST.msl.seplog.derives (Ipc.batch_at Tsh batch (ptr slot)) (ConfigOwned.owned (slots slot bytes)) ->
  Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (Ipc.batch_at Tsh batch (ptr slot) * (R * TT))%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base)
    (IpcApply.at_ipc_apply (batch_caller f ve te k) sid (ptr slot) (Zlength batch)) (at_state run n) ->
  exists j, (n <= j <= stop)%nat /\ batch_event run j pid sid batch Committed /\ private_span run pid n j /\
    after_commit run pid j (fun t => exists after, Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Fresh Err Private Positive Below TypeOf Layout Owns Good Deltas Frame Start.
  pose proof (deadline_private_progress points program call run pid parent stop Linked Exec Healthy End) as Progress.
  set (cont := batch_caller f ve te k) in *.
  destruct (progress_path _ _ _ _ _ _ n _ _ _ _ _ Progress Time
    (IpcApply.apply_request_path program cont sid (ptr slot) (Zlength batch) Linked I) Start) as (u & U & Cu & Enter & Request).
  set (regs := IpcApply.apply_temps sid (ptr slot) (Zlength batch)) in *.
  assert (Params : IpcApply.apply_operands regs sid (ptr slot) (Zlength batch)).
  { unfold regs, IpcApply.apply_operands, IpcApply.apply_temps. repeat split;
      repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity. }
  rewrite <- VST.msl.seplog.sepcon_assoc in Frame.
  destruct (deadline_apply_loop _ _ _ _ u stop pid parent eb eo b base cont regs sid slot batch P Linked Exec Healthy
    Cu End Live Fresh Err Private Good Deltas I Params Frame Request) as (j & J & Event & Left & Resume).
  exists j. split; [lia|]. split; [exact Event|]. split; [exact (span_join _ _ _ _ _ Enter Left)|].
  intros limit Later Done. destruct (Resume limit Later Done) as (v & W & Right & written & Valid & Cells & Returned).
  destruct (progress_batch_return points program run v (fun t => (t <= limit)%nat) pid parent eb eo b written k f ve te slot bytes batch P
    Linked (proj2 W) (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy Done) Valid Caller Fresh Private Positive Below TypeOf Layout Owns Cells Returned)
    as (t & after & Order & CT & Exit & Post).
  exists t. split; [lia|]. split; [exact (span_join _ _ _ _ _ Right Exit)|]. exists after. exact Post.
Qed.

Theorem bounded_batch_apply points program call run n stop pid parent eb eo b base k f ve te slot bytes batch sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> slot <> b -> eb <> b -> private_to b R -> 0 < bytes -> below_main f -> fn_return f = tint ->
  blocks_of_env (globalenv program) ve = map ConfigReadStack.stack_range (slots slot bytes) ->
  VST.msl.seplog.derives (Ipc.batch_at Tsh batch (ptr slot)) (ConfigOwned.owned (slots slot bytes)) ->
  Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  (Ipc.batch_at Tsh batch (ptr slot) * (R * TT))%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base)
    (IpcApply.at_ipc_apply (batch_caller f ve te k) sid (ptr slot) (Zlength batch)) (at_state run n) ->
  exists j t after, (n <= j < t)%nat /\ (t < stop)%nat /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Fresh Err Private Positive Below TypeOf Layout Owns Good Deltas Frame Start.
  destruct (progress_batch_apply points program call run n (fun t => (t <= stop)%nat) pid parent eb eo b base k f ve te slot bytes batch sid P
    Linked Exec Healthy Time (or_introl (ex_intro _ stop (conj eq_refl End))) Live Caller Fresh Err Private Positive Below TypeOf Layout Owns Good Deltas Frame Start)
    as (j & t & after & Times & Limit & Event & Left & Right & V & Own & Next).
  exists j,t,after. split; [exact Times|]. split; [|exact (conj Event (conj Left (conj Right (conj V (conj Own Next)))))].
  assert (t <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next). lia.
Qed.
