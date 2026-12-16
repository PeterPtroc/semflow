From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionApply.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From Coq Require Import Relation_Operators.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl IpcMutexEntry ProcessCore ProcessSequential ProductionCommitSpan ProductionConsumerBegin
  ProductionConsumerLoop ProductionControl ProductionExecution ProductionLockedView ProductionMutex ProductionMutexEntry ProductionParent
  ProductionPrivateSteps ProductionReap ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSharedPath ProductionSpawn
  ProductionTraceCall ProductionWorkerBound ProductionWorkerDispatch SysV WorkerClight.
From SemFlow Require Buffer ClightLocal ConfigActors ConfigOwned ConfigReadStack ConfigTask Input MainClose MainCloseFlag
  BufferCheckExecution ProcessStackView ProductionBufferAppend ProductionBufferCheck ProductionBufferGet ProductionComposition
  ProductionDiagnostics ProductionTraceFields ProgramLink TraceCall TraceLockedEntry TraceRecordWrite
  TraceUnlock WorkerGet WorkerSpawnResources WritevMemory.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation consume := WorkerGet.consume_code.

Definition closed_load b a m := Mem.load Mbool m b (784 + ConfigTask.lane_index (lane a)) = Some (Vint Int.one).
Local Definition flag_expr := Ederef (Ebinop Cop.Oadd
  (Efield (Ederef (Etempvar _t'23 (tptr MainClose.t_shared)) MainClose.t_shared) _closed (tarray tbool 2))
  (Etempvar _type tint) (tptr tbool)) tbool.
Local Definition protocol_error := match get_test with Sifthenelse _ (Ssequence _ err) _ => err | _ => Sskip end.
Local Definition close_return := Sreturn (Some (Etempvar _t'3 tint)).
Local Definition close_cont k := Kseq protocol_error (Kseq get_work (get_loop_cont k)).
Definition unlock_cont k x te := Kcall (Some _t'3) consume (consumer_env x) te (Kseq close_return (close_cont k)).
Definition close_regs te b sid := PTree.set _t'25 (Vint sid) (PTree.set _t'24 (Vint Int.one)
  (PTree.set _t'23 (ptr b) (PTree.set _t'5 (Vint Int.zero) te))).
Local Definition returning k x te := State consume close_return (close_cont k) (consumer_env x)
  (PTree.set _t'3 (Vint Int.zero) te).
Local Definition slots x := [ConfigOwned.id_allocation x 24].

Local Lemma close_shape : get_test = Sifthenelse (Eunop Cop.Onotbool (Etempvar _t'5 tbool) tint)
  (Ssequence (Ssequence (Sset _t'23 TraceLockedEntry.run_shared_expr)
    (Ssequence (Sset _t'24 flag_expr) (Sifthenelse (Etempvar _t'24 tbool)
      (Ssequence (Ssequence (Sset _t'25 TraceCall.semid_expr)
        (Scall (Some _t'3) (Evar _ipc_unlock (Tfunction [tint] tint cc_default)) [Etempvar _t'25 tint])) close_return)
      Sskip))) protocol_error) Sskip.
Proof. reflexivity. Qed.

Local Lemma flag_read program ve te b a m :
  ProgramLink.linked = Some program -> PTree.get _t'23 te = Some (ptr b) -> PTree.get _type te = Some (lane_word a) ->
  closed_load b a m -> @Clight.eval_expr (globalenv program) ve te m flag_expr (Vint Int.one).
Proof.
  intros Linked Shared Kind Read. pose proof MainCloseFlag.linked_flag_offset as Layout. rewrite Linked in Layout.
  change (TraceRecordWrite.member_at (globalenv program) _Shared _closed 784) in Layout.
  eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr (784 + ConfigTask.lane_index (lane a))) (bf := Full).
  - apply eval_Ederef. eapply eval_Ebinop with (v1 := Vptr b (Ptrofs.repr 784)) (v2 := lane_word a).
    + eapply eval_Elvalue with (loc := b) (ofs := Ptrofs.repr 784) (bf := Full); [|now apply deref_loc_reference].
      change (Ptrofs.repr 784) with (Ptrofs.add Ptrofs.zero (Ptrofs.repr 784)).
      unfold TraceRecordWrite.member_at in Layout.
      destruct (PTree.get _Shared (genv_cenv (globalenv program))) as [co|] eqn:Composite; [|contradiction].
      eapply eval_Efield_struct with (co := co) (delta := 784); [|reflexivity|exact Composite|exact Layout].
      eapply eval_Elvalue with (bf := Full); [apply eval_Ederef, eval_Etempvar; exact Shared|now apply deref_loc_copy].
    + now apply eval_Etempvar.
    + unfold lane_word. now destruct (lane a).
  - eapply deref_loc_value with (chunk := Mbool); [reflexivity|].
    unfold closed_load in Read. destruct (lane a); exact Read.
Qed.

Theorem deadline_consumer_return points program call run n stop pid parent ep b base k x te rb cfg actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> is_call_cont k -> x <> b ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (unlock_cont k x te)) (at_state run n) ->
  exists finish dry, (n < finish <= stop)%nat /\ no_commit run pid n finish /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish).
Proof.
  intros Linked Exec Healthy Time End Caller Fresh
    [Live (eb & eo & sid & conf & producers & status & children & cells & Ptr & Err & Align & Table & Cfg & Private & Own)] Start.
  set (P := spawn_frame children cells cfg (Zlength actors)
    (spawn_private rb cfg b sid conf actors tasks producers status eb eo)) in *.
  assert (Outside : private_to b (role_frame P (Some x))).
  { intros bytes. apply WorkerSpawnResources.sepcon_private.
    - apply WorkerSpawnResources.memory_block_private; [lia|intros view [= <-]; exact Fresh].
    - exact (spawn_frame_outside children cells cfg (Zlength actors) b _ Table Cfg Private bytes). }
  assert (Path : control_path (globalenv program) (Returnstate (Vint Int.zero) (unlock_cont k x te)) (returning k x te)).
  { unfold unlock_cont, returning. next_control ltac:(apply ClightLocal.step_returnstate).
    next_control ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl. }
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Path) Start) as (t & Order & Span & At).
  assert (Release : local_step_contract program (linux points) pid
    (at_control pid parent ep b (m_dry base) (returning k x te))
    (owned_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) k) P)).
  { eapply private_effect_contract; [intro; now split|intro; now split|exact Outside|exact Own|].
    intros bytes jm view Sync Frame.
    assert (Stack : (ConfigOwned.owned (slots x) * (P * TT))%logic (m_phi jm)).
    { eapply WritevMemory.use_derives; [|exact Frame]. cbn [role_frame].
      change (ConfigOwned.owned (slots x)) with (memory_block Tsh 24 (ptr x) * emp)%logic. cancel. }
    destruct (ConfigReadStack.free_owned_stack (slots x) jm _ ltac:(repeat constructor; cbn; lia) Stack)
      as (after & Free & _ & _ & Post).
    assert (Disjoint : Forall (fun range => fst (fst range) <> shared_block (shared_view b bytes))
      (map ConfigReadStack.stack_range (slots x))) by (repeat constructor; assumption).
    pose proof (ProcessStackView.stack_release_preserves_view _ _ _ _ Disjoint Free Sync) as Current.
    exists after. split; [|exact (conj Current Post)].
    apply OrdinaryViewStep with (synchronized := m_dry jm); [exact Sync| |exact (shared_snapshot_round_trip _ _ _ Current)].
    assert (Call : call_cont (close_cont k) = k) by (destruct k; try contradiction; reflexivity).
    rewrite <- Call at 2. unfold returning, close_return.
    eapply ClightLocal.step_return_1 with (v := Vint Int.zero); [apply eval_Etempvar, PTree.gss|reflexivity|].
    pose proof ProductionRoleEntry.linked_task_size as Size. rewrite Linked in Size.
    assert (Layout : blocks_of_env (globalenv program) (consumer_env x) = map ConfigReadStack.stack_range (slots x)).
    { change ([(x,0,@Ctypes.sizeof (globalenv program) Buffer.t_task)] = [(x,0,24)]). now rewrite Size. }
    now rewrite Layout. }
  destruct (deadline_quiet_contract _ _ _ _ t stop _ _ _ Linked Exec Healthy ltac:(lia) End At
    (at_control_peer points program _ _ _ _ _ _) ltac:(apply edit_source; intro m; apply stack_return; intro Eq; discriminate Eq) Release) as (j & Later & Quiet & _ & after & Next & _).
  exists (S j), (m_dry after). split; [|exact (conj (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Span) Quiet) Next)].
  lia.
Qed.

Theorem bounded_consumer_return points program call run n stop pid parent ep b base k x te rb cfg actors tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> is_call_cont k -> x <> b ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (Returnstate (Vint Int.zero) (unlock_cont k x te)) (at_state run n) ->
  exists finish dry, (n < finish < stop)%nat /\ no_commit run pid n finish /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish).
Proof.
  intros L E H T End C F S At.
  destruct (deadline_consumer_return _ _ _ _ n stop _ _ _ _ _ k x te _ _ _ _ L E H T (or_introl End) C F S At)
    as (finish & dry & B & Quiet & Next).
  assert (finish <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Next).
  exists finish,dry. split; [lia|exact (conj Quiet Next)].
Qed.

Lemma consumer_closed_path program k x te rb cfg i a pid b sid :
  ProgramLink.linked = Some program -> consumer_regs te rb cfg i a pid ->
  guarded_path (globalenv program) (fun m => run_loads rb b sid m /\ closed_load b a m)
    (Returnstate (Vint Int.zero) (get_cont k x te)) (at_mutex (unlock_cont k x (close_regs te b sid)) true sid).
Proof.
  intros Linked (Run & _ & _ & Kind). pose proof TraceUnlock.linked_unlock_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Address & Function). unfold get_cont. rewrite close_shape.
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Eunop with (v1 := Vint Int.zero); [apply eval_Etempvar, PTree.gss|reflexivity]|reflexivity]).
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := ptr b); eapply consumer_shared_ptr with (rb := rb);
    [exact Linked|cbn [set_opttemp]; now rewrite PTree.gso by discriminate|unfold run_loads in *; tauto]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint Int.one); eapply flag_read with (b := b) (a := a);
    [exact Linked|apply PTree.gss|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|tauto]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [apply eval_Etempvar, PTree.gss|reflexivity]).
  do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid); eapply consumer_semid with (rb := rb);
    [exact Linked|cbn [set_opttemp]; now rewrite !PTree.gso by discriminate|unfold run_loads in *; tauto]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn) (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]| |exact Function|reflexivity]).
  - eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

(* Replay the empty get and the closed flag read in one protected interval.
   Nothing requires the shared bytes to stay fixed after the unlock. *)
Theorem deadline_consumer_close points program call run n stop pid parent ep b base k x te rb cfg i a actors tasks sid bytes synced cap na nb :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> is_call_cont k -> x <> b ->
  get_reserved run pid parent ep b k rb cfg i a x actors tasks sid n base te -> protected_view run pid n stop ->
  visible_mapping (at_state run n) (Some pid) = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) (m_dry base) = Some synced -> closed_load b a synced ->
  Buffer.legal_counts cap na nb -> BufferCheckExecution.buffer_words synced b cap na nb ->
  ProductionBufferAppend.lane_count (ProductionTraceFields.lane_bit (lane a)) na nb = 0 ->
  exists unlock, (n < unlock <= stop)%nat /\
    batch_event run unlock pid sid unlock_batch Committed /\
    (exists t, (n < t < unlock)%nat /\ local_interval run pid n t /\
      visible_mapping (at_state run t) (Some pid) = Some (shared_view b bytes) /\ private_span run pid t unlock) /\
    (forall limit, (unlock < limit)%nat -> private_deadline run pid limit -> exists finish dry,
    (unlock < finish <= limit)%nat /\ no_commit run pid (S unlock) finish /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish)).
Proof.
  intros Linked Exec Healthy Time End Caller Fresh (Regs & Snapshot & Load & Start) Stable Map Import Closed Counts Words Zero.
  pose proof (ProductionBufferGet.mapped_empty_get _ (get_cont k x te) _ _ (Z.of_nat (length bytes)) (fun _ => False)
    _ x _ _ _ Linked I Counts Words Zero) as Empty.
  assert (Word : Buffer.lane_value (ProductionTraceFields.lane_bit (lane a)) = lane_word a)
    by (unfold lane_word; now destruct (lane a)).
  unfold ProductionBufferGet.get_call in Empty. rewrite Word in Empty.
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ false Snapshot (conj eq_refl Fresh))
    as (eb & eo & saved & F & -> & Err & (Private & Read) & Own & Back).
  assert (saved = sid) as -> by (pose proof (proj2 (Read base Own)); unfold TraceCall.semid_load in *; congruence).
  pose proof (private_frame_guard _ _ _ _ Private Own Read bytes synced Import) as Loads.
  pose proof (consumer_closed_path _ k x te rb cfg i a pid b sid Linked Regs) as Path.
  pose proof (guarded_path_at _ _ _ _ _ Path (conj Loads Closed)) as Steps.
  set (cont := unlock_cont k x (close_regs te b sid)) in *.
  assert (Diff : forall m, get_entry k x te b a m <> at_mutex cont true sid synced).
  { intros m E. apply (f_equal (fun s => match s with Callstate _ args _ _ => length args | _ => O end)) in E. discriminate. }
  destruct (deadline_mapped_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ (at_mutex cont true sid) synced (fun _ => False)
    Linked Exec Healthy Time End Stable Start Map Import ltac:(intro; now split) ltac:(intro; now split) Diff
    ltac:(eapply ProductionBufferCheck.mapped_trans; [exact Empty|apply unchanged_mapped_path; exact Steps]))
    as (t & next & T & Local & Len & View & Direct & Call).
  pose proof (imported_view_is_current _ _ _ Direct) as Current.
  pose proof (imported_view_is_current _ _ _ Import) as Original.
  cbn [shared_block shared_bytes] in Current, Original. rewrite Len, Original in Current.
  injection Current as <-.
  destruct (deadline_mutex _ _ _ _ t stop pid parent eb eo b base cont true sid F Linked Exec Healthy ltac:(lia) End
    (proj1 Snapshot) I Err Private Own Call) as (unlock & Order & Event & Before & Resume).
  exists unlock. split; [lia|]. split; [exact Event|]. split.
  { exists t. split; [lia|exact (conj Local (conj View Before))]. }
  intros limit B Done. destruct (Resume limit B Done) as (u & U & After & after & Live & Frame & Returned).
  destruct (deadline_consumer_return _ _ _ _ u limit _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) Done Caller Fresh
    (Back after Live Frame) Returned) as (finish & dry & Later & Quiet & Final).
  exists finish,dry. split; [lia|exact (conj (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ After) Quiet) Final)].
Qed.

Theorem bounded_consumer_close points program call run n stop pid parent ep b base k x te rb cfg i a actors tasks sid bytes synced cap na nb :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> is_call_cont k -> x <> b ->
  get_reserved run pid parent ep b k rb cfg i a x actors tasks sid n base te -> protected_view run pid n stop ->
  visible_mapping (at_state run n) (Some pid) = Some (shared_view b bytes) ->
  import_shared (Some (shared_view b bytes)) (m_dry base) = Some synced -> closed_load b a synced ->
  Buffer.legal_counts cap na nb -> BufferCheckExecution.buffer_words synced b cap na nb ->
  ProductionBufferAppend.lane_count (ProductionTraceFields.lane_bit (lane a)) na nb = 0 ->
  exists unlock finish dry, (n < unlock < finish)%nat /\ (finish < stop)%nat /\
    batch_event run unlock pid sid unlock_batch Committed /\
    (exists t, (n < t < unlock)%nat /\ local_interval run pid n t /\
      visible_mapping (at_state run t) (Some pid) = Some (shared_view b bytes) /\ private_span run pid t unlock) /\
    no_commit run pid (S unlock) finish /\
    at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish).
Proof.
  intros L E H T End C F R V M I D N W Z.
  destruct (deadline_consumer_close _ _ _ _ n stop _ _ _ _ base k x te _ _ _ _ _ _ _ bytes synced _ na nb
    L E H T (or_introl End) C F R V M I D N W Z) as (unlock & B & Event & Pre & Resume).
  assert (unlock <> stop) by (intro Eq; subst stop; apply End; eapply deadline_action_running; [exact E|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (finish & dry & Order & Quiet & At).
  assert (finish <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact At).
  exists unlock,finish,dry. split; [lia|]. split; [lia|exact (conj Event (conj Pre (conj Quiet At)))].
Qed.
