From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.floyd Require mapsto_memory_block.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionParent ProductionRoleEntry ProductionSpawn ProductionWorkerBound ProductionWorkerDispatch
  ProductionWorkerRole ProductionWorkerStartup ProductionWorkerSymbols WorkerClight.
From SemFlow Require ClightLocal ConfigActors ConfigOwned ConfigReadPrefix ConfigTask ConfigWords Input MainForkEntry MainForkReturn
  MainReapProducer MainReapReport ProductionComposition ProductionDiagnostics ProgramLink ScalarStore
  WorkerActorResources WorkerGet WritevMemory.

#[local] Existing Instance ConfigWords.CompSpecs.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Open Scope logic.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation consume := WorkerGet.consume_code.
Local Notation actor := ConfigActors.t_actor.
Local Notation config := ConfigOwned.t_config.
Definition lane_word a := ConfigTask.vord (ConfigTask.lane_index (Input.kind (ConfigActors.actor_key a))).
Definition work_word a := ConfigTask.vord (Input.work_ms (ConfigActors.actor_delay a)).
Definition role_fields cfg i a m :=
  Mem.loadv Mint32 m (Vptr cfg (Ptrofs.add (actor_ofs i) (Ptrofs.repr 4))) = Some (lane_word a) /\
  Mem.loadv Mint32 m (Vptr cfg (Ptrofs.add (actor_ofs i) (Ptrofs.repr 16))) = Some (work_word a).

Local Lemma split_fields a p :
  exists rest, data_at Tsh actor (ConfigActors.actor_rep a) p =
  (field_at Tsh actor [StructField _type] (lane_word a) p *
    field_at Tsh actor [StructField _work_ms] (work_word a) p * rest)%logic.
Proof.
  unfold data_at at 1.
  rewrite (@field_at_Tstruct ConfigWords.CompSpecs Tsh actor [] _Actor noattr (ConfigActors.actor_rep a)
    (ConfigActors.actor_rep a) p eq_refl (JMeq_refl _)).
  simpl co_members. cbv [nested_sfieldlist_at struct_pred aggregate_pred.struct_pred list_rect fst snd].
  unfold mapsto_memory_block.withspacer. simpl. unfold lane_word, work_word, ConfigTask.vord.
  rewrite bool2val_eq.
  exists (@field_at ConfigWords.CompSpecs Tsh actor ConfigActors.name_path (map Vubyte (ConfigActors.actor_name_bytes a ++ [Byte.zero])) p *
    @field_at ConfigWords.CompSpecs Tsh actor [StructField _produces] (bool2val (role a)) p *
    @field_at ConfigWords.CompSpecs Tsh actor [StructField _start_ms] (ConfigTask.vord (start a)) p *
    mapsto_memory_block.spacer Tsh 9 12 p)%logic.
  unfold ConfigActors.name_path, WorkerActorResources.actor_is_producer, WorkerActorResources.actor_start, ConfigTask.vord.
  apply VST.msl.seplog.pred_ext; cancel.
Qed.

Local Transparent mpred Nveric Sveric.
Theorem role_field_loads ep b rb cfg actors tasks slot jm i :
  role_snapshot ep b rb cfg actors tasks slot jm -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  role_fields cfg i (Znth i actors) (m_dry jm).
Proof.
  intros [_ (eb & eo & sid & conf & producers & status & children & cells & _ & _ & _ & _ & _ & _ & Owned)] Range Count.
  set (base := Vptr cfg Ptrofs.zero).
  assert (Table : (ConfigActors.actor_table actors base * TT)%logic (m_phi jm)).
  { assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Owned].
    unfold spawn_frame, table_frame, spawn_private, parent_payload, ConfigActors.actor_table, base.
    destruct slot; cbn [role_frame]; cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  unfold ConfigActors.actor_table, ConfigActors.actor_count in Table. rewrite VST.msl.seplog.sepcon_assoc in Table.
  pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh config [StructField _actor_count]
    (ConfigOwned.size_word (Zlength actors)) base) Table) as (p & r & _ & [CountFit _] & _).
  assert (Fit : field_compatible config (ConfigActors.one_actor i) base).
  { apply field_compatible_cons_Tarray with (t0 := actor) (n := 32) (a := noattr); [reflexivity | | lia].
    apply field_compatible_cons. split; [vm_compute; intuition congruence | exact (proj2 (proj1 (field_compatible_cons _ _ _ _) CountFit))]. }
  assert (Address : ConfigActors.actor_address base i = actor_at cfg i).
  { unfold ConfigActors.actor_address. rewrite field_compatible_field_address by exact Fit.
    change (Vptr cfg (Ptrofs.add Ptrofs.zero (Ptrofs.repr (40 + 20 * i))) = actor_at cfg i).
    rewrite Ptrofs.add_zero_l. reflexivity. }
  rewrite (ConfigActors.expose_actor _ _ _ Range), Address in Table.
  set (a := Znth i actors) in *.
  destruct (split_fields a (actor_at cfg i)) as (rest & Split). rewrite Split in Table.
  assert (Cells : (field_at Tsh actor [StructField _type] (lane_word a) (actor_at cfg i) *
    field_at Tsh actor [StructField _work_ms] (work_word a) (actor_at cfg i) * TT)%logic (m_phi jm)).
  { assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room.
    eapply WritevMemory.use_derives; [|exact Table].
    cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  split.
  - rewrite VST.msl.seplog.sepcon_assoc in Cells.
    pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh actor [StructField _type]
      (lane_word a) (actor_at cfg i)) Cells) as (u & v & _ & [Field _] & _).
    rewrite field_at_data_at, field_compatible_field_address in Cells by exact Field.
    exact (ScalarStore.load_owned_scalar jm tint Mint32 _ (lane_word a) _ (lane_word a)
      eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Cells).
  - rewrite (VST.msl.seplog.sepcon_comm (@field_at ConfigWords.CompSpecs Tsh actor [StructField _type] (lane_word a) (actor_at cfg i))),
      VST.msl.seplog.sepcon_assoc in Cells.
    pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh actor [StructField _work_ms]
      (work_word a) (actor_at cfg i)) Cells) as (u & v & _ & [Field _] & _).
    rewrite field_at_data_at, field_compatible_field_address in Cells by exact Field.
    exact (ScalarStore.load_owned_scalar jm tint Mint32 _ (work_word a) _ (work_word a)
      eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Cells).
Qed.

Lemma role_fields_refresh cfg b i a base :
  cfg <> b -> role_fields cfg i a base -> refresh_guard b base (role_fields cfg i a).
Proof.
  intros Private Fields bytes m Import. unfold role_fields. cbn [Mem.loadv].
  rewrite !(Mem.load_storebytes_other _ _ _ _ _ Import Mint32 cfg _ (or_introl Private)). exact Fields.
Qed.

Definition producer_loop := match fn_body produce_code with
  | Ssequence _ (Ssequence _ (Ssequence (Ssequence _ loop) _)) => loop | _ => Sskip end.
Definition producer_return := Sreturn (Some (Econst_int Int.zero tint)).
Definition scan_temps rb cfg i pid := PTree.set _i (MainForkEntry.counter 0)
  (PTree.set _previous (Vint Int.zero) (PTree.set _actor (actor_at cfg i) (producer_temps rb cfg i pid))).
Definition producer_head k rb cfg i ms pid := State produce_code producer_loop
  (Kseq producer_return (role_cont k rb cfg i ms pid true)) empty_env (scan_temps rb cfg i pid).

Local Lemma producer_shape : fn_body produce_code = Ssequence MainReapReport.set_actor
  (Ssequence (Sset _previous (Ecast (Econst_int Int.zero tint) tbool))
    (Ssequence (Ssequence (Sset _i (Ecast (Econst_int Int.zero tint) tulong)) producer_loop) producer_return)).
Proof. reflexivity. Qed.

Theorem producer_head_path program k rb cfg i ms pid :
  ProgramLink.linked = Some program -> 0 <= i < 32 ->
  control_path (globalenv program) (role_entry k rb cfg i ms pid None) (producer_head k rb cfg i ms pid).
Proof.
  intros Linked Range. pose proof MainReapReport.linked_actor_layout as Layout. rewrite Linked in Layout.
  cbn [role_entry]. rewrite producer_shape. next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_set; apply (MainReapReport.eval_actor_pointer _ _ _ _ cfg i Layout Range);
    unfold producer_temps; rewrite PTree.gso by discriminate; [rewrite PTree.gso by discriminate|]; apply PTree.gss).
  next_control ltac:(apply ClightLocal.step_skip_seq). next_control ltac:(apply ClightLocal.step_seq).
  next_control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero);
    apply eval_Ecast with (v1 := Vint Int.zero); [constructor|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq). do 2 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(eapply ClightLocal.step_set with (v := MainForkEntry.counter 0);
    apply eval_Ecast with (v1 := Vint Int.zero); [constructor|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
Qed.

Definition consumer_loop := match fn_body consume with Ssequence _ (Ssequence _ loop) => loop | _ => Sskip end.
Definition request_check := match fn_body consume with
  Ssequence _ (Ssequence (Ssequence _ test) _) => test | _ => Sskip end.
Definition request_temps rb cfg i a pid := PTree.set _type (lane_word a) (consumer_temps rb cfg i pid).
Definition request_cont k rb cfg i a pid x := Kcall (Some _t'1) consume (consumer_env x)
  (request_temps rb cfg i a pid) (Kseq request_check (Kseq consumer_loop (role_cont k rb cfg i (start a) pid false))).
Definition consumer_request k rb cfg i a pid x := Callstate (Ctypes.Internal MainReapReport.log_fn)
  [Vptr rb Ptrofs.zero; Vint (Int.repr 2); actor_at cfg i; pid_result pid; nullval; Vint Int.zero]
  (request_cont k rb cfg i a pid x).
Local Lemma consumer_shape : fn_body consume = Ssequence (Sset _type (MainReapProducer.actor_field _type tint))
  (Ssequence (Ssequence (Scall (Some _t'1) (Evar _trace_event (Tfunction MainReapReport.call_types tint cc_default))
    [Etempvar _run (tptr (Tstruct _Run noattr)); Econst_int (Int.repr 2) tint; Etempvar _actor (tptr actor);
     Etempvar _pid tint; Ecast (Econst_int Int.zero tint) (tptr tvoid); Econst_int Int.zero tint]) request_check) consumer_loop).
Proof. reflexivity. Qed.

Local Ltac temp := apply eval_Etempvar; unfold consumer_temps;
  repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity.

Theorem consumer_request_path program k rb cfg i a pid x :
  ProgramLink.linked = Some program ->
  guarded_path (globalenv program) (role_fields cfg i a) (role_entry k rb cfg i (start a) pid (Some x))
    (consumer_request k rb cfg i a pid x).
Proof.
  intro Linked. pose proof MainReapProducer.linked_actor_fields as Layout.
  pose proof MainReapReport.linked_reap_symbols as Symbols. rewrite Linked in Layout, Symbols.
  destruct Symbols as (status & fn & _ & _ & Address & Function).
  cbn [role_entry]. rewrite consumer_shape. next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply MainReapProducer.eval_actor_field with
    (z := 4) (ch := Mint32) (b := cfg) (ofs := actor_ofs i) (v := lane_word a);
    [exact (proj2 Layout)|unfold consumer_temps; rewrite PTree.gso by discriminate; apply PTree.gss|reflexivity|
     match goal with H : role_fields _ _ _ _ |- _ => exact (proj1 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := MainReapReport.call_types) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Address]|now apply deref_loc_reference]
    | |exact Function|reflexivity]).
  - unfold MainReapReport.call_types.
    eapply eval_Econs with (v1 := Vptr rb Ptrofs.zero); [temp|reflexivity|].
    eapply eval_Econs with (v1 := Vint (Int.repr 2)); [constructor|reflexivity|].
    eapply eval_Econs with (v1 := actor_at cfg i); [temp|reflexivity|].
    eapply eval_Econs with (v1 := pid_result pid); [temp|reflexivity|].
    eapply eval_Econs with (v1 := nullval); [eapply eval_Ecast; [constructor|reflexivity]|reflexivity|].
    eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|constructor].
  - apply rt1n_refl.
Qed.

Definition role_head k rb cfg i a pid slot := match slot with
  | None => producer_head k rb cfg i (start a) pid
  | Some x => consumer_request k rb cfg i a pid x end.

Definition reached_role_head call run ep b k ve rb cfg reaped actors tasks i child forked stop :=
  exists te stack slot j n,
    let parent := Some (root_pid call) in let a := Znth i actors in let cont := MainForkReturn.worker_cont k ve te in
    (forked < j < n)%nat /\ (n < stop)%nat /\ spawn_registers te rb cfg reaped i /\ role_slot b (role a) slot /\
    action_at run j = Some (KernelEvent (ProcessAction child CStep)) /\ role_snapshot ep b rb cfg actors tasks slot stack /\
    role_fields cfg i a (m_dry stack) /\
    at_control child parent ep b (m_dry stack) (role_entry cont rb cfg i (start a) child slot) (at_state run (S j)) /\
    at_control child parent ep b (m_dry stack) (role_head cont rb cfg i a child slot) (at_state run n).

Theorem reaped_worker_reaches_role_head points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  entered_role call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  reached_role_head call run ep b k ve rb cfg reaped actors tasks i child forked stop.
Proof.
  intros Linked Exec Healthy Cfg Range Count (te & base & stack & slot & dispatch & j & First & Limit & Regs & _ &
    Kind & _ & Action & Snapshot & At) Reap.
  set (cont := MainForkReturn.worker_cont k ve te) in *.
  set (a := Znth i actors) in *.
  pose proof (role_field_loads _ _ _ _ _ _ _ _ i Snapshot Range Count) as Fields.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  assert (Path : guarded_path (globalenv program) (role_fields cfg i a)
    (role_entry cont rb cfg i (start a) child slot) (role_head cont rb cfg i a child slot)).
  { destruct slot; [now apply consumer_request_path|apply control_path_guard, producer_head_path; [exact Linked|lia]]. }
  destruct (bounded_guarded_path _ _ _ _ (S j) stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (role_fields_refresh _ _ _ _ _ Cfg Fields) Path At) as (n & Order & Next).
  exists te, stack, slot, j, n. cbn zeta. split; [lia|]. split; [lia|].
  exact (conj Regs (conj Kind (conj Action (conj Snapshot (conj Fields (conj At Next)))))).
Qed.

Theorem fair_valid_input_role_head points program call conf records run :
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
    reached_role_head call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_role_entry _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (forked & stop & ep & b & k & ve & rb & cfg & reaped & actors & tasks & ids & i & child & At & Size &
        Distinct & Prefix & Cfg & Index & Bounds & Delay & Launch & Request & Entry & Reap).
  exists forked, stop, ep, b, k, ve, rb, cfg, reaped, actors, tasks, ids, i, child. cbn zeta.
  refine (conj At (conj Size (conj Distinct (conj Prefix (conj Cfg (conj Index (conj Bounds _))))))).
  refine (conj Delay (conj Launch (conj Request (conj _ Reap)))).
  eapply reaped_worker_reaches_role_head; try eassumption; lia.
Qed.
