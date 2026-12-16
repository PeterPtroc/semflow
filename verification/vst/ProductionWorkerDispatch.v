From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionSpawn ProductionWorkerBound ProductionWorkerEntry WorkerClight.
From SemFlow Require ClightLocal ConfigActors ConfigReadPrefix ConfigTask Input MainForkEntry MainForkReturn
  MainReapProducer MainReapReport ProductionComposition ProductionDiagnostics ProgramLink ScalarStore TraceRecordWrite
  WorkerActorResources WorkerDelay WorkerEntry WorkerSpawnResources WritevMemory.

#[local] Existing Instance WorkerDelay.CompSpecs.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainForkReturn.linked_worker_run.
Local Notation scoped := (ProgramLink.renamed_global WorkerClight.prog (ProgramLink.ceiling ProgramLink.units) 6).
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation word := WorkerEntry.vint.
Definition actor_ofs i := Ptrofs.repr (40 + 20 * i).
Definition actor_at cfg i := Vptr cfg (actor_ofs i).
Definition worker_fields cfg i a m :=
  Mem.loadv Mint32 m (Vptr cfg (Ptrofs.add (actor_ofs i) (Ptrofs.repr 12))) = Some (word (start a)) /\
  Mem.loadv Mbool m (Vptr cfg (Ptrofs.add (actor_ofs i) (Ptrofs.repr 8))) = Some (bool2val (role a)).

Theorem worker_field_loads jm rb cfg actors i F :
  let w := WorkerActorResources.selected_worker rb cfg actors i in
  WorkerEntry.worker_ok w -> (WorkerEntry.start_cell w * WorkerEntry.role_cell w * F)%logic (m_phi jm) ->
  worker_fields cfg i (Znth i actors) (m_dry jm).
Proof.
  intros w (_ & _ & _ & Fit & _) Owned.
  assert (Address : WorkerEntry.actor_ptr w = actor_at cfg i).
  { unfold WorkerEntry.actor_ptr. rewrite field_compatible_field_address by exact Fit.
    change (Vptr cfg (Ptrofs.add Ptrofs.zero (Ptrofs.repr (40 + 20 * i))) = actor_at cfg i).
    rewrite Ptrofs.add_zero_l. reflexivity. }
  set (a := Znth i actors) in *.
  assert (Start : (WorkerEntry.start_cell w * (WorkerEntry.role_cell w * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  assert (Role : (WorkerEntry.role_cell w * (WorkerEntry.start_cell w * F))%logic (m_phi jm)).
  { eapply WritevMemory.use_derives; [|exact Owned]. cancel. }
  unfold WorkerEntry.start_cell in Start. unfold WorkerEntry.role_cell in Role. rewrite Address in Start, Role.
  split.
  - pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh WorkerEntry.t_actor
      [StructField _start_ms] (word (start a)) (actor_at cfg i)) Start) as (p & r & _ & [Field _] & _).
    rewrite field_at_data_at, field_compatible_field_address in Start by exact Field.
    exact (ScalarStore.load_owned_scalar jm tint Mint32 _ (word (start a)) _ (word (start a))
      eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(discriminate) Start).
  - pose proof (WritevMemory.from_frame jm _ _ _ (field_at_local_facts Tsh WorkerEntry.t_actor
      [StructField _produces] (bool2val (role a)) (actor_at cfg i)) Role) as (p & r & _ & [Field _] & _).
    rewrite field_at_data_at, field_compatible_field_address in Role by exact Field.
    exact (ScalarStore.load_owned_scalar jm tbool Mbool _ (bool2val (role a)) _ (bool2val (role a))
      eq_refl eq_refl eq_refl (JMeq_refl _) ltac:(destruct (role a); discriminate) Role).
Qed.

Lemma worker_fields_refresh cfg b i a base :
  cfg <> b -> worker_fields cfg i a base -> refresh_guard b base (worker_fields cfg i a).
Proof.
  intros Private [Start Role] bytes m Import. unfold worker_fields. cbn [Mem.loadv].
  rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 cfg _ (or_introl Private)),
          (Mem.load_storebytes_other _ _ _ _ _ Import Mbool cfg _ (or_introl Private)). exact (conj Start Role).
Qed.

Definition delay_code := ProgramLink.rename_func scoped f_delay_ms.
Definition worker_temps rb cfg i := PTree.set _index (MainForkEntry.counter i)
  (PTree.set _config (Vptr cfg Ptrofs.zero) (PTree.set _run (Vptr rb Ptrofs.zero) (create_undef_temps (fn_temps code)))).
Definition startup_temps rb cfg i ms := PTree.set _t'7 (word ms)
  (PTree.set _actor (actor_at cfg i) (worker_temps rb cfg i)).
Definition startup_test := match fn_body code with
  | Ssequence _ (Ssequence (Ssequence _ test) _) => test | _ => Sskip end.
Definition pid_tail := match fn_body code with Ssequence _ (Ssequence _ tail) => tail | _ => Sskip end.
Definition startup_cont k rb cfg i ms := Kcall (Some _t'1) code empty_env (startup_temps rb cfg i ms)
  (Kseq startup_test (Kseq pid_tail k)).
Definition at_startup_delay k rb cfg i ms := Callstate (Ctypes.Internal delay_code) [word ms] (startup_cont k rb cfg i ms).

Local Lemma linked_startup :
  match ProgramLink.linked with Some program =>
    TraceRecordWrite.member_at (globalenv program) _Actor _start_ms 12 /\
    exists fn, Genv.find_symbol (globalenv program) (scoped _delay_ms) = Some fn /\
      Genv.find_funct_ptr (globalenv program) fn = Some (Ctypes.Internal delay_code)
  | None => False end.
Proof. vm_compute. split; [reflexivity|eexists; split; reflexivity]. Qed.

Local Lemma worker_body_shape : fn_body code = Ssequence MainReapReport.set_actor
  (Ssequence (Ssequence (Ssequence (Sset _t'7 (MainReapProducer.actor_field _start_ms tint))
    (Scall (Some _t'1) (Evar (scoped _delay_ms) (Tfunction [tint] tint cc_default)) [Etempvar _t'7 tint]))
    startup_test) pid_tail).
Proof. reflexivity. Qed.

Theorem worker_startup_path program k ve te rb cfg i a :
  ProgramLink.linked = Some program -> 0 <= i < 32 ->
  guarded_path (globalenv program) (worker_fields cfg i a) (WorkerSpawnResources.worker_body_at k ve te rb cfg i)
    (at_startup_delay (MainForkReturn.worker_cont k ve te) rb cfg i (start a)).
Proof.
  intros Linked Range. pose proof MainReapReport.linked_actor_layout as Layout.
  pose proof linked_startup as Link. rewrite Linked in Layout, Link. destruct Link as (Member & fn & Symbol & Callee).
  change (guarded_path (globalenv program) (worker_fields cfg i a) (State code (fn_body code) (MainForkReturn.worker_cont k ve te) empty_env
    (worker_temps rb cfg i)) (at_startup_delay (MainForkReturn.worker_cont k ve te) rb cfg i (start a))).
  rewrite worker_body_shape. next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_set; apply (MainReapReport.eval_actor_pointer _ _ _ _ cfg i Layout Range);
    unfold worker_temps; [rewrite PTree.gso by discriminate|]; apply PTree.gss).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). do 3 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply MainReapProducer.eval_actor_field with
    (z := 12) (ch := Mint32) (b := cfg) (ofs := actor_ofs i) (v := word (start a));
    [exact Member|apply PTree.gss|reflexivity|match goal with H : worker_fields _ _ _ _ |- _ => exact (proj1 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
      (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [reflexivity|exact Symbol]|now apply deref_loc_reference]|
      eapply eval_Econs with (v1 := word (start a)); [apply eval_Etempvar, PTree.gss|reflexivity|constructor]|
      exact Callee|reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Definition startup_request call run ep b k ve rb cfg reaped actors tasks i child forked stop :=
  exists te jm body request,
    let parent := Some (root_pid call) in let a := Znth i actors in
    let entry := WorkerSpawnResources.worker_body_at k ve te rb cfg i in
    let delay := at_startup_delay (MainForkReturn.worker_cont k ve te) rb cfg i (start a) in
    (forked < body <= request)%nat /\ (request < stop)%nat /\ spawn_registers te rb cfg reaped i /\
    worker_snapshot ep b rb cfg actors tasks jm /\
    (ConfigActors.actor_table actors (Vptr cfg Ptrofs.zero) * (ConfigTask.task_texts tasks * TT))%logic (m_phi jm) /\
    worker_fields cfg i a (m_dry jm) /\ at_control child parent ep b (m_dry jm) entry (at_state run body) /\
    private_span run child (S forked) request /\ at_control child parent ep b (m_dry jm) delay (at_state run request).

Theorem reaped_worker_calls_delay points program call run ep b k ve rb cfg reaped actors tasks i child forked stop raw :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  cfg <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 -> bounded_delay (ConfigActors.actor_delay (Znth i actors)) ->
  entered_worker call run ep b k ve rb cfg reaped actors tasks i child forked stop ->
  action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child raw))) ->
  startup_request call run ep b k ve rb cfg reaped actors tasks i child forked stop.
Proof.
  intros Linked Exec Healthy Cfg Range Count [Delay Work] (te & jm & body & Time & Regs & Snapshot & Owned & At & Early & _) Reap.
  destruct (WorkerActorResources.selected_worker_owns_entry_fields jm rb cfg actors i _ Range Count Delay Owned)
    as (rest & OK & Split & Cells).
  pose proof (worker_field_loads jm rb cfg actors i _ OK Cells) as Fields.
  pose proof (worker_startup_path program k ve te rb cfg i (Znth i actors) Linked ltac:(lia)) as Path.
  pose proof (reaped_requires_zombie _ _ _ _ _ _ _ _ Exec Reap) as End.
  destruct (bounded_private_guarded_path _ _ _ _ body stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End
    (worker_fields_refresh _ _ _ _ _ Cfg Fields) Path At) as (request & Order & Quiet & Call).
  exists te, jm, body, request. cbn zeta.
  refine (conj _ (conj (proj2 Order) (conj Regs (conj Snapshot (conj Owned (conj Fields (conj At (conj (span_join _ _ _ _ _ Early Quiet) Call)))))))). lia.
Qed.

Theorem fair_valid_input_worker_delay points program call conf records run :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.valid_invocation call conf records ->
  ProductionComposition.fault_free run ->
  exists forked stop ep b k ve rb cfg reaped actors tasks ids i child,
    let index := Z.of_nat i in
    nth_error ids i = Some child /\ Zlength ids = Zlength actors /\ NoDup ids /\
    ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) /\
    cfg <> b /\ 0 <= index < Zlength actors /\ 4 <= Zlength actors <= 32 /\
    bounded_delay (ConfigActors.actor_delay (Znth index actors)) /\
    worker_launch call run ep b k ve rb cfg reaped actors tasks index child forked /\
    startup_request call run ep b k ve rb cfg reaped actors tasks index child forked stop /\
    action_at run stop = Some (KernelEvent (ProcessAction (root_pid call) (Reaped child Int.zero))).
Proof.
  intros Linked Exec Allowed Valid Healthy.
  destruct (fair_valid_input_reaped_worker_body _ _ _ _ _ _ Linked Exec Allowed Valid Healthy)
    as (forked & stop & ep & b & k & ve & rb & cfg & reaped & actors & tasks & ids & i & child & Time & At & Size &
        Distinct & Prefix & Cfg & Private & Index & Bounds & Delay & Launch & Entered & Reap).
  exists forked, stop, ep, b, k, ve, rb, cfg, reaped, actors, tasks, ids, i, child. cbn zeta.
  refine (conj At (conj Size (conj Distinct (conj Prefix (conj Cfg (conj Index (conj Bounds _))))))).
  refine (conj Delay (conj Launch (conj _ Reap))).
  eapply reaped_worker_calls_delay; [exact Linked|exact Exec|exact Healthy|exact Cfg|exact Index|exact (proj2 Bounds)|
    exact Delay|exact Entered|exact Reap].
Qed.
