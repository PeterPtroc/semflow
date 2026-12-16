From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerIdentity ProductionWorkerSymbols WorkerClight.
From SemFlow Require ClightLocal MainForkEntry MainForkReturn MainReapProducer ProductionComposition
  ProductionDiagnostics ProgramLink WorkerActorResources WorkerEntry WorkerGet.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation code := MainForkReturn.linked_worker_run.
Local Notation scoped := (ProgramLink.renamed_global WorkerClight.prog (ProgramLink.ceiling ProgramLink.units) 6).
Local Notation start := WorkerActorResources.actor_start.
Local Notation role := WorkerActorResources.actor_is_producer.
Local Notation run_ty := (tptr WorkerEntry.t_run).
Local Notation cfg_ty := (tptr WorkerEntry.t_config).
Local Notation actor_ty := (tptr WorkerEntry.t_actor).

Definition role_tail := match pid_tail with Ssequence _ tail => tail | _ => Sskip end.
Definition pid_cont k rb cfg i ms := Kcall (Some _t'2) code empty_env
  (PTree.set _t'1 (Vint Int.zero) (startup_temps rb cfg i ms))
  (Kseq (Sset _pid (Etempvar _t'2 tint)) (Kseq role_tail k)).
Definition at_getpid k rb cfg i ms := Callstate getpid_external [] (pid_cont k rb cfg i ms).
Definition dispatch_temps rb cfg i ms pid produces :=
  PTree.set _t'6 (bool2val produces) (PTree.set _pid (pid_result pid) (PTree.set _t'2 (pid_result pid)
    (PTree.set _t'1 (Vint Int.zero) (startup_temps rb cfg i ms)))).
Definition role_cont k rb cfg i ms pid (produces : bool) :=
  let slot := if produces then _t'4 else _t'5 in
  Kcall (Some slot) code empty_env (dispatch_temps rb cfg i ms pid produces)
    (Kseq (Sset _t'3 (Ecast (Etempvar slot tint) tint)) (Kseq (Sreturn (Some (Etempvar _t'3 tint))) k)).
Definition at_role_call k rb cfg i ms pid (produces : bool) :=
  let args := if produces then [Vptr rb Ptrofs.zero; Vptr cfg Ptrofs.zero; MainForkEntry.counter i; pid_result pid]
              else [Vptr rb Ptrofs.zero; actor_at cfg i; pid_result pid] in
  Callstate (Ctypes.Internal (if produces then produce_code else WorkerGet.consume_code)) args
    (role_cont k rb cfg i ms pid produces).

Local Ltac symbol fn Symbol :=
  eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
    [apply eval_Evar_global; [reflexivity|exact Symbol]|now apply deref_loc_reference].
Local Ltac temp := apply eval_Etempvar; cbn [set_opttemp]; repeat (first [rewrite PTree.gss|rewrite PTree.gso by discriminate]); reflexivity.

Theorem startup_success_getpid program k rb cfg i ms :
  ProgramLink.linked = Some program -> control_path (globalenv program)
    (Returnstate (Vint Int.zero) (startup_cont k rb cfg i ms)) (at_getpid k rb cfg i ms).
Proof.
  intro Linked. pose proof linked_dispatch as Symbols. rewrite Linked in Symbols.
  destruct Symbols as ((fn & Symbol & Callee) & _). unfold startup_cont.
  next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
      [temp|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
  next_control ltac:(apply ClightLocal.step_skip_seq). do 2 (next_control ltac:(apply ClightLocal.step_seq)).
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero) (tyargs := []) (tyres := tint) (cconv := cc_default);
    [reflexivity|symbol fn Symbol|constructor|exact Callee|reflexivity]).
  apply Relation_Operators.rt1n_refl.
Qed.

Local Definition role_call (produces : bool) :=
  if produces then Scall (Some _t'4) (Evar (scoped _produce) (Tfunction [run_ty; cfg_ty; tulong; tint] tint cc_default))
      [Etempvar _run run_ty; Etempvar _config cfg_ty; Etempvar _index tulong; Etempvar _pid tint]
  else Scall (Some _t'5) (Evar (scoped _consume) (Tfunction [run_ty; actor_ty; tint] tint cc_default))
      [Etempvar _run run_ty; Etempvar _actor actor_ty; Etempvar _pid tint].
Local Definition branch (produces : bool) := Ssequence (role_call produces)
    (Sset _t'3 (Ecast (Etempvar (if produces then _t'4 else _t'5) tint) tint)).
Local Lemma role_tail_shape : role_tail = Ssequence (Ssequence
  (Sset _t'6 (MainReapProducer.actor_field _produces tbool))
  (Sifthenelse (Etempvar _t'6 tbool) (branch true) (branch false))) (Sreturn (Some (Etempvar _t'3 tint))).
Proof. reflexivity. Qed.

Local Ltac arg v := eapply eval_Econs with (v1 := v); [temp|reflexivity|].
Theorem worker_role_path program k rb cfg i a pid :
  ProgramLink.linked = Some program -> guarded_path (globalenv program) (worker_fields cfg i a)
    (Returnstate (pid_result pid) (pid_cont k rb cfg i (start a)))
    (at_role_call k rb cfg i (start a) pid (role a)).
Proof.
  intro Linked. pose proof linked_dispatch as Symbols. pose proof MainReapProducer.linked_actor_fields as Layout.
  rewrite Linked in Symbols, Layout. destruct Symbols as (_ & (p & P & Produce) & (c & C & Consume)).
  unfold pid_cont, startup_temps, worker_temps. rewrite role_tail_shape.
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := pid_result pid); temp).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set; eapply MainReapProducer.eval_actor_field with
    (z := 8) (ch := Mbool) (b := cfg) (ofs := actor_ofs i) (v := bool2val (role a));
    [exact (proj1 Layout)|cbn [set_opttemp]; do 4 (rewrite PTree.gso by discriminate); apply PTree.gss|
      reflexivity|match goal with H : worker_fields _ _ _ _ |- _ => exact (proj2 H) end]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := role a) (v1 := bool2val (role a));
    [apply eval_Etempvar, PTree.gss|destruct (role a); reflexivity]).
  destruct (role a).
  - next_guarded ltac:(apply ClightLocal.step_seq).
    next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr p Ptrofs.zero) (tyargs := [run_ty; cfg_ty; tulong; tint])
      (tyres := tint) (cconv := cc_default); [reflexivity|symbol p P| |exact Produce|reflexivity]).
    + arg (Vptr rb Ptrofs.zero). arg (Vptr cfg Ptrofs.zero). arg (MainForkEntry.counter i). arg (pid_result pid). constructor.
    + apply Relation_Operators.rt1n_refl.
  - next_guarded ltac:(apply ClightLocal.step_seq).
    next_guarded ltac:(eapply ClightLocal.step_call with (vf := Vptr c Ptrofs.zero) (tyargs := [run_ty; actor_ty; tint])
      (tyres := tint) (cconv := cc_default); [reflexivity|symbol c C| |exact Consume|reflexivity]).
    + arg (Vptr rb Ptrofs.zero). arg (actor_at cfg i). arg (pid_result pid). constructor.
    + apply Relation_Operators.rt1n_refl.
Qed.

Theorem deadline_worker_dispatch points program call run n stop pid parent ep b base k rb cfg i a :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> cfg <> b -> worker_fields cfg i a base ->
  at_control pid parent ep b base (Returnstate (Vint Int.zero) (startup_cont k rb cfg i (start a))) (at_state run n) ->
  exists j t, (n <= j < t)%nat /\ (t <= stop)%nat /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    private_span run pid n t /\ at_control pid parent ep b base (at_role_call k rb cfg i (start a) pid (role a)) (at_state run t).
Proof.
  intros Linked Exec Healthy Time End Cfg Fields At.
  destruct (deadline_private_guarded_path _ _ _ _ n stop _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (startup_success_getpid _ _ _ _ _ _ Linked)) At)
    as (u & Bounds & Before & Request).
  destruct (deadline_identity_reply _ _ _ _ u stop _ _ _ _ _ _ _ Linked Exec Healthy
    (proj2 Bounds) End (getpid_reply _ _ _ _ _) Request) as (j & J & Action & Identity & Return).
  destruct (deadline_private_guarded_path _ _ _ _ (S j) stop _ _ _ _ _ _ _ _ Linked Exec Healthy (proj2 J) End
    (worker_fields_refresh _ _ _ _ _ Cfg Fields) (worker_role_path _ _ _ _ _ _ _ Linked) Return) as (t & T & After & Call).
  exists j, t. refine (conj _ (conj (proj2 T) (conj Action (conj (span_join _ _ _ _ _ Before (span_join _ _ _ _ _ Identity After)) Call)))). lia.
Qed.

Theorem bounded_worker_dispatch points program call run n stop pid parent ep b base k rb cfg i a :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> cfg <> b -> worker_fields cfg i a base ->
  at_control pid parent ep b base (Returnstate (Vint Int.zero) (startup_cont k rb cfg i (start a))) (at_state run n) ->
  exists j t, (n <= j < t)%nat /\ (t < stop)%nat /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    private_span run pid n t /\ at_control pid parent ep b base (at_role_call k rb cfg i (start a) pid (role a)) (at_state run t).
Proof. 
  intros L E H T D C F A.
  destruct (deadline_worker_dispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) C F A)
    as (j & t & B & Bound & Act & Span & Call).
  assert (t <> stop) by (intro Eq; subst t; apply D; eapply control_running; exact Call).
  exists j,t. split; [exact B|]. split; [lia|exact (conj Act (conj Span Call))].
 Qed.
