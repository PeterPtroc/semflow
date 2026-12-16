From Coq Require Import Lia List Relation_Operators Strings.String ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import AST Clight Integers Maps Values.
From SemFlow Require Import ClightControl MainClight MainForkEntry MainForkReturn ProcessCore ProcessSleep
  ProductionCommitSpan ProductionConcurrentFork ProductionControl ProductionExecution ProductionMutexEntry
  ProductionPrivateSteps ProductionRootKernel ProductionWorkerBound.
From SemFlow Require ClightLocal MmapGuard ProductionComposition ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Definition exit_external : Clight.fundef := Ctypes.External
  (EF_external "_exit" (mksignature [AST.Xint] AST.Xvoid cc_default)) [tint] tvoid cc_default.
Definition exit_cont k ve te := Kcall None MainForkReturn.code ve
  (PTree.set _t'2 (Vint Int.zero) (fork_temps te Int.zero))
  (Kseq MainForkReturn.worker_error_tail (Kseq MainForkReturn.record_child (spawn_iter_cont k))).
Definition exit_request k := Callstate exit_external [Vint Int.zero] k.

Local Lemma linked_exit : match ProgramLink.linked with Some program =>
  exists fn, Genv.find_symbol (globalenv program) __exit = Some fn /\
    Genv.find_funct_ptr (globalenv program) fn = Some exit_external | None => False end.
Proof. vm_compute. eexists. split; reflexivity. Qed.

Local Lemma success_shape : MainForkReturn.worker_success_test =
  Sifthenelse (Ebinop Cop.Oeq (Etempvar _t'2 tint) (Econst_int Int.zero tint) tint)
    (Scall None (Evar __exit (Tfunction [tint] tvoid cc_default)) [Econst_int Int.zero tint]) Sskip.
Proof. reflexivity. Qed.

Theorem worker_exit_path program k ve te : ProgramLink.linked = Some program -> PTree.get __exit ve = None ->
  control_path (globalenv program) (Returnstate (Vint Int.zero) (worker_cont k ve te))
    (exit_request (exit_cont k ve te)).
Proof.
  intros Linked Free. pose proof linked_exit as Link. rewrite Linked in Link. destruct Link as (fn & Address & Function).
  unfold worker_cont. rewrite success_shape. next_control ltac:(apply ClightLocal.step_returnstate).
  next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := true) (v1 := Vint Int.one);
    [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss|constructor|reflexivity]|reflexivity]).
  next_control ltac:(eapply ClightLocal.step_call with (vf := Vptr fn Ptrofs.zero)
    (tyargs := [tint]) (tyres := tvoid) (cconv := cc_default);
    [reflexivity|eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [apply eval_Evar_global; [exact Free|exact Address]|now apply deref_loc_reference]|
      eapply eval_Econs with (v1 := Vint Int.zero); [constructor|reflexivity|constructor]|exact Function|reflexivity]).
  apply rt1n_refl.
Qed.

Definition successful_exit run pid parent ep j :=
  let w := host_of (at_state run j) in let next := host_of (at_state run (S j)) in
  action_at run j = Some (KernelEvent (ProcessAction pid (Exited Int.zero))) /\
  processes next = PTree.set pid (process parent ep (Zombie Int.zero)) (processes w) /\
  semaphore_set next = semaphore_set (exit_semantics w pid) /\ adjustments next = PTree.remove pid (adjustments w).

Local Lemma exit_schedule ge w pid parent ep k archived op after :
  let p := process parent ep (Running (exit_request k archived)) in
  PTree.get pid (processes w) = Some p -> schedule MmapGuard.linux_step ge w pid op after ->
  op = Exited Int.zero /\ after = update_life (exit_semantics w pid) pid p (Zombie Int.zero).
Proof.
  intros p Found Step.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  change (Running (exit_request k archived) = Running original) in Live. injection Live as <-.
  change (reduce MmapGuard.linux_step ge pid p w (exit_request k synchronized) op next reduced) in Reduce.
  unfold exit_request, exit_external in Reduce. inversion Reduce; subst;
    try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  cbn [reconcile] in Export. injection Export as <-. split; reflexivity.
Qed.

Theorem deadline_worker_exit points program call run n stop pid parent ep b base k ve te :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> PTree.get __exit ve = None ->
  at_control pid parent ep b base (Returnstate (Vint Int.zero) (worker_cont k ve te)) (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ no_commit run pid n (S j) /\ successful_exit run pid parent ep j.
Proof.
  intros Linked Exec Healthy Time End Free Start.
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (worker_exit_path _ k ve te Linked Free)) Start) as (t & T & Span & At).
  destruct (deadline_selection _ _ _ _ t stop _ _ Exec ltac:(lia) End At (at_control_peer points program _ _ _ _ _ _)
    ltac:(intros s H; eapply control_running; exact H))
    as (j & event & Bounds & Wait & (old & bytes & archived & Found & Idle & Map & Size & Import) & Action & Selected & Move & Limit).
  set (s := at_state run j) in *. unfold visible_mapping in Map.
  destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  set (c := exit_request (exit_cont k ve te)) in *.
  assert (Kernel : kernel_control (c archived)) by (do 3 right; now left).
  destruct (selected_attached_kernel points program s pid _ (c archived) event _ Linked Found eq_refl Idle Uses
    Kernel Move Selected Clean) as (op & next & -> & Schedule & Project).
  destruct (exit_schedule _ _ pid parent ep (exit_cont k ve te) archived _ _ Found Schedule) as (-> & ->).
  specialize (Limit I).
  exists j. split; [lia|]. split.
  - eapply quiet_join; [exact (quiet_private _ _ _ _ Span)|].
    eapply quiet_selected; [exact Wait|exact Action|intros batch Eq; discriminate Eq].
  - unfold successful_exit. rewrite Project. exact (conj Action (conj eq_refl (conj eq_refl eq_refl))).
Qed.

Theorem bounded_worker_exit points program call run n stop pid parent ep b base k ve te :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> PTree.get __exit ve = None ->
  at_control pid parent ep b base (Returnstate (Vint Int.zero) (worker_cont k ve te)) (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ no_commit run pid n (S j) /\ successful_exit run pid parent ep j.
Proof. intros L E H T D. exact (deadline_worker_exit _ _ _ _ _ _ _ _ _ _ _ k ve te L E H T (or_introl D)). Qed.
