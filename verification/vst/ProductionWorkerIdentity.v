From Coq Require Import Lia List Strings.String ZArith.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionConcurrentFork ProductionControl
  ProductionExecution ProductionOrdinary ProductionPrivateSteps ProductionRootKernel ProductionWorkerBound.
From SemFlow Require ConfigNumberEntry MmapGuard ProductionComposition ProductionDiagnostics ProgramLink SharedProjection WorkerEntry.

Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* getpid and __errno_location are read-only calls with the same scheduling
   and import/export behavior, including when a peer detaches its mapping. *)
Definition identity_reply ge pid parent ep (c d : control) :=
  memory_parametric c /\ memory_parametric d /\ (forall m, kernel_control (c m)) /\
  (forall w archived fresh, reduce MmapGuard.linux_step ge pid (process parent ep (Running (c archived)))
    w (c fresh) CStep (Running (d fresh)) w) /\
  forall w archived fresh op l w',
    reduce MmapGuard.linux_step ge pid (process parent ep (Running (c archived))) w (c fresh) op l w' ->
    op = CStep /\ l = Running (d fresh) /\ w' = w.

Lemma identity_schedule ge w pid parent ep c d archived fresh b bytes op after :
  let p := process parent ep (Running (c archived)) in
  identity_reply ge pid parent ep c d -> PTree.get pid (processes w) = Some p ->
  mapping w = Some (shared_view b bytes) -> import_shared (Some (shared_view b bytes)) archived = Some fresh ->
  schedule MmapGuard.linux_step ge w pid op after ->
  op = CStep /\ after = update_life w pid p (Running (d fresh)).
Proof.
  intros p (Source & Target & _ & _ & Return) Found Map Refresh Step.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  change (Running (c archived) = Running original) in Live. injection Live as <-.
  rewrite (proj1 (Source _)) in Imported. assert (synchronized = fresh) as -> by congruence.
  rewrite (proj2 (Source _) _) in Reduce. destruct (Return _ _ _ _ _ _ Reduce) as (-> & -> & ->).
  cbn [reconcile] in Export. rewrite (proj1 (Target _)), Map, (shared_snapshot_round_trip _ _ _ Refresh) in Export.
  injection Export as <-. rewrite <- Map. destruct w. split; reflexivity.
Qed.

Lemma identity_ticket program s pid parent ep b base c d :
  ProgramLink.linked = Some program -> identity_reply (globalenv program) pid parent ep c d ->
  at_control pid parent ep b base c s -> c_ticket s pid /\ can_replay s pid.
Proof.
  intros Linked Reply (old & bytes & archived & Found & Idle & Map & Size & Import).
  unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  assert (Replay : can_replay s pid).
  { eapply (replay_kernel program pid parent ep b base c); [exact Linked| |].
      - exists old,bytes,archived. unfold visible_mapping. rewrite Uses. auto 8.
      - intros w bs m new Here Current Synced Again. exists CStep. eexists.
        destruct Reply as (Src & Dst & _ & Enabled & _).
        eapply Scheduled with (original:=c m) (synchronized:=new) (w':=w) (region:=mapping w) (l:=Running (d new));
          [exact Here|reflexivity| | |].
        + rewrite (proj1 (Src m)),Current. exact Again.
        + rewrite (proj2 (Src m) new). apply Enabled.
        + cbn [reconcile]. rewrite (proj1 (Dst new)),Current. exact (shared_snapshot_round_trip _ _ _ Again). }
  split; [split; [|now right]|exact Replay].
  intros prog a Link _ _ whole _ q st sync Present Active Before out reduced Reduce _.
    assert (prog = program) as -> by congruence.
    change (current_process s pid = Some q) in Present. rewrite Found in Present. injection Present as <-.
    cbn [life] in Active. injection Active as <-. destruct Reply as (Src & Dst & _ & _ & Return).
    rewrite (proj2 (Src _) _) in Reduce. destruct (Return _ _ _ _ _ _ Reduce) as (_ & Eq & _).
    injection Eq as ->. rewrite (proj1 (Dst _)). left. apply Mem.unchanged_on_refl.
Qed.

Lemma identity_unless_killed points program s pid parent ep b base c d event after :
  ProgramLink.linked = Some program -> identity_reply (globalenv program) pid parent ep c d ->
  at_control pid parent ep b base c s -> production_step program (linux points) s event after ->
  event_process event = Some pid -> event <> SigkillDelivered pid ->
  event = KernelEvent (ProcessAction pid CStep) /\ visible_mapping after (Some pid) = visible_mapping s (Some pid) /\
  at_control pid parent ep b base d after.
Proof.
  intros Linked Reply (old & bytes & archived & Found & Idle & Map & Size & Import) Move Selected Clean.
  unfold visible_mapping in Map. destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  destruct (kernel_unless_killed points program s pid _ (c archived) event _ Linked Found eq_refl Idle Uses
    (proj1 (proj2 (proj2 Reply)) archived) Move Selected Clean) as (op & next & -> & Schedule & Project).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  destruct (identity_schedule _ _ _ _ _ _ _ _ _ _ _ _ _ Reply Found Map Refresh Schedule) as (-> & ->).
  set (p := process parent ep (Running (c archived))) in *.
  assert (Resume : projected_action (linux points) s pid CStep (update_life (host_of s) pid p (Running (d fresh))) =
      project_kernel (linux points) s (ProcessAction pid CStep) (ordinary_resume s pid p (d fresh) (Some (shared_view b bytes)))).
  { unfold projected_action, ordinary_resume, runtime_for. rewrite Uses, <- Map. unfold host_of.
    destruct (runtime s) as [[ps view sem adj] now sleeps]. reflexivity. }
  split; [reflexivity|]. split.
  { rewrite Project, Resume, (resumed_visible _ _ _ _ _ _ _ Uses). unfold visible_mapping. now rewrite Uses. }
  rewrite Project, Resume. exists bytes, bytes, fresh.
  refine (conj (ordinary_resume_process _ s pid p _ _) (conj _ (conj (resumed_visible _ _ _ _ _ _ _ Uses)
    (conj eq_refl Direct)))).
  unfold ordinary_resume, runtime_for. cbn [project_kernel merge_runtime pending_sleeps runtime]. rewrite Uses. exact Idle.
Qed.

Theorem deadline_identity_reply points program call run n stop pid parent ep b base c d :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> identity_reply (globalenv program) pid parent ep c d ->
  at_control pid parent ep b base c (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    private_span run pid n (S j) /\ at_control pid parent ep b base d (at_state run (S j)).
Proof.
  intros Linked Exec Healthy Time End Reply Start.
  destruct (deadline_selection _ _ _ _ _ _ _ _ Exec Time End Start (at_control_peer points program _ _ _ _ _ _)
    ltac:(intros s H; eapply control_running; exact H))
    as (j & event & Range & Wait & Here & Action & Selected & Move & Limit).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j, event; now split).
  destruct (identity_unless_killed _ _ _ _ _ _ _ _ _ _ _ _ Linked Reply Here Move Selected
    ltac:(intro Eq; subst event;exact (Clean I))) as (-> & Same & Next).
  pose proof (proj1 (identity_ticket _ _ _ _ _ _ _ _ _ Linked Reply Here)) as Cert.
  assert (Bounds : (n <= j < stop)%nat) by (split; [lia|exact (Limit Cert)]).
  exists j. exact (conj Bounds (conj Action (conj (span_tick _ _ _ _ Wait Action Cert Same) Next))).
Qed.

Theorem bounded_identity_reply points program call run n stop pid parent ep b base c d :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> identity_reply (globalenv program) pid parent ep c d ->
  at_control pid parent ep b base c (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    private_span run pid n (S j) /\ at_control pid parent ep b base d (at_state run (S j)).
Proof. intros L E H T D. exact (deadline_identity_reply _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D)). Qed.

Definition getpid_external : Clight.fundef := Ctypes.External
  (EF_external "getpid" (mksignature [] AST.Xint cc_default)) [] Ctypesdefs.tint cc_default.

Lemma getpid_reply ge pid parent ep k :
  identity_reply ge pid parent ep (Callstate getpid_external [] k) (Returnstate (pid_result pid) k).
Proof.
  split; [intro; split; reflexivity|]. split; [intro; split; reflexivity|]. split; [intro; right; now left|].
  split; [intros; apply ReducePID|].
  intros w archived fresh op l w'. apply (proj1 (WorkerEntry.getpid_contract_matches_core MmapGuard.linux_step ge pid
    (process parent ep (Running (Callstate getpid_external [] k archived))) w (mksignature [] AST.Xint cc_default)
    [] cc_default k fresh op l w')).
Qed.

Lemma errno_reply ge pid parent ep k :
  identity_reply ge pid parent ep (Callstate ConfigNumberEntry.number_errno_external [] k) (Returnstate ep k).
Proof.
  split; [intro; split; reflexivity|]. split; [intro; split; reflexivity|]. split; [intro; right; right; now left|].
  split; [intros; apply ReduceErrno|].
  intros w archived fresh op l w' Step. inversion Step; subst;
    try solve [match goal with H : local_c_state _ |- _ => inversion H end]. repeat split; reflexivity.
Qed.
