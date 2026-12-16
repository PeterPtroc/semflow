From Coq Require Import List ZArith.
From compcert Require Import AST Clight Coqlib Ctypesdefs Integers Maps Memdata Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProcessKernelControls ProcessOrdinaryProjection
  ProcessProjectionLifecycle ProcessSleep ProductionConcurrentFork ProductionExecution ProductionRootKernel
  ProductionSemop ProductionTraceAcquire SysV.
From SemFlow Require MmapGuard ProductionDiagnostics ProgramLink TraceAtomic TraceLockedEntry TraceRecordProof.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation vint := TraceRecordProof.vint.
Local Notation offset := TraceAtomic.trace_count_offset.

(* The observed load determines both the word in the common backing and
   the continuation to install. No new injection or private copy is needed. *)
Theorem count_read_projects_controls ge run n pid b base i j controls view target common :
  let w := host_of (at_state run n) in let next := host_of (at_state run (S n)) in
  count_read run n pid b base i -> mapping w = Some view ->
  running_controls_project ge w j controls view target common ->
  mapping next = Some view /\ Mem.loadv Mint32 common (Vptr target offset) = Some (vint i) /\
  exists ctl k p, PTree.get pid controls = Some ctl /\ PTree.get pid (processes w) = Some p /\
    with_mem ctl common = TraceAtomic.trace_acquire_call TraceLockedEntry.acquire_sig
      TraceLockedEntry.acquire_types tuint cc_default target k common /\
    reduce clight_internal_step ge pid p w (with_mem ctl common) CStep
      (Running (Returnstate (vint i) k common)) w /\
    running_controls_project ge next j (PTree.set pid (Returnstate (vint i) k common) controls) view target common.
Proof.
  intros w next (_ & _ & bytes & fresh & _ & _ & Read & Map & Same & p & raw & k & ev & actor & who & task & code & rb &
    Present & Life & Sync & Changed) Actual Project.
  change (mapping w = Some (shared_view b bytes)) in Map.
  fold next w in Same, Changed.
  assert (view = shared_view b bytes) as -> by congruence.
  destruct (Project _ _ _ Present Life) as (ctl & m & Ctl & Import & Backing & Globals & Blocks & Related).
  change (import_shared (mapping w) raw = Some fresh) in Sync. rewrite Map in Sync.
  change (import_shared (Some (shared_view b bytes)) raw = Some m) in Import.
  assert (m = fresh) as -> by congruence.
  change (j pid b = Some (target, 0)) in Backing.
  unfold TraceLockedEntry.at_trace_count_acquire, TraceAtomic.trace_acquire_call, syscall in Related.
  cbn [with_mem] in Related.
  inversion Related as [|? ? args ? cont ? ? Values Cont Inj|]; subst.
  assert (Memory : Mem.inject (j pid) fresh common).
  { pose proof (state_projects_dry_memory _ _ _ Related) as Memory. now destruct ctl. }
  assert (Load : Mem.loadv Mint32 common (Vptr target offset) = Some (vint i)).
  { exact (ProcessKernelControls.load_int_projects _ _ _ _ _ Mint32 (Ptrofs.unsigned offset) _ Memory Backing Read). }
  assert (Args : args = (Vptr target offset :: int_arg 2 :: nil)%list).
  { unfold int_arg in *. repeat match goal with
    | H : Val.inject_list _ (_ :: _) _ |- _ => inversion H; subst; clear H
    | H : Val.inject_list _ nil _ |- _ => inversion H; subst; clear H
    | H : Val.inject _ (Vint _) _ |- _ => inversion H; subst; clear H
    | H : Val.inject _ (Vptr _ _) _ |- _ => inversion H; subst; clear H
    end.
    match goal with H : j pid b = Some _ |- _ => rewrite Backing in H; injection H as <- <- end.
    now rewrite Ptrofs.add_zero. }
  subst args. split; [exact (eq_trans Same Map)|]. split; [exact Load|].
  exists ctl, cont, p. split; [exact Ctl|]. split; [exact Present|].
  assert (Call : with_mem ctl common = TraceAtomic.trace_acquire_call TraceLockedEntry.acquire_sig
    TraceLockedEntry.acquire_types tuint cc_default target cont common).
  { unfold TraceAtomic.trace_acquire_call, syscall. destruct ctl; cbn [with_mem] in *; congruence. }
  split; [exact Call|]. split; [rewrite Call; apply ReduceAcquireLoad; exact Load|].
  intros peer pr st Found Active. rewrite Changed in Found. cbn [update_life replace_processes processes] in Found.
  destruct (peq peer pid) as [->|Other].
  - rewrite PTree.gss in Found. injection Found as <-. cbn [life] in Active. injection Active as <-.
    eexists _, fresh. rewrite PTree.gss. split; [reflexivity|].
    split; [eapply synced_import_idempotent; exact Sync|].
    refine (conj Backing (conj Globals (conj Blocks _))). constructor; [constructor|exact Cont|exact Memory].
  - rewrite PTree.gso in Found by exact Other.
    destruct (Project _ _ _ Found Active) as (src & synced & Src & Rest).
    exists src, synced. rewrite PTree.gso by exact Other. now split.
Qed.

Local Lemma stock_commit ge pid p w st batch l after :
  reduce MmapGuard.linux_step ge pid p w st (SemopEnded batch Committed) l after ->
  reduce clight_internal_step ge pid p w st (SemopEnded batch Committed) l after.
Proof. intro Step. inversion Step; subst. eapply ReduceSemop; eassumption. Qed.

Local Lemma committed_fragment w pid batch next :
  production_fragment_step MmapGuard.linux_step w pid (SemopEnded batch Committed) next ->
  clight_production_fragment w pid (SemopEnded batch Committed) next /\
  exists p st, PTree.get pid (processes next) = Some p /\ life p = Running st.
Proof.
  intros (program & Linked & Move).
  destruct (ProcessKernelControls.sysv_successful_reply _ _ _ _ _ _ _ Move eq_refl)
    as (p & before & synced & fd & args & k & reduced & Present & Live & Import & Call & Reduction & _ & _ & _ & At & _).
  split; [|eexists _, _; split; [exact At|reflexivity]].
  exists program. split; [exact Linked|].
  inversion Move as [w0 changed self pr original m op result region Here RunningAt Refresh Step Export]; subst.
  eapply Scheduled; [exact Here|exact RunningAt|exact Refresh| |exact Export].
  now apply stock_commit.
Qed.

Lemma attached_batch_fragment program ext call run n pid sid batch :
  execution program ext call run -> batch_event run n pid sid batch Committed ->
  uses_shared_view (at_state run n) (Some pid) = true ->
  clight_production_fragment (host_of (at_state run n)) pid (SemopEnded batch Committed) (host_of (at_state run (S n))).
Proof.
  intros Exec [Action _] Uses. pose proof (proj2 Exec n) as Move. rewrite Action in Move.
  destruct Move as [_ Move]. inversion Move; subst.
  match goal with Timed : timed_step _ _ _ _ |- _ =>
    cbn [timed_actor] in Timed; unfold runtime_for in Timed; rewrite Uses in Timed;
    inversion Timed; subst
  end.
  match goal with Step : production_fragment_step _ _ _ _ ?next, Runtime : timed_host _ _ _ = runtime _ |- _ =>
    destruct (committed_fragment _ _ _ _ Step) as (Fragment & p & st & Found & Live);
    pose proof (attached_reply_host ext _ pid (SemopEnded batch Committed) next p st Uses Found Live) as Host;
    unfold projected_action in Host; rewrite <- Runtime in Host; cbn [monotonic_now pending_sleeps] in Host;
    unfold host_of at 1; rewrite <- Runtime; rewrite Host; exact Fragment
  end.
Qed.

Theorem batch_event_projects_controls program ext call run n pid sid batch j controls view target common :
  let w := host_of (at_state run n) in let next := host_of (at_state run (S n)) in
  ProgramLink.linked = Some program -> execution program ext call run -> batch_event run n pid sid batch Committed ->
  uses_shared_view (at_state run n) (Some pid) = true -> mapping w = Some view ->
  running_controls_project (globalenv program) w j controls view target common ->
  exists p fd args k reduced,
    PTree.get pid (processes w) = Some p /\
    (exists ctl, PTree.get pid controls = Some ctl /\ with_mem ctl common = Callstate fd args k common) /\
    reduce clight_internal_step (globalenv program) pid p w (Callstate fd args k common) (SemopEnded batch Committed)
      (Running (Returnstate (Vint Int.zero) k common)) reduced /\
    semaphore_set next = semaphore_set reduced /\ adjustments next = adjustments reduced /\
    mapping next = Some view /\ running_controls_project (globalenv program) next j
      (PTree.set pid (Returnstate (Vint Int.zero) k common) controls) view target common.
Proof.
  intros w next Linked Exec Event Uses Map Project.
  exact (successful_sysv_preserves_controls program w pid _ next Int.zero j controls view target common Linked
    (attached_batch_fragment _ _ _ _ _ _ _ _ Exec Event Uses) eq_refl Map Project).
Qed.
