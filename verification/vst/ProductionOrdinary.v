From Coq Require Import Arith.
From compcert Require Import Clight Events Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution.
From SemFlow Require ClightLocal MmapGuard ProcessLinuxFile ProcessSequential
  ProcessWritev ProductionProgress ProgramLink.

Local Lemma runtime_for_view s pid :
  let local := runtime_for s (Some pid) in
  processes (timed_process_host local) = processes (host_of s) /\
  mapping (timed_process_host local) = visible_mapping s (Some pid) /\
  pending_sleeps local = pending_sleeps (runtime s).
Proof. unfold runtime_for, visible_mapping. destruct (uses_shared_view s (Some pid)); repeat split. Qed.

Definition ordinary_resume before pid p (next : Clight.state) view :=
  let local := runtime_for before (Some pid) in
  timed_host (ProcessSequential.install_view (timed_process_host local) pid p (next, view))
    (monotonic_now local) (pending_sleeps local).

Lemma ordinary_resume_process ext s pid p next view :
  current_process (project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next view)) pid =
    Some (process (parent_pid p) (errno_cell p) (Running next)).
Proof.
  unfold current_process, host_of, project_kernel, merge_runtime, ordinary_resume,
    ProcessSequential.install_view, update_life, replace_processes.
  cbn [timed_process_host runtime processes]. apply PTree.gss.
Qed.

Theorem ordinary_view_enables_production program ext s pid p source next view :
  ProgramLink.linked = Some program -> current_process s pid = Some p -> life p = Running source ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  ProcessSequential.ordinary_view_step (globalenv program) (source, visible_mapping s (Some pid)) E0 (next, view) ->
  production_step program ext s (KernelEvent (ProcessAction pid CStep))
    (project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next view)).
Proof.
  intros Linked Found Live Idle Move.
  destruct (runtime_for_view s pid) as (Processes & Map & Sleeps).
  unfold ordinary_resume. apply ProductionKernel. cbn [timed_actor].
  destruct (runtime_for s (Some pid)) as [w now requests]; cbn in Processes, Map, Sleeps.
  apply ScheduleOrdinary.
  - now rewrite Sleeps.
  - exists program. split; [exact Linked|].
    apply MmapGuard.stock_schedule_is_linux_schedule.
    eapply ProcessSequential.ordinary_view_step_schedules; [|exact Live|exact Map|exact Move].
    change (PTree.get pid (processes w) = Some p). now rewrite Processes.
Qed.

Local Lemma view_step_has_local_source ge source mapping next view :
  ProcessSequential.ordinary_view_step ge (source, mapping) E0 (next, view) -> ClightLocal.local_c_state source.
Proof.
  intros Step. inversion Step; subst.
  match goal with Ordinary : ClightLocal.ordinary_step _ (with_mem source _) next |- _ =>
    apply ClightLocal.ordinary_step_has_local_source in Ordinary; destruct source; exact Ordinary
  end.
Qed.

Local Lemma sleep_excludes_local now st req :
  enter_sleep now st req -> ~ ClightLocal.local_c_state st.
Proof. destruct 1. cbn [syscall ClightLocal.local_c_state]. exact (fun H => H). Qed.

Local Lemma writev_excludes_local pr fd bytes st result st' bytes' :
  ProcessWritev.regular_file_writev pr fd bytes st result st' bytes' -> ~ ClightLocal.local_c_state st.
Proof. destruct 1. cbn [syscall ClightLocal.local_c_state]. exact (fun H => H). Qed.

(* Classify the actual action of the selected process, including the
   production boundaries for writev, libc, sleeps and signal delivery. *)
Theorem ordinary_unless_killed program ext s pid p source next view event after :
  ProgramLink.linked = Some program -> current_process s pid = Some p -> life p = Running source ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  ProcessSequential.ordinary_view_step (globalenv program) (source, visible_mapping s (Some pid)) E0 (next, view) ->
  production_step program ext s event after -> event_process event = Some pid -> event <> SigkillDelivered pid ->
  event = KernelEvent (ProcessAction pid CStep) /\
  after = project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next view).
Proof.
  intros Linked Found Live Idle Move Step Selected Healthy.
  unfold current_process in Found.
  pose proof (view_step_has_local_source _ _ _ _ _ Move) as Local.
  inversion Step as [before op local Timed | before file local file' result Open Write |
    before result who reply pr ef args ret cc operands k m At RunningAt Asleep Clock Reply |
    before who pr st Signal Other At Parent RunningAt]; subst before event after.
  - unfold ordinary_resume.
    destruct (runtime_for_view s pid) as (Processes & Map & Sleeps).
    inversion Timed as [w now requests future Future | w now requests kind who w' Awake Schedule |
      w now requests who pr st imported req Awake At RunningAt Import Enter |
      w now requests who pr st imported req wake st' region Waiting At RunningAt Import Wake Export]; subst op.
    + discriminate Selected.
    + cbn [event_process] in Selected. injection Selected as SamePid. subst who. cbn [timed_actor] in *.
      match goal with Runtime : timed_host _ _ _ = runtime_for _ _ |- _ =>
        rewrite <- Runtime in Processes, Map |- *
      | Runtime : runtime_for _ _ = timed_host _ _ _ |- _ =>
        rewrite Runtime in Processes, Map |- * end.
      destruct Schedule as (linked & Link & Schedule). assert (linked = program) as -> by congruence.
      cbn in Processes, Map.
      inversion Move as [from to from_view to_view synced Imported Ordinary Exported]; subst.
      destruct (ProcessLinuxFile.linux_local_schedule_forced (globalenv program) w pid p source
        synced next view kind w') as (Kind & Resume).
      * change (PTree.get pid (processes w) = Some p). now rewrite Processes.
      * exact Live.
      * now rewrite Map.
      * now apply MmapGuard.LinuxOrdinary.
      * now rewrite Map.
      * exact Schedule.
      * subst kind w'. split; reflexivity.
    + cbn [event_process] in Selected. injection Selected as SamePid. subst who. cbn [timed_actor] in *.
      match goal with Runtime : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- Runtime in Processes
      | Runtime : runtime_for _ _ = timed_host _ _ _ |- _ => rewrite Runtime in Processes end.
      cbn in Processes. rewrite Processes in At. assert (pr = p) as -> by congruence.
      assert (st = source) as -> by congruence.
      assert (NotSleep : ClightLocal.local_c_state (with_mem source imported)) by now destruct source.
      exfalso. exact (sleep_excludes_local _ _ _ Enter NotSleep).
    + cbn [event_process] in Selected. injection Selected as SamePid. subst who. cbn [timed_actor] in *.
      match goal with Runtime : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- Runtime in Sleeps
      | Runtime : runtime_for _ _ = timed_host _ _ _ |- _ => rewrite Runtime in Sleeps end.
      cbn in Sleeps. rewrite Sleeps, Idle in Waiting. discriminate.
  - cbn [event_process] in Selected. injection Selected as Owner.
    destruct (runtime_for_view s pid) as (Processes & _ & _).
    rewrite <- Owner in Processes.
    inversion Write as [|w now requests out pr st synced reply st' bytes region Awake At RunningAt Import Call Export]; subst.
    assert (Host : processes w = processes (host_of s)).
    { match goal with R : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- R in Processes
        | R : runtime_for _ _ = timed_host _ _ _ |- _ => rewrite R in Processes end.
      exact Processes. }
    rewrite Host in At. assert (pr = p) as -> by congruence.
    assert (st = source) as -> by congruence.
    assert (NotWrite : ClightLocal.local_c_state (with_mem source synced)) by now destruct source.
    exfalso. exact (writev_excludes_local _ _ _ _ _ _ _ Call NotWrite).
  - cbn [event_process] in Selected. injection Selected as <-.
    unfold current_process in At.
    assert (pr = p) as -> by congruence.
    assert (source = Callstate (Ctypes.External ef args ret cc) operands k m) as -> by congruence.
    exact (False_rect _ Local).
  - exfalso. apply Healthy. cbn [event_process] in Selected. congruence.
Qed.

Theorem selected_ordinary_view_step program ext s pid p source next view event after :
  ProgramLink.linked = Some program -> current_process s pid = Some p -> life p = Running source ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  ProcessSequential.ordinary_view_step (globalenv program) (source, visible_mapping s (Some pid)) E0 (next, view) ->
  production_step program ext s event after -> event_process event = Some pid -> ~ fault_event event ->
  event = KernelEvent (ProcessAction pid CStep) /\
  after = project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next view).
Proof.
  intros Linked Found Live Idle Move Step Selected Clean. eapply ordinary_unless_killed; try eassumption.
  intro Killed. subst event. exact (Clean I).
Qed.

(* A phase invariant supplies the refreshed view after peer actions. A
   finite budget can then be composed from these actual selected steps. *)
Theorem fair_selected_ordinary_view_step program ext call run n pid (phase : ProductionState -> Prop)
    (successor : ProductionState -> ProcessSequential.process_view) :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  (forall j event, action_at run j = Some event -> event_process event = Some pid -> ~ fault_event event) ->
  phase (at_state run n) ->
  (forall s, phase s -> ~ returned call s /\ exists p source,
    current_process s pid = Some p /\ life p = Running source /\
    PTree.get pid (pending_sleeps (runtime s)) = None /\
    ProcessSequential.ordinary_view_step (globalenv program) (source, visible_mapping s (Some pid)) E0 (successor s)) ->
  (forall s event s', phase s -> production_step program ext s event s' ->
    event_process event <> Some pid -> phase s') ->
  exists j p source, (n <= j)%nat /\ phase (at_state run j) /\
    current_process (at_state run j) pid = Some p /\ life p = Running source /\
    ProcessSequential.ordinary_view_step (globalenv program)
      (source, visible_mapping (at_state run j) (Some pid)) E0 (successor (at_state run j)) /\
    action_at run j = Some (KernelEvent (ProcessAction pid CStep)) /\
    at_state run (S j) = project_kernel ext (at_state run j) (ProcessAction pid CStep)
      (ordinary_resume (at_state run j) pid p (fst (successor (at_state run j))) (snd (successor (at_state run j)))).
Proof.
  intros Linked Exec Fair Healthy Start Enabled Peers.
  assert (Active : forall s, phase s -> ~ returned call s /\ pid_enabled program ext pid s).
  { intros s Here. destruct (Enabled s Here) as (Running & p & source & Found & Live & Idle & Move).
    destruct (successor s) as [next view].
    split; [exact Running|].
    exists (KernelEvent (ProcessAction pid CStep)),
      (project_kernel ext s (ProcessAction pid CStep) (ordinary_resume s pid p next view)).
    split; [reflexivity | eapply ordinary_view_enables_production; eassumption]. }
  destruct (ProductionProgress.fair_phase_selects_process _ _ _ _ _ _ _ Exec Fair Start Active Peers)
    as (j & event & Later & Here & Action & Selected & Step).
  destruct (Enabled _ Here) as (_ & p & source & Found & Live & Idle & Move).
  destruct (successor (at_state run j)) as [next view] eqn:Target.
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found Live Idle Move Step Selected
    (Healthy _ _ Action Selected)) as (-> & Result).
  exists j, p, source. rewrite Target.
  exact (conj Later (conj Here (conj Found (conj Live (conj Move (conj Action Result)))))).
Qed.
