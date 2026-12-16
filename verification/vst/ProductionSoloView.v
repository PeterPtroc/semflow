From Coq Require Import Arith Bool List Lia PArith ZArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClockFrame ProductionExecution
  ProductionSingleProcessSafety ProductionRuntimeInvariant.
From SemFlow Require ProcessWritev ProductionDiagnostics ProductionFileOpen ProductionInput ProductionKill
  ProductionLibc ProductionOutputFile ProductionSignalSetup ProductionUnmap.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition solo_view s := root_mapping_detached s = false \/ mapping (host_of s) = None.

Lemma solo_runtime s actor : solo_view s -> runtime_for s actor = runtime s.
Proof.
  intros [Attached|Empty]; [|now apply runtime_for_unmapped].
  unfold runtime_for,uses_shared_view. destruct actor; [now rewrite Attached|reflexivity].
Qed.

Lemma solo_import s actor : solo_view s -> visible_mapping s actor = mapping (host_of s).
Proof.
  unfold visible_mapping. intros [Attached|Empty].
  - unfold uses_shared_view. destruct actor; [now rewrite Attached|reflexivity].
  - now destruct uses_shared_view.
Qed.

Local Lemma solo_retained call w v :
  (forall pid p, PTree.get pid (processes w) = Some p -> pid = root_pid call) ->
  retain_child_mapping call w v = None.
Proof.
  intro Only. unfold retain_child_mapping. destruct has_running_child eqn:C; [|reflexivity].
  apply ProductionUnmap.running_child_characterizes_mapping_retention in C as (pid & p & st & Other & At & Live).
  contradiction (Other (Only _ _ At)).
Qed.

Local Lemma solo_merge s actor next :
  (forall pid p, PTree.get pid (processes (timed_process_host next)) = Some p -> pid = root_pid (launch s)) ->
  root_mapping_detached s = false \/ mapping (timed_process_host (merge_runtime s actor next)) = None.
Proof.
  intro Only. unfold merge_runtime. destruct (root_mapping_detached s); [right; now apply solo_retained|now left].
Qed.

Local Lemma external_view points program pid reply s s' :
  external_call (linux points) program pid reply s s' -> pid = root_pid (launch s) ->
  only_root_process (launch s) s' -> solo_view s'.
Proof.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[OK Libc] | [Output | [[Unmapped Input] | [Reader | Impossible]]]]]]]].
  all: intros Root Only.
  - destruct Print. apply (solo_merge s). exact Only.
  - destruct Unmap; [right; now apply solo_retained|now left].
  - destruct Kill. apply (solo_merge s). exact Only.
  - destruct Signal. apply (solo_merge s). exact Only.
  - destruct Libc. apply (solo_merge s). exact Only.
  - destruct Output. apply (solo_merge s). exact Only.
  - destruct Input; right; exact Unmapped.
  - destruct Reader as [s session event next pid reply Ready Move Class Visible].
    unfold uses_shared_view in Visible. rewrite Root,Pos.eqb_refl,andb_true_r in Visible.
    apply negb_true_iff in Visible. destruct next; left; exact Visible.
  - contradiction.
Qed.

Theorem solo_view_step points program s event s' :
  production_step program (linux points) s event s' ->
  only_root_process (launch s) s -> only_root_process (launch s) s' -> solo_view s'.
Proof.
  destruct 1 as [s op next Step|s out next out' result Open Step|
    s s' pid reply p ef args ret cc operands k m Found Running Free Clock External|
    s pid p st Queued Child Found Parent Running]; intros Before Only.
  - apply (solo_merge s). exact Only.
  - unfold project_output,write_output_bytes in *. destruct (aliased_paths _); apply (solo_merge s); exact Only.
  - exact (external_view _ _ _ _ _ _ External (Before _ _ Found) Only).
  - contradiction (Child (Before _ _ Found)).
Qed.

Lemma solo_tick ext s future : solo_view s ->
  project_kernel ext s Tick (timed_host (host_of s) future (pending_sleeps (runtime s))) = at_clock s future.
Proof.
  intros [Attached|Empty]; [|now apply tick_only_changes_clock].
  unfold project_kernel,merge_runtime,at_clock. rewrite Attached.
  cbn [kernel_acquisitions timed_process_host monotonic_now pending_sleeps]. rewrite app_nil_r.
  destruct s as [[[ps region sem undo] time sleeps]]. reflexivity.
Qed.

Lemma solo_begin ext s pid req : solo_view s ->
  host_of (project_kernel ext s (EnteredSleep pid)
    (timed_host (host_of s) (monotonic_now (runtime s)) (PTree.set pid req (pending_sleeps (runtime s))))) = host_of s.
Proof.
  unfold host_of,project_kernel,merge_runtime,retain_child_mapping.
  destruct s as [[[ps region sem undo] time sleeps]].
  cbn [runtime timed_process_host solo_view host_of mapping monotonic_now pending_sleeps].
  intros [Attached|Empty]; [now rewrite Attached|change (region = None) in Empty; subst region].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

Theorem solo_idle_at_clock points program s pid now :
  solo_view s ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  pid_enabled program (linux points) pid s -> pid_enabled program (linux points) pid (at_clock s now).
Proof.
  intros View Idle (event & after & Actor & Step).
  destruct Step as [s op next Timed | s out next out' result Open Step |
    s s' who reply p ef args ret cc operands k m Found Running Free Clock External |
    s who p st Queued Child Found Parent Running].
  - rewrite (solo_runtime _ _ View) in Timed.
    destruct (runtime s) as [w before requests] eqn:Runtime.
    cbn [pending_sleeps] in Idle.
    inversion Timed as [w' a r future Time | w' a r kind who local Free Move |
      w' a r who proc source mem req Free Present Live Imported Enter |
      w' a r who proc source mem req wake final view Pending Present Live Imported Wake Exported]; subst.
    + discriminate Actor.
    + assert (Runtime' : runtime_for (at_clock s now) (Some who) = timed_host w now requests).
      { rewrite solo_runtime; [|exact View]. unfold at_clock, host_of. now rewrite Runtime. }
      exists (ProductionExecution.KernelEvent (ProcessAction who kind)),
        (project_kernel (linux points) (at_clock s now) (ProcessAction who kind) (timed_host local now requests)).
      split; [exact Actor|]. apply ProductionKernel. cbn [timed_actor]. rewrite Runtime'. now apply ScheduleOrdinary.
    + assert (Runtime' : runtime_for (at_clock s now) (Some who) = timed_host w now requests).
      { rewrite solo_runtime; [|exact View]. unfold at_clock, host_of. now rewrite Runtime. }
      inversion Enter as [sg args ret cc ptr k mem0 seconds nanoseconds Loaded Normal]; subst.
      exists (ProductionExecution.KernelEvent (EnteredSleep who)),
        (project_kernel (linux points) (at_clock s now) (EnteredSleep who)
          (timed_host w now (PTree.set who (sleeping ptr seconds nanoseconds now k) requests))).
      split; [exact Actor|]. apply ProductionKernel. cbn [timed_actor]. rewrite Runtime'.
      eapply ScheduleBegin; try eassumption.
      match goal with Shape : _ = with_mem source mem |- _ => rewrite <- Shape end.
      econstructor; eassumption.
    + cbn [event_process] in Actor. injection Actor as <-. congruence.
  - rewrite (solo_runtime _ _ View) in Step.
    remember (runtime s) as rt eqn:R in Step. destruct rt as [w clock r].
    inversion Step; subst. eexists _,_. split; [exact Actor|]. eapply ProductionOutput; [exact Open|].
    rewrite solo_runtime by exact View. cbn [at_clock runtime].
    unfold host_of. rewrite <- R. cbn [timed_process_host pending_sleeps].
    eapply ProcessWritev.ScheduledWritev; eassumption.
  - exists (ExternalEvent who reply), (at_clock s' now). split; [exact Actor|].
    eapply ProductionExternal; [exact Found|exact Running|exact Free|reflexivity|].
    apply linux_external_at_clock. exact External.
  - exists (SigkillDelivered who), (deliver_sigkill (at_clock s now) who p). split; [exact Actor|].
    eapply ProductionSigkill; eassumption.
Qed.
