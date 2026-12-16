From Coq Require Import List ZArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution.
From SemFlow Require ProductionDiagnostics ProductionFileOpen ProductionInput ProductionKill ProductionLibc
  ProductionOutputFile ProductionSignalSetup ProductionUnmap.

Definition at_clock s now := production_state (timed_host (host_of s) now (pending_sleeps (runtime s)))
  (launch s) (active_output s) (disk_input s) (disk_output s) (acquired_resources s) (output_handle s)
  (libc s) (timeline s) (sigchld_configured s) (pending_sigkills s) (root_mapping_detached s).

Lemma at_current_clock s : at_clock s (monotonic_now (runtime s)) = s.
Proof. destruct s as [[w time sleeps]]; reflexivity. Qed.

Lemma runtime_for_unmapped s actor : mapping (host_of s) = None -> runtime_for s actor = runtime s.
Proof.
  intro Unmapped. unfold runtime_for. destruct (uses_shared_view s actor); [reflexivity|].
  unfold host_of in *. destruct (runtime s) as [[ps view sem adj] now sleeps]. cbn in Unmapped. now subst view.
Qed.

Lemma tick_only_changes_clock ext s future : mapping (host_of s) = None ->
  project_kernel ext s Tick (timed_host (host_of s) future (pending_sleeps (runtime s))) = at_clock s future.
Proof.
  intro Unmapped. unfold project_kernel, merge_runtime, at_clock, timed_actor, retain_child_mapping.
  cbn [timed_process_host monotonic_now pending_sleeps kernel_acquisitions uses_shared_view].
  rewrite List.app_nil_r, Unmapped.
  assert (Host : host_mapping (host_of s) None = host_of s).
  { destruct (host_of s) as [ps region sem adj]. cbn in Unmapped. now subst region. }
  destruct (root_mapping_detached s), (has_running_child (launch s) (host_of s)); now rewrite Host.
Qed.

Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma linux_external_at_clock points program pid reply s s' now :
  external_call (linux points) program pid reply s s' ->
  external_call (linux points) program pid reply (at_clock s now) (at_clock s' now).
Proof.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[OK Libc] | [Output | [[Unmapped Input] | [Reader | Impossible]]]]]]]].
  - left. destruct Print as [s pid p before imported reply after view updated Found Live Import Call Export].
    change (ProductionDiagnostics.scheduled_diagnostic pid reply (at_clock s now)
      (ProductionLibc.update_libc (at_clock s now) pid p after view updated)).
    eapply ProductionDiagnostics.ScheduleDiagnostic; try eassumption.
    destruct Call.
    + exact (@ProductionDiagnostics.PrintDiagnostic (at_clock s now) pid p log fmt operands k m m' bytes
        reply ret error emitted b ofs H H0 H1 H2 H3 H4 H5).
    + exact (@ProductionDiagnostics.LookupErrorText (at_clock s now) pid p log err k m m' ptr H H0 H1).
  - right; left. destruct Unmap.
    + change (ProductionUnmap.scheduled_munmap pid ExternalOK (at_clock s now)
        (ProductionUnmap.after_munmap (at_clock s now) pid p (Returnstate (int_arg 0) k m') true)).
      eapply ProductionUnmap.UnmapSucceeded; eassumption.
    + change (ProductionUnmap.scheduled_munmap pid CleanupFailed (at_clock s now)
        (ProductionUnmap.after_munmap (at_clock s now) pid p (Returnstate (int_arg (-1)) k m') false)).
      eapply ProductionUnmap.UnmapFailed; eassumption.
  - do 2 right; left.
    destruct Kill as [s pid p child before imported reply after view pending Owner Other Range Found Live Import Call Export].
    change (ProductionKill.scheduled_kill pid reply (at_clock s now)
      (ProductionKill.after_kill_reply (at_clock s now) pid p after view pending)).
    eapply ProductionKill.ScheduleKill; try eassumption.
    destruct Call as [k m target st Present Parent Running | k m target status Present Parent Zombie |
      k m m' Missing Errno | k m m' target Present Parent Errno].
    + exact (@ProductionKill.QueueKill (at_clock s now) pid p child k m target st Present Parent Running).
    + exact (@ProductionKill.KillAlreadyZombie (at_clock s now) pid p child k m target status Present Parent Zombie).
    + exact (@ProductionKill.KillNoSuchProcess (at_clock s now) pid p child k m m' Missing Errno).
    + exact (@ProductionKill.KillDenied (at_clock s now) pid p child k m m' target Present Parent Errno).
  - do 3 right; left. destruct Signal as [s pid p before imported reply after view configured Owner Found Live Import Call Export].
    change (ProductionSignalSetup.scheduled_signal_setup pid reply (at_clock s now)
      (ProductionSignalSetup.after_signal_setup (at_clock s now) pid p after view configured)).
    eapply ProductionSignalSetup.ScheduleSignalSetup; eassumption.
  - do 4 right; left. split; [exact OK|].
    destruct Libc as [s pid p before imported after view updated Found Live Import Call Export].
    change (ProductionLibc.scheduled_libc pid (at_clock s now) (ProductionLibc.update_libc (at_clock s now) pid p after view updated)).
    eapply ProductionLibc.ScheduledLibc; try eassumption.
    destruct Call as [before' after' rest Closed Free | before' after' log label attempt emitted Log Owner Report | before' after' Format].
    + exact (@ProductionLibc.ReleaseAfterRead (at_clock s now) pid p before' after' rest Closed Free).
    + exact (@ProductionLibc.ReportError (at_clock s now) pid p before' after' log label attempt emitted Log Owner Report).
    + exact (@ProductionLibc.FormatText (at_clock s now) pid p before' after' Format).
  - do 5 right; left. destruct Output as [s pid reply p before imported after view effects Found Live Import Call Export].
    change (ProductionOutputFile.output_management program pid reply (at_clock s now)
      (ProductionOutputFile.publish_output (at_clock s now) pid p after view effects)).
    eapply ProductionOutputFile.OutputManagement; try eassumption.
    destruct Call as [path k m m' fd err NoHandle Path Descriptor Errno | path k m m' err NoHandle Path Range Errno |
      fd dst k m info m' err Handle Stat Errno | fd dst k m m' err Handle Range Errno |
      fd k m m' err Handle Regular Errno | fd k m m' err Handle Range Errno |
      fd k m m' err Handle Errno | fd k m m' err Handle Range Except Errno].
    + exact (@ProductionOutputFile.OutputOpenSuccess program (at_clock s now) pid p path k m m' fd err NoHandle Path Descriptor Errno).
    + exact (@ProductionOutputFile.OutputOpenFailure program (at_clock s now) pid p path k m m' err NoHandle Path Range Errno).
    + exact (@ProductionOutputFile.OutputStatSuccess program (at_clock s now) pid p fd dst k m info m' err Handle Stat Errno).
    + exact (@ProductionOutputFile.OutputStatFailure program (at_clock s now) pid p fd dst k m m' err Handle Range Errno).
    + exact (@ProductionOutputFile.OutputTruncateSuccess program (at_clock s now) pid p fd k m m' err Handle Regular Errno).
    + exact (@ProductionOutputFile.OutputTruncateFailure program (at_clock s now) pid p fd k m m' err Handle Range Errno).
    + exact (@ProductionOutputFile.OutputCloseSuccess program (at_clock s now) pid p fd k m m' err Handle Errno).
    + exact (@ProductionOutputFile.OutputCloseFailure program (at_clock s now) pid p fd k m m' err Handle Range Except Errno).
  - do 6 right; left. split; [exact Unmapped|].
    destruct Input as [s pid p path mode k m allocated b fd err reply_mem Found Live Closed Path Mode Alloc Descriptor Errno |
      s pid p path mode k m m' err Found Live Closed Path Mode Range Errno |
      s pid p f k m Found Live Stream Owner |
      s pid p f dst k m info m' err Found Live Stream Owner Stat Errno |
      s pid p f dst k m m' err Found Live Stream Owner Range Errno].
    + exact (@ProductionFileOpen.FopenSuccess program (at_clock s now) pid p path mode k m allocated b fd err reply_mem
        Found Live Closed Path Mode Alloc Descriptor Errno).
    + exact (@ProductionFileOpen.FopenFailure program (at_clock s now) pid p path mode k m m' err
        Found Live Closed Path Mode Range Errno).
    + exact (@ProductionFileOpen.FilenoInput program (at_clock s now) pid p f k m Found Live Stream Owner).
    + exact (@ProductionFileOpen.FstatInputSuccess program (at_clock s now) pid p f dst k m info m' err Found Live Stream Owner Stat Errno).
    + exact (@ProductionFileOpen.FstatInputFailure program (at_clock s now) pid p f dst k m m' err Found Live Stream Owner Range Errno).
  - do 7 right; left. destruct Reader as [s session event next pid reply Ready Move Class Visible].
    destruct next; exact (@ProductionInput.ReaderExternal program (at_clock s now) session event _ pid reply Ready Move Class Visible).
  - contradiction.
Qed.

(* With no pending sleep for the selected process, its enabledness is
   independent of the monotonic clock in the unmapped, pre-output phase. *)
Theorem linux_idle_enabled_at_clock points program s pid now :
  mapping (host_of s) = None -> active_output s = None ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  pid_enabled program (linux points) pid s -> pid_enabled program (linux points) pid (at_clock s now).
Proof.
  intros Unmapped NoWriter Idle (event & after & Actor & Step).
  destruct Step as [s op next Timed | s out next out' result Open Step |
    s s' who reply p ef args ret cc operands k m Found Running Free Clock External |
    s who p st Queued Child Found Parent Running].
  - rewrite (runtime_for_unmapped _ _ Unmapped) in Timed.
    destruct (runtime s) as [w before requests] eqn:Runtime.
    cbn [pending_sleeps] in Idle.
    inversion Timed as [w' a r future Time | w' a r kind who local Free Move |
      w' a r who proc source mem req Free Present Live Imported Enter |
      w' a r who proc source mem req wake final view Pending Present Live Imported Wake Exported]; subst.
    + discriminate Actor.
    + assert (Runtime' : runtime_for (at_clock s now) (Some who) = timed_host w now requests).
      { rewrite runtime_for_unmapped; [|exact Unmapped]. unfold at_clock, host_of. now rewrite Runtime. }
      exists (ProductionExecution.KernelEvent (ProcessAction who kind)),
        (project_kernel (linux points) (at_clock s now) (ProcessAction who kind) (timed_host local now requests)).
      split; [exact Actor|]. apply ProductionKernel. cbn [timed_actor]. rewrite Runtime'. now apply ScheduleOrdinary.
    + assert (Runtime' : runtime_for (at_clock s now) (Some who) = timed_host w now requests).
      { rewrite runtime_for_unmapped; [|exact Unmapped]. unfold at_clock, host_of. now rewrite Runtime. }
      inversion Enter as [sg args ret cc ptr k mem0 seconds nanoseconds Loaded Normal]; subst.
      exists (ProductionExecution.KernelEvent (EnteredSleep who)),
        (project_kernel (linux points) (at_clock s now) (EnteredSleep who)
          (timed_host w now (PTree.set who (sleeping ptr seconds nanoseconds now k) requests))).
      split; [exact Actor|]. apply ProductionKernel. cbn [timed_actor]. rewrite Runtime'.
      eapply ScheduleBegin; try eassumption.
      match goal with Shape : _ = with_mem source mem |- _ => rewrite <- Shape end.
      econstructor; eassumption.
    + cbn [event_process] in Actor. injection Actor as <-. congruence.
  - congruence.
  - exists (ExternalEvent who reply), (at_clock s' now). split; [exact Actor|].
    eapply ProductionExternal; [exact Found|exact Running|exact Free|reflexivity|].
    apply linux_external_at_clock. exact External.
  - exists (SigkillDelivered who), (deliver_sigkill (at_clock s now) who p). split; [exact Actor|].
    eapply ProductionSigkill; eassumption.
Qed.
