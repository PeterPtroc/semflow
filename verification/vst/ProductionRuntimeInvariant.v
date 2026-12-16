From Coq Require Import Bool List PArith ZArith Lia.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProductionExecution ProcessCore ProcessSleep.
From SemFlow Require MmapGuard Observation ProcessLinuxFile ProcessWritev ProductionDiagnostics ProductionFileOpen
  ProductionInput ProductionKill ProductionLibc ProductionOutputFile ProductionSignalSetup ProductionUnmap.

Import ListNotations.

Definition caller_update pid s s' :=
  exists p returned, current_process s pid = Some p /\
    processes (host_of s') =
      PTree.set pid (process (parent_pid p) (errno_cell p) (Running returned)) (processes (host_of s)) /\
    pending_sleeps (runtime s') = pending_sleeps (runtime s) /\ monotonic_now (runtime s') = monotonic_now (runtime s).

Local Ltac caller_frame := unfold caller_update; do 2 eexists; split; [eassumption | repeat split].

Theorem linux_external_updates_only_caller points program pid reply s s' :
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  caller_update pid s s'.
Proof.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - destruct Print. caller_frame.
  - destruct Unmap; caller_frame.
  - destruct Kill. caller_frame.
  - destruct Signal. caller_frame.
  - destruct Libc. caller_frame.
  - destruct Output. caller_frame.
  - destruct Input; caller_frame.
  - destruct (ProductionInput.reader_external_updates_caller _ _ _ _ _ Reader) as [p [returned [Found Updated]]].
    exists p, returned. split; [exact Found |]. rewrite Updated. split; [reflexivity |].
    destruct Reader as [before session event next who code Active Step Class Visible].
    unfold ProductionInput.project_reader. destruct next; split; reflexivity.
  - contradiction.
Qed.

Local Ltac no_new_acquisitions :=
  exists []; split; [symmetry; apply app_nil_r | intros resource []].

Local Lemma linux_external_acquisition_suffix points program pid reply s s' :
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  exists added, acquired_resources s' = acquired_resources s ++ added /\
    forall r, In r added -> ~ Observation.is_child_or_ipc r.
Proof.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - destruct Print. no_new_acquisitions.
  - destruct Unmap; no_new_acquisitions.
  - destruct Kill. no_new_acquisitions.
  - destruct Signal. no_new_acquisitions.
  - destruct Libc. no_new_acquisitions.
  - destruct Output as [before who code process pending imported returned view effects Present Running Sync Reply Export].
    exists (ProductionOutputFile.output_acquisitions effects). split; [reflexivity|].
    destruct Reply; cbn [ProductionOutputFile.acquire_output ProductionOutputFile.truncate_effects
      ProductionOutputFile.close_effects ProductionOutputFile.unchanged_effects ProductionOutputFile.output_acquisitions];
      try solve [intros resource []].
    intros resource [<- | []] [Bad | [Bad | Bad]]; discriminate Bad.
  - destruct Input; eexists; split; try reflexivity; try solve [intros resource []].
    intros resource [<- | []] [Bad | [Bad | Bad]]; discriminate Bad.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold ProductionInput.project_reader. destruct next; eexists; split; try reflexivity.
    all: intros resource Member; apply in_map_iff in Member as (a & <- & _);
      intros [Bad | [Bad | Bad]]; discriminate Bad.
  - contradiction.
Qed.

Theorem linux_step_acquisition_suffix points program s event s' :
  production_step program (ProductionDiagnostics.linux_integration points) s event s' ->
  exists added, acquired_resources s' = acquired_resources s ++ added /\
    forall r, In r added -> Observation.is_child_or_ipc r ->
      exists timed, event = ProductionExecution.KernelEvent timed /\ In r (kernel_acquisitions timed).
Proof.
  destruct 1 as [before timed next Step | before output next output' result Open Step |
                  before after pid code p ef args ret cc operands k m Found Running Idle Clock External |
                  before pid p st Queued Child Found Parent Running].
  - exists (kernel_acquisitions timed). split; [reflexivity|].
    intros r Member _. now exists timed.
  - unfold project_output, write_output_bytes. no_new_acquisitions.
  - destruct (linux_external_acquisition_suffix _ _ _ _ _ _ External) as (added & Appended & NoIPC).
    exists added. split; [exact Appended|]. intros r Member IPC. exact (False_rect _ (NoIPC _ Member IPC)).
  - no_new_acquisitions.
Qed.

Theorem linux_run_ipc_acquisition_has_kernel_event points program call run :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  forall n r, Observation.is_child_or_ipc r -> In r (acquired_resources (at_state run n)) ->
    exists i timed, (i < n)%nat /\ action_at run i = Some (ProductionExecution.KernelEvent timed) /\
      In r (kernel_acquisitions timed).
Proof.
  intros [Initial Steps] n. induction n as [|n IH]; intros r Kind Recorded.
  - destruct Initial as (_ & globals & m & fnblock & fn & argv & ep & cell & Linked & Loaded & Stderr & Globals &
      Main & Code & Args & Pid & Err & Processes & View & Semaphores & Adjustments & Sleeps & Launch & Active &
      Input & Output & Empty & _).
    now rewrite Empty in Recorded.
  - specialize (Steps n). destruct (action_at run n) as [event|] eqn:Action.
    + destruct Steps as [_ Step].
      destruct (linux_step_acquisition_suffix _ _ _ _ _ Step) as (added & Appended & Source).
      rewrite Appended in Recorded. apply in_app_or in Recorded as [Old|New].
      * destruct (IH r Kind Old) as (i & timed & Earlier & Observed & Member).
        exists i, timed. split; [lia|exact (conj Observed Member)].
      * destruct (Source r New Kind) as (timed & -> & Member).
        exists n, timed. split; [lia|exact (conj Action Member)].
    + destruct Steps as [Same _]. rewrite Same in Recorded.
      destruct (IH r Kind Recorded) as (i & timed & Earlier & Observed & Member).
      exists i, timed. split; [lia|exact (conj Observed Member)].
Qed.

Record ipc_registered root (ledger : list Observation.Resource) (w : Host) : Prop := {
  registered_child : forall pid p, pid <> root -> PTree.get pid (processes w) = Some p ->
    In (Observation.resource Observation.ChildProcess (Pos.to_nat pid)) ledger;
  registered_semaphore : forall sid values, semaphore_set w = Some (sid, values) ->
    In (Observation.resource Observation.SemaphoreSet (Z.to_nat (Integers.Int.unsigned sid))) ledger;
  registered_mapping : forall view, mapping w = Some view ->
    In (Observation.resource Observation.SharedMapping (Pos.to_nat (shared_block view))) ledger
}.

Local Lemma ipc_registered_append root ledger w added :
  ipc_registered root ledger w -> ipc_registered root (ledger ++ added) w.
Proof.
  intros [Children Semaphores Mapping]. constructor; intros; apply in_or_app; left; eauto.
Qed.

Local Lemma ipc_registered_update_life root ledger w pid p next :
  PTree.get pid (processes w) = Some p -> ipc_registered root ledger w ->
  ipc_registered root ledger (update_life w pid p next).
Proof.
  intros Found [Children Semaphores Mapping]. constructor; [|exact Semaphores|exact Mapping].
  intros peer proc Other Present. cbn [update_life replace_processes processes] in Present.
  destruct (Pos.eq_dec peer pid) as [->|Different].
  - eauto.
  - rewrite PTree.gso in Present by exact Different. eauto.
Qed.

Local Lemma ipc_registered_exit root ledger w pid :
  ipc_registered root ledger w -> ipc_registered root ledger (exit_semantics w pid).
Proof.
  intros [Children Semaphores Mapping]. constructor; [exact Children| |exact Mapping].
  intros sid values Present. cbn [exit_semantics semaphore_set] in Present.
  destruct (semaphore_set w) as [[old previous]|]; [|discriminate].
  injection Present as <- _. eapply Semaphores; reflexivity.
Qed.

Local Lemma ipc_registered_change_view root ledger w view :
  ipc_registered root ledger w ->
  (forall v, view = Some v -> exists old, mapping w = Some old /\ shared_block old = shared_block v) ->
  ipc_registered root ledger (host_mapping w view).
Proof.
  intros [Children Semaphores Mapping] Same. constructor; [exact Children|exact Semaphores|].
  intros v Present. destruct (Same _ Present) as (old & Mapped & Block).
  rewrite <- Block. now apply Mapping.
Qed.

Local Lemma exported_view_block view m next :
  export_shared view m = Some next ->
  forall v, next = Some v -> exists old, view = Some old /\ shared_block old = shared_block v.
Proof.
  intros Export v ->. destruct view as [old|]; [|discriminate].
  cbn [export_shared] in Export. destruct (Memory.Mem.loadbytes _ _ _ _); inversion Export; subst. eauto.
Qed.

Local Lemma ipc_registered_reduce transition ge root ledger w pid p st op next w' :
  reduce transition ge pid p w st op next w' -> ipc_registered root ledger w ->
  ipc_registered root (ledger ++ kernel_acquisitions (ProcessAction pid op)) w'.
Proof.
  destruct 1; intro Registered; try solve [now apply ipc_registered_append].
  - destruct (ipc_registered_append _ _ _ (kernel_acquisitions (ProcessAction pid (Forked child))) Registered)
      as [Children Semaphores Mapping]. constructor; [|exact Semaphores|exact Mapping].
    intros peer proc Other Present. cbn [after_fork processes] in Present.
    destruct (Pos.eq_dec peer child) as [->|Different].
    + apply in_or_app. right. now left.
    + rewrite PTree.gso in Present by exact Different. eauto.
  - apply ipc_registered_append. now apply ipc_registered_exit.
  - destruct (ipc_registered_append _ _ _ (kernel_acquisitions (ProcessAction pid (Reaped child status))) Registered)
      as [Children Semaphores Mapping]. constructor; [|exact Semaphores|exact Mapping].
    intros peer proc Other Present. cbn [after_reap replace_processes processes] in Present.
    assert (Different : peer <> child) by (intro Same; subst peer; rewrite PTree.grs in Present; discriminate).
    rewrite PTree.gro in Present by exact Different. eauto.
  - destruct (ipc_registered_append _ _ _ (kernel_acquisitions (ProcessAction pid (Mapped b (Integers.Int64.unsigned size))))
      Registered) as [Children Semaphores Mapping]. constructor; [exact Children|exact Semaphores|].
    intros v Present. cbn [replace_mapping mapping] in Present. injection Present as <-.
    apply in_or_app. right. now left.
  - destruct (ipc_registered_append _ _ _ (kernel_acquisitions (ProcessAction pid (SemaphoreCreated sid))) Registered)
      as [Children Semaphores Mapping]. constructor; [exact Children| |exact Mapping].
    intros id values Present. cbn [replace_set semaphore_set] in Present. injection Present as <- _.
    apply in_or_app. right. now left.
  - apply ipc_registered_append. destruct Registered as [Children Semaphores Mapping].
    constructor; [exact Children| |exact Mapping].
    intros id current Present. cbn [replace_set semaphore_set] in Present. injection Present as <- _.
    eapply Semaphores; eassumption.
  - apply ipc_registered_append. destruct Registered as [Children Semaphores Mapping].
    constructor; [exact Children|discriminate|exact Mapping].
  - apply ipc_registered_append. destruct Registered as [Children Semaphores Mapping].
    constructor; [exact Children| |exact Mapping].
    intros id current Present. cbn [after_semop semaphore_set] in Present. injection Present as <- _.
    eapply Semaphores; eassumption.
Qed.

Local Lemma reduce_keeps_caller transition ge w pid p st op next w' :
  reduce transition ge pid p w st op next w' ->
  PTree.get pid (processes w) = Some p -> PTree.get pid (processes w') = Some p.
Proof.
  destruct 1; intro Present; try exact Present.
  - cbn [after_fork processes]. rewrite PTree.gso by congruence. exact Present.
  - cbn [after_reap replace_processes processes]. rewrite PTree.gro by congruence. exact Present.
Qed.

Local Lemma ipc_registered_schedule transition ge root ledger w pid op w' :
  schedule transition ge w pid op w' -> ipc_registered root ledger w ->
  ipc_registered root (ledger ++ kernel_acquisitions (ProcessAction pid op)) w'.
Proof.
  destruct 1 as [before reduced caller p st shared op next view Found Active Imported Reduction Exported].
  intro Registered. apply ipc_registered_update_life.
  - change (PTree.get caller (processes reduced) = Some p). eapply reduce_keeps_caller; eassumption.
  - change (ipc_registered root (ledger ++ kernel_acquisitions (ProcessAction caller op)) (host_mapping reduced view)).
    apply ipc_registered_change_view.
    + eapply ipc_registered_reduce; eassumption.
    + destruct next; cbn [reconcile] in Exported.
      * eapply exported_view_block; exact Exported.
      * injection Exported as <-. intros v Mapped. now exists v.
Qed.

Local Lemma ipc_registered_timed transition root ledger before event after :
  timed_step transition before event after -> ipc_registered root ledger (timed_process_host before) ->
  ipc_registered root (ledger ++ kernel_acquisitions event) (timed_process_host after).
Proof.
  destruct 1 as [w now sleepers future Later | w now sleepers op pid next Idle Step |
     w now sleepers pid p st m req Idle Found Active Import Enter |
     w now sleepers pid p st m req wake next view Pending Found Active Imported Woke Exported];
    intro Registered; try solve [now apply ipc_registered_append].
  - destruct Step as (program & Linked & Step). eapply ipc_registered_schedule; eassumption.
  - apply ipc_registered_append. apply ipc_registered_update_life; [exact Found|].
    change (ipc_registered root ledger (host_mapping w view)).
    apply ipc_registered_change_view; [exact Registered|]. eapply exported_view_block; exact Exported.
Qed.

Local Lemma ipc_registered_runtime_for root ledger s actor :
  ipc_registered root ledger (host_of s) ->
  ipc_registered root ledger (timed_process_host (runtime_for s actor)).
Proof.
  intro Registered. unfold runtime_for. destruct (uses_shared_view s actor); [exact Registered|].
  now apply ipc_registered_change_view; [|discriminate].
Qed.

Local Lemma ipc_registered_merge root ledger s actor next :
  ipc_registered root ledger (host_of s) -> ipc_registered root ledger (timed_process_host next) ->
  ipc_registered root ledger (timed_process_host (merge_runtime s actor next)).
Proof.
  intros [_ _ MappingBefore] [Children Semaphores MappingAfter].
  constructor; [exact Children|exact Semaphores|].
  unfold merge_runtime, retain_child_mapping. cbn [timed_process_host mapping host_mapping].
  destruct (root_mapping_detached s); [|exact MappingAfter].
  destruct (has_running_child (launch s) (timed_process_host next)); [|discriminate].
  destruct (uses_shared_view s actor); assumption.
Qed.

Local Lemma ipc_registered_reply root ledger s pid p returned view :
  current_process s pid = Some p -> export_shared (visible_mapping s (Some pid)) (state_mem returned) = Some view ->
  ipc_registered root ledger (host_of s) ->
  ipc_registered root ledger (timed_process_host (merge_runtime s (Some pid)
    (timed_host (update_life (host_mapping (host_of s) view) pid p (Running returned))
      (monotonic_now (runtime s)) (pending_sleeps (runtime s))))).
Proof.
  intros Found Exported Registered. apply ipc_registered_merge; [exact Registered|].
  cbn [timed_process_host]. apply ipc_registered_update_life; [exact Found|].
  apply ipc_registered_change_view; [exact Registered|].
  intros v Present. unfold visible_mapping in Exported. destruct (uses_shared_view s (Some pid)).
  - eapply exported_view_block; eassumption.
  - cbn [export_shared] in Exported. congruence.
Qed.

Local Lemma linux_external_preserves_ipc_registered points program root ledger pid reply s s' :
  external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  ipc_registered root ledger (host_of s) -> ipc_registered root ledger (host_of s').
Proof.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]] Registered.
  - destruct Print. eapply ipc_registered_reply; eassumption.
  - destruct Unmap;
      apply ipc_registered_change_view; try (apply ipc_registered_update_life; assumption);
      cbn [update_life replace_processes mapping].
    + unfold retain_child_mapping. destruct has_running_child; intros v Present; [now exists v|discriminate].
    + intros v Present. now exists v.
  - destruct Kill. eapply ipc_registered_reply; eassumption.
  - destruct Signal. eapply ipc_registered_reply; eassumption.
  - destruct Libc. eapply ipc_registered_reply; eassumption.
  - destruct Output. eapply ipc_registered_reply; eassumption.
  - destruct Input; eapply ipc_registered_update_life; eassumption.
  - destruct (ProductionInput.reader_external_updates_caller _ _ _ _ _ Reader) as (p & returned & Found & Updated).
    rewrite Updated. now apply ipc_registered_update_life.
  - contradiction.
Qed.

Theorem linux_step_registers_live_ipc points program root s event s' :
  production_step program (ProductionDiagnostics.linux_integration points) s event s' ->
  ipc_registered root (acquired_resources s) (host_of s) -> ipc_registered root (acquired_resources s') (host_of s').
Proof.
  destruct 1 as [s timed next Step | s output next output' result Open Step |
                  s s' pid code p ef args ret cc operands k m Found Running Idle Clock External |
                  s pid p st Queued Child Found Parent Running]; intro Registered.
  - apply ipc_registered_merge; [now apply ipc_registered_append|].
    eapply ipc_registered_timed; [exact Step|now apply ipc_registered_runtime_for].
  - unfold project_output, write_output_bytes. cbn zeta.
    apply ipc_registered_merge; [exact Registered|].
    pose proof (ipc_registered_runtime_for root _ s (Some (ProcessWritev.file_owner output)) Registered) as LocalRegistered.
    inversion Step; subst;
      match goal with Eq : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- Eq in LocalRegistered end.
    cbn [timed_process_host] in LocalRegistered |- *.
    eapply ipc_registered_update_life; [eassumption|].
    eapply ipc_registered_change_view; [exact LocalRegistered|]. eapply exported_view_block; eassumption.
  - destruct (linux_external_acquisition_suffix _ _ _ _ _ _ External) as (added & Appended & _).
    rewrite Appended. apply ipc_registered_append. eapply linux_external_preserves_ipc_registered; eassumption.
  - apply ipc_registered_merge; [exact Registered|]. cbn [timed_process_host].
    apply ipc_registered_update_life; [exact Found|]. now apply ipc_registered_exit.
Qed.

Theorem linux_reachable_registers_live_ipc points program call s :
  reachable program (ProductionDiagnostics.linux_integration points) call s ->
  forall r, In r (live_resources call s) -> Observation.is_child_or_ipc r -> In r (acquired_resources s).
Proof.
  intro Reach. assert (Registered : ipc_registered (root_pid call) (acquired_resources s) (host_of s)).
  { induction Reach as [s Initial | s event s' Reach IH Active Step].
    - destruct Initial as (_ & globals & m & fnblock & fn & argv & ep & cell & _ & _ & _ & _ &
        _ & _ & _ & _ & _ & Processes & Mapping & Semaphores & _).
      constructor; [|congruence|congruence].
      intros pid p Other Present. rewrite Processes, PTree.gso, PTree.gempty in Present by exact Other.
      discriminate.
    - exact (linux_step_registers_live_ipc _ _ _ _ _ _ Step IH). }
  destruct Registered as [Children Semaphores Mapping].
  unfold live_resources, child_resources. intros r Member Kind.
  apply in_app_or in Member as [Child|Member].
  { apply in_map_iff in Child as ([pid p] & <- & Listed).
    apply filter_In in Listed as [Present Other]. cbn in Other.
    apply negb_true_iff, Pos.eqb_neq in Other.
    apply (Children pid p Other). now apply PTree.elements_complete. }
  apply in_app_or in Member as [Semaphore|Member].
  { destruct (semaphore_set (host_of s)) as [[sid values]|] eqn:Current; [|contradiction].
    destruct Semaphore as [<-|[]]. exact (Semaphores sid values eq_refl). }
  apply in_app_or in Member as [View|Member].
  { destruct (mapping (host_of s)) as [v|] eqn:Current; [|contradiction].
    destruct View as [<-|[]]. exact (Mapping v eq_refl). }
  exfalso. apply in_app_or in Member as [File|Member].
  { destruct (output_handle s) as [fd|]; [|contradiction].
    destruct File as [<-|[]]. destruct Kind as [Bad|[Bad|Bad]]; discriminate Bad. }
  apply in_app_or in Member as [File|Heap].
  - destruct (input_stream (libc s)) as [stream|]; [|contradiction].
    destruct (stream_pointer stream); try contradiction.
    destruct File as [<-|[]]. destruct Kind as [Bad|[Bad|Bad]]; discriminate Bad.
  - apply in_map_iff in Heap as (allocation & <- & _). destruct Kind as [Bad|[Bad|Bad]]; discriminate Bad.
Qed.

Theorem linux_run_live_ipc_has_kernel_event points program call run :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  forall n r, Observation.is_child_or_ipc r -> In r (live_resources call (at_state run n)) ->
    exists i timed, (i < n)%nat /\ action_at run i = Some (ProductionExecution.KernelEvent timed) /\
      In r (kernel_acquisitions timed).
Proof.
  intros Exec n r Kind Live. eapply linux_run_ipc_acquisition_has_kernel_event; [exact Exec|exact Kind|].
  eapply linux_reachable_registers_live_ipc.
  - exact (execution_reaches_states _ _ _ _ Exec n).
  - exact Live.
  - exact Kind.
Qed.

Local Lemma live_sleepers_runtime_for s actor :
  pending_sleeps_live (runtime_for s actor) <-> pending_sleeps_live (runtime s).
Proof. unfold runtime_for; now destruct (uses_shared_view s actor). Qed.

Local Lemma live_sleepers_merge_runtime s actor next :
  pending_sleeps_live (merge_runtime s actor next) <-> pending_sleeps_live next.
Proof. reflexivity. Qed.

Local Lemma caller_update_preserves_live_sleepers pid s s' :
  PTree.get pid (pending_sleeps (runtime s)) = None -> caller_update pid s s' ->
  pending_sleeps_live (runtime s) -> pending_sleeps_live (runtime s').
Proof.
  intros Idle [p [returned [Found [Updated [Sleeps Time]]]]] Live peer req Ticket.
  rewrite Sleeps in Ticket. assert (Other : peer <> pid) by (intro Eq; subst; congruence).
  destruct (Live _ _ Ticket) as [Began [pr [st [Present Running]]]].
  split; [now rewrite Time |]. exists pr, st; split; [|exact Running].
  change (current_process s' peer = Some pr). unfold current_process. now rewrite Updated, PTree.gso.
Qed.

Theorem linux_step_preserves_live_sleepers points program s event s' :
  production_step program (ProductionDiagnostics.linux_integration points) s event s' ->
  pending_sleeps_live (runtime s) -> pending_sleeps_live (runtime s').
Proof.
  destruct 1 as [s0 op next Step | s0 output next output' result Open Step |
                  s0 s1 pid reply pr ef args ret cc operands k m Found Life Idle Clock External |
                  s0 pid pr st Queued Other Found Parent Life]; intro Live.
  - apply live_sleepers_merge_runtime. eapply timed_step_preserves_live_sleepers; [exact Step |].
    now apply live_sleepers_runtime_for.
  - unfold project_output, write_output_bytes. destruct (aliased_paths (launch s0)); cbn [runtime].
    all: apply live_sleepers_merge_runtime.
    all: pose proof (proj2 (live_sleepers_runtime_for s0 (Some (ProcessWritev.file_owner output))) Live) as LocalLive.
    all: inversion Step; subst; clear Step;
      match goal with Eq : timed_host _ _ _ = runtime_for _ _ |- _ => rewrite <- Eq in LocalLive end.
    all: intros peer req Ticket; destruct (LocalLive peer req Ticket) as [Began [p [st [Present Running]]]].
    all: split; [exact Began |]; exists p, st; split; [|exact Running].
    all: cbn [timed_process_host update_life replace_processes processes];
      rewrite PTree.gso; [exact Present | intro Same; subst peer; cbn in Ticket; congruence].
  - eapply caller_update_preserves_live_sleepers; [exact Idle | | exact Live].
    eapply linux_external_updates_only_caller; exact External.
  - apply live_sleepers_merge_runtime. intros peer req Ticket.
    cbn [pending_sleeps] in Ticket.
    assert (Different : peer <> pid) by (intro Same; subst peer; rewrite PTree.grs in Ticket; discriminate).
    rewrite PTree.gro in Ticket by exact Different.
    destruct (Live peer req Ticket) as [Began [p [state [Present Running]]]].
    split; [exact Began |]. exists p, state. split; [|exact Running].
    cbn [timed_process_host update_life replace_processes processes exit_semantics].
    now rewrite PTree.gso.
Qed.

Theorem linux_reachable_sleepers_live points program call s :
  reachable program (ProductionDiagnostics.linux_integration points) call s -> pending_sleeps_live (runtime s).
Proof.
  induction 1 as [s Initial | s event s' Reach IH Active Step].
  - destruct Initial as [_ (globals & m & main & fn & argv & ep & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & NoSleeps & _)].
    intros pid req Ticket. rewrite NoSleeps, PTree.gempty in Ticket. discriminate.
  - eapply linux_step_preserves_live_sleepers; eassumption.
Qed.
