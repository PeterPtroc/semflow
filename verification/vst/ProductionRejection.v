From Coq Require Import Arith Bool Lia List PArith ZArith.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics ProductionFileOpen
  ProductionInput ProductionKill ProductionLibc ProductionMainReject ProductionOutputFile ProductionReadOpen
  ProductionRuntimeInvariant ProductionSignalSetup ProductionSingleProcessSafety ProductionUnmap.
Import ListNotations.

Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma run_action_precedes_return program ext call run i finish event :
  execution program ext call run -> returned call (at_state run finish) ->
  action_at run i = Some event -> i < finish.
Proof.
  intros Exec Returned Action. destruct (Nat.lt_ge_cases i finish) as [Earlier | Later]; [exact Earlier|].
  pose proof (returned_state_persists _ _ _ _ _ _ _ Exec eq_refl Returned Later) as Same.
  pose proof (proj2 Exec i) as Step. rewrite Action in Step.
  exact (False_rect _ (proj1 Step (eq_ind_r (returned call) Returned Same))).
Qed.

Lemma linux_run_acquisition_suffix points program call run first last :
  execution program (linux points) call run -> first <= last ->
  exists added, acquired_resources (at_state run last) = acquired_resources (at_state run first) ++ added.
Proof.
  intros [_ Steps] Range. induction Range as [|j Range [old Prefix]].
  - exists []. now rewrite app_nil_r.
  - specialize (Steps j). destruct (action_at run j) as [event|].
    + destruct (ProductionRuntimeInvariant.linux_step_acquisition_suffix _ _ _ _ _ (proj2 Steps)) as (new & Added & _).
      exists (old ++ new). now rewrite Added, Prefix, app_assoc.
    + exists old. now rewrite (proj1 Steps).
Qed.

Local Lemma linux_run_handle_count_monotone points program call run first last :
  execution program (linux points) call run -> first <= last ->
  file_handle_count (acquired_resources (at_state run first)) <= file_handle_count (acquired_resources (at_state run last)).
Proof.
  intros Exec Range. destruct (linux_run_acquisition_suffix _ _ _ _ _ _ Exec Range) as [added Extended].
  rewrite Extended, file_handle_count_app. lia.
Qed.

Definition output_not_opened s := output_handle s = None /\ active_output s = None.

Local Lemma linux_step_before_output_open points program s event s' :
  production_step program (linux points) s event s' -> output_not_opened s ->
  (output_not_opened s' /\ disk_input s' = disk_input s /\ disk_output s' = disk_output s) \/
  (exists pid, event = ExternalEvent pid ExternalOK /\ ProductionOutputFile.output_management program pid ExternalOK s s' /\
    file_handle_count (acquired_resources s') = S (file_handle_count (acquired_resources s))).
Proof.
  intros Step [NoHandle NoWriter].
  destruct Step as [s timed next Step | s out next out' reply Active Step |
    s s' pid code p ef args ret cc operands k m Found Running Idle Clock External |
    s pid p st Queued Child Found Parent Running].
  - left. exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
  - congruence.
  - cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
      ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
      ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
      ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
      ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
      ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
      ProductionInput.integrate_reader external_call] in External.
    destruct External as [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
    + destruct Print. left. exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + destruct Unmap; left; exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + destruct Kill. left. exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + destruct Signal. left. exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + destruct Libc. left. exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + inversion Output as [before who code' pr orig imported final view effects Present Live Sync Reply Export]; subst.
      inversion Reply; subst; try congruence.
      * right. exists pid. split; [reflexivity | split; [exact Output|]].
        cbn [ProductionOutputFile.publish_output ProductionOutputFile.acquire_output
          ProductionOutputFile.output_acquisitions acquired_resources].
        rewrite file_handle_count_app.
        change (file_handle_count (acquired_resources s) + 1 = S (file_handle_count (acquired_resources s)))%nat. lia.
      * left. exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + destruct Input; left; exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + destruct Reader as [before session event after who reply Ready Move Class Visible].
      unfold ProductionInput.project_reader. destruct after; left;
        exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
    + contradiction.
  - left. exact (conj (conj NoHandle NoWriter) (conj eq_refl eq_refl)).
Qed.

Local Lemma fopen_read_excludes_output_reply program call ep path mode k m s s' :
  single_root call ep (ProductionFileOpen.fopen_input path mode k m) s ->
  ~ ProductionOutputFile.output_management program (root_pid call) ExternalOK s s'.
Proof.
  intros Root Reply.
  inversion Reply as [before pid code p st imported after view effects Found Running Import Call Export]; subst.
  unfold current_process in Found. rewrite (root_processes _ _ _ _ Root), PTree.gss in Found.
  injection Found as <-. cbn [life] in Running. injection Running as <-.
  cbn [with_mem ProductionFileOpen.fopen_input syscall] in Call.
  inversion Call.
Qed.

Theorem linux_run_input_only_preserves_images points program call run finish :
  execution program (linux points) call run -> returned call (at_state run finish) ->
  (file_handle_count (acquired_resources (at_state run finish)) = O \/
   file_handle_count (acquired_resources (at_state run finish)) <= 1 /\ ProductionReadOpen.input_open_observed call run) ->
  forall n, output_not_opened (at_state run n) /\
    disk_input (at_state run n) = input_image call /\ disk_output (at_state run n) = output_image call.
Proof.
  intros Exec Returned Files. assert (Initial := proj1 Exec). assert (Steps := proj2 Exec).
  induction n as [|n [NoOutput [Input Output]]].
  - destruct Initial as (_ & globals & m & main & fn & argv & ep & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & Writer & In & Out & _ & Handle & _).
    exact (conj (conj Handle Writer) (conj In Out)).
  - specialize (Steps n). destruct (action_at run n) as [event|] eqn:Action.
    + destruct (linux_step_before_output_open _ _ _ _ _ (proj2 Steps) NoOutput) as
        [(NoOutput' & In & Out) | (pid & Event & Open & Increase)].
      * exact (conj NoOutput' (conj (eq_trans In Input) (eq_trans Out Output))).
      * exfalso.
        assert (Before : n < finish) by (eapply run_action_precedes_return; eassumption).
        pose proof (linux_run_handle_count_monotone _ _ _ _ (S n) finish Exec ltac:(lia)) as Bound.
        destruct Files as [Zero | (One & i & ep & path & mode & k & m & Fopen & Root & Increase')]; [lia|].
        assert (Earlier : i < finish) by (eapply run_action_precedes_return; eassumption).
        pose proof (linux_run_handle_count_monotone _ _ _ _ (S i) finish Exec ltac:(lia)) as OtherBound.
        destruct (Nat.lt_trichotomy i n) as [Less | [Same | More]].
        -- pose proof (linux_run_handle_count_monotone _ _ _ _ (S i) n Exec ltac:(lia)). lia.
        -- subst i. rewrite Event, Fopen in Action. injection Action as <-.
           exact (fopen_read_excludes_output_reply _ _ _ _ _ _ _ _ _ Root Open).
        -- pose proof (linux_run_handle_count_monotone _ _ _ _ (S n) i Exec ltac:(lia)). lia.
    + rewrite (proj1 Steps). exact (conj NoOutput (conj Input Output)).
Qed.

Theorem linux_run_no_ipc_from_final_ledger points program call run finish :
  execution program (linux points) call run -> returned call (at_state run finish) ->
  (forall r, In r (acquired_resources (at_state run finish)) -> ~ Observation.is_child_or_ipc r) ->
  forall n, ProductionComposition.no_ipc_acquisition call (at_state run n).
Proof.
  intros Exec Returned Ledger n r Listed Kind.
  assert (Recorded : In r (acquired_resources (at_state run n))).
  { apply in_app_or in Listed as [Already|Live]; [exact Already|].
    eapply ProductionRuntimeInvariant.linux_reachable_registers_live_ipc;
      [exact (execution_reaches_states _ _ _ _ Exec n)|exact Live|exact Kind]. }
  apply (Ledger r); [|exact Kind]. destruct (Nat.le_ge_cases n finish) as [Earlier | Later].
  - destruct (linux_run_acquisition_suffix _ _ _ _ _ _ Exec Earlier) as [added Extended].
    rewrite Extended. apply in_or_app. now left.
  - now rewrite (returned_state_persists _ _ _ _ _ _ _ Exec eq_refl Returned Later) in Recorded.
Qed.

Lemma returned_status_unique call s result other :
  main_return call s result -> main_return call s other -> result = other.
Proof.
  intros (p & m & Found & _ & Life) (q & m' & Found' & _ & Life').
  assert (p = q) as -> by congruence. congruence.
Qed.

Lemma no_ipc_state_shape call s :
  ProductionComposition.no_ipc_acquisition call s ->
  (forall pid p, current_process s pid = Some p -> pid = root_pid call) /\
  mapping (host_of s) = None /\ semaphore_set (host_of s) = None.
Proof.
  intro NoIPC. split.
  - intros pid p Found. destruct (Pos.eq_dec pid (root_pid call)) as [Same|Other]; [exact Same|].
    exfalso. apply (NoIPC (Observation.resource Observation.ChildProcess (Pos.to_nat pid))); [|now left].
    apply in_or_app. right. unfold live_resources. apply in_or_app. left. unfold child_resources.
    apply in_map_iff. exists (pid, p). split; [reflexivity|]. apply filter_In. split.
    + now apply PTree.elements_correct.
    + cbn. apply negb_true_iff. now apply Pos.eqb_neq.
  - split.
    + destruct (mapping (host_of s)) as [view|] eqn:View; [|reflexivity].
      exfalso. apply (NoIPC (Observation.resource Observation.SharedMapping (Pos.to_nat (shared_block view)))); [|now right; right].
      apply in_or_app. right. unfold live_resources. apply in_or_app. right. apply in_or_app. right.
      rewrite View. now left.
    + destruct (semaphore_set (host_of s)) as [[sid values]|] eqn:Sem; [|reflexivity].
      exfalso. apply (NoIPC (Observation.resource Observation.SemaphoreSet (Z.to_nat (Int.unsigned sid)))); [|now right; left].
      apply in_or_app. right. unfold live_resources. apply in_or_app. right.
      rewrite Sem. now left.
Qed.

Lemma no_ipc_or_open_resources_left call s :
  ProductionComposition.no_ipc_acquisition call s -> output_handle s = None ->
  input_stream (libc s) = None -> allocations (libc s) = [] -> live_resources call s = [].
Proof.
  intros NoIPC Output Input Heap. destruct (no_ipc_state_shape _ _ NoIPC) as (Only & View & Sem).
  unfold live_resources. rewrite Output, Input, Heap, View, Sem. cbn. rewrite app_nil_r.
  unfold child_resources.
  destruct (filter _ _) as [|[pid p] rest] eqn:Filtered; [reflexivity|].
  assert (Listed : In (pid, p) (filter (fun '(pid', _) => negb (Pos.eqb pid' (root_pid call)))
      (PTree.elements (processes (host_of s))))) by (rewrite Filtered; now left).
  apply filter_In in Listed as [Present Different]. apply PTree.elements_complete in Present.
  specialize (Only _ _ Present) as ->. now rewrite Pos.eqb_refl in Different.
Qed.

Theorem linux_rejected_read points program call run :
  execution program (linux points) call run -> ProductionMainReject.rejected_read call run ->
  (forall n, output_not_opened (at_state run n) /\ disk_input (at_state run n) = input_image call /\
    disk_output (at_state run n) = output_image call /\ ProductionComposition.no_ipc_acquisition call (at_state run n)) /\
  (forall n status, main_return call (at_state run n) status -> status = Int.one /\ live_resources call (at_state run n) = []) /\
  exists n, main_return call (at_state run n) Int.one.
Proof.
  intros Exec Read. destruct Read
    as (finish & ep & m & Returned & Root & In & Out & Closed & NoOutput & NoAllocations & Files).
  pose proof (root_input_ledger _ _ _ _ Root) as [NoIPC Bound].
  assert (Done : returned call (at_state run finish)) by now exists Int.one.
  pose proof (linux_run_no_ipc_from_final_ledger _ _ _ _ _ Exec Done NoIPC) as NoIPCAt.
  split.
  - assert (AllowedFiles : file_handle_count (acquired_resources (at_state run finish)) = O \/
      file_handle_count (acquired_resources (at_state run finish)) <= 1 /\ ProductionReadOpen.input_open_observed call run) by tauto.
    pose proof (linux_run_input_only_preserves_images _ _ _ _ _ Exec Done AllowedFiles) as Kept.
    intro n. destruct (Kept n) as (NotOpened & InImage & OutImage). exact (conj NotOpened (conj InImage (conj OutImage (NoIPCAt n)))).
  - assert (FinalResources : live_resources call (at_state run finish) = [])
      by (apply no_ipc_or_open_resources_left; eauto).
    split; [|now exists finish]. intros n status Return.
    assert (Same : at_state run n = at_state run finish).
    { destruct (Nat.le_ge_cases n finish) as [Earlier|Later].
      - symmetry. eapply returned_state_persists; [exact Exec|reflexivity|now exists status|exact Earlier].
      - eapply returned_state_persists; [exact Exec|reflexivity|exact Done|exact Later]. }
    rewrite Same in Return |- *. split; [|exact FinalResources]. eapply returned_status_unique; eassumption.
Qed.

Theorem linux_invalid_input_rejection points program call run :
  execution program (linux points) call run -> allowed_schedule program (linux points) call run ->
  ProductionComposition.invalid_invocation call ->
  (forall n, output_not_opened (at_state run n) /\ disk_input (at_state run n) = input_image call /\
    disk_output (at_state run n) = output_image call /\ ProductionComposition.no_ipc_acquisition call (at_state run n)) /\
  (forall n status, main_return call (at_state run n) status -> status = Int.one /\ live_resources call (at_state run n) = []) /\
  exists n, main_return call (at_state run n) Int.one.
Proof.
  intros Exec [Fair _] Invalid. apply (linux_rejected_read _ _ _ _ Exec).
  exact (ProductionMainReject.fair_execution_rejects_invalid_input _ _ _ _ Exec Fair Invalid).
Qed.

Theorem linux_integration_invalid_input_safety points : ProductionComposition.semflow_invalid_input_safety (linux points).
Proof.
  intros program call run Linked Invalid Exec Allowed.
  destruct (linux_invalid_input_rejection _ _ _ _ Exec Allowed Invalid) as (Effects & Outcome & finish & Returned).
  split.
  - intro n. eapply (ProductionSingleProcessSafety.linux_single_process_returning_run_safe points program call run finish);
      [exact Exec|now exists Int.one|].
    intro j. destruct (Effects j) as ([NoHandle NoWriter] & Input & Output & NoIPC).
    destruct (no_ipc_state_shape _ _ NoIPC) as (Only & Unmapped & _).
    exact (conj Only (conj Unmapped (conj NoWriter Input))).
  - split.
    + intro n. destruct (Effects n) as (_ & _ & Output & NoIPC). exact (conj Output NoIPC).
    + exists finish, Int.one. split; [exact Returned|].
      destruct (Effects finish) as (_ & Input & Output & NoIPC).
      destruct (Outcome finish Int.one Returned) as [_ Released].
      unfold Observation.invalid_input_outcome, outcome_of. cbn.
      split; [vm_compute; discriminate|]. split; [now symmetry|]. split; [now symmetry|]. split; [|exact Released].
      intros resource Recorded. apply NoIPC. apply in_or_app. now left.
Qed.
