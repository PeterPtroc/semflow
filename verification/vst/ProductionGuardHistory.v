From Coq Require Import Arith Bool Lia List PArith ZArith.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionSingleRoot.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics ProductionFileOpen
  ProductionInput ProductionKill ProductionLibc ProductionMainReject ProductionOutputFile ProductionReadOpen
  ProductionRuntimeInvariant ProductionSignalSetup ProductionSingleProcessSafety ProductionUnmap.
Import ListNotations.

Local Notation linux := ProductionDiagnostics.linux_integration.

From SemFlow Require Import ProductionRejection ProductionOpenChoice.
Local Notation count s := (file_handle_count (acquired_resources s)).
Definition uninitialized_output s := output_handle s <> None /\ active_output s = None.

(* While the output descriptor is held, only a new open could make an
   uninitialized descriptor appear. A successful truncate installs a writer. *)
Lemma uninitialized_predecessor points program s event s' :
  production_step program (linux points) s event s' ->
  (uninitialized_output s' -> uninitialized_output s \/ count s' = S (count s)) /\
  (active_output s = None -> active_output s' = None -> disk_input s' = disk_input s).
Proof.
  intro Step.
  Local Ltac solve_frame := split; [intro; left; assumption|intros; reflexivity].
  destruct Step as [s timed next Step | s out next out' reply Active Step |
    s s' pid code p ef args ret cc operands k m Found Running Idle Clock External |
    s pid p st Queued Child Found Parent Running].
  - solve_frame.
  - split; [intros [_ Off]; discriminate Off|intros Off; congruence].
  - cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
      ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
      ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
      ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
      ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
      ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
      ProductionInput.integrate_reader external_call] in External.
    destruct External as [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
    + destruct Print. solve_frame.
    + destruct Unmap; solve_frame.
    + destruct Kill. solve_frame.
    + destruct Signal. solve_frame.
    + destruct Libc. solve_frame.
    + inversion Output as [before who code' pr orig imported final view effects Present Live Sync Reply Export]; subst.
      inversion Reply; subst; try solve_frame.
      * split; [intro; right|intros; reflexivity].
        cbn [ProductionOutputFile.publish_output ProductionOutputFile.acquire_output
          ProductionOutputFile.output_acquisitions acquired_resources]. rewrite file_handle_count_app.
        change (count s + 1 = S (count s))%nat. lia.
      * split; [intros [_ Off]; discriminate Off|intros _ Off; discriminate Off].
      * split; [intros [Absent _]; contradiction (Absent eq_refl)|intros; reflexivity].
      * split; [intros [Absent _]; contradiction (Absent eq_refl)|intros; reflexivity].
    + destruct Input; solve_frame.
    + destruct Reader as [before session event after who reply Ready Move Class Visible].
      unfold ProductionInput.project_reader. destruct after; solve_frame.
    + contradiction.
  - solve_frame.
Qed.

Definition closed_window run finish := exists close, (close < finish)%nat /\ acquired_resources (at_state run close) = acquired_resources (at_state run finish) /\
  uninitialized_output (at_state run close) /\ output_not_opened (at_state run (S close)) /\
  acquired_resources (at_state run (S close)) = acquired_resources (at_state run finish) /\
  output_window run close.

Local Notation files run n := (count (at_state run n)).
Local Notation mono := ProductionRejection.linux_run_handle_count_monotone.

Lemma unopened_span points program call run lo hi :
  execution program (linux points) call run -> output_not_opened (at_state run lo) ->
  (forall j, lo <= j < hi -> forall pid, action_at run j = Some (ExternalEvent pid ExternalOK) ->
    ProductionOutputFile.output_management program pid ExternalOK (at_state run j) (at_state run (S j)) ->
    files run (S j) <> S (files run j)) ->
  forall n, lo <= n <= hi -> output_not_opened (at_state run n).
Proof.
  intros Exec Base NoOpen n [Before End]. induction Before as [|i Before IH]; [exact Base|].
  specialize (IH ltac:(lia)). pose proof (proj2 Exec i) as Step. destruct (action_at run i) as [event|] eqn:Ev.
  - destruct (ProductionRejection.linux_step_before_output_open _ _ _ _ _ (proj2 Step) IH)
      as [[Next _]|(pid & -> & Open & Raised)]; [exact Next|]. exfalso. exact (NoOpen i ltac:(lia) pid Ev Open Raised).
  - now rewrite (proj1 Step).
Qed.

Lemma held_span points program call run lo hi : execution program (linux points) call run ->
  uninitialized_output (at_state run hi) -> files run hi = files run lo ->
  forall n, lo <= n <= hi -> uninitialized_output (at_state run n).
Proof.
  intros Exec Last Same n Range. remember (hi - n) as distance eqn:D. revert n Range D.
  induction distance as [|distance IH]; intros n Range D; [replace n with hi by lia; exact Last|].
  specialize (IH (S n) ltac:(lia) ltac:(lia)). pose proof (proj2 Exec n) as Step. destruct (action_at run n) as [event|].
  - destruct (proj1 (uninitialized_predecessor _ _ _ _ _ (proj2 Step)) IH) as [Held|Raised]; [exact Held|].
    pose proof (mono _ _ _ _ lo n Exec ltac:(lia)). pose proof (mono _ _ _ _ (S n) hi Exec ltac:(lia)). lia.
  - now rewrite <- (proj1 Step).
Qed.

Theorem no_guard_writer points program call run finish :
  execution program (linux points) call run -> returned call (at_state run finish) ->
  ProductionReadOpen.input_open_observed call run -> closed_window run finish ->
  forall n, active_output (at_state run n) = None.
Proof.
  intros Exec Returned (i & ep & path & mode & k & m & Fopen & Read & Inc)
    (close & End & Same & Held & Shut & Final & opened & Earlier & Limit & Raised & Resources & _ & _ &
      other & ep' & name & k' & m' & Open).
  assert (Before : i < opened).
  { pose proof (run_action_precedes_return _ _ _ _ _ _ _ Exec Returned Fopen) as Bound.
    destruct (Nat.lt_trichotomy i opened) as [Less|[Eq|More]]; [exact Less| |].
    - subst i. assert (other = call) by (rewrite <- (root_invocation _ _ _ _ Open); exact (root_invocation _ _ _ _ Read)).
      subst other. pose proof (root_processes _ _ _ _ Open) as Processes. rewrite (root_processes _ _ _ _ Read) in Processes.
      apply (f_equal (PTree.get (root_pid call))) in Processes. rewrite !PTree.gss in Processes. discriminate Processes.
    - pose proof (mono _ _ _ _ (S opened) i Exec ltac:(lia)) as X. pose proof (mono _ _ _ _ (S i) finish Exec Bound) as Y.
      rewrite <- Same,Resources in Y. lia. }
  assert (Initial : output_not_opened (at_state run O)).
  { destruct (proj1 Exec) as (_ & globals & mem & main & fn & argv & err & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & Writer & _ & _ & _ & Handle & _). exact (conj Handle Writer). }
  assert (Prefix : forall n, 0 <= n <= opened -> output_not_opened (at_state run n)).
  { eapply unopened_span; [exact Exec|exact Initial|]. intros j Range pid Event Reply Increase.
    pose proof (mono _ _ _ _ (S i) opened Exec Before). pose proof (mono _ _ _ _ (S j) opened Exec (proj2 Range)).
    destruct (Nat.lt_trichotomy i j) as [Less|[Eq|More]].
    - pose proof (mono _ _ _ _ (S i) j Exec Less). lia.
    - subst j. rewrite Fopen in Event. injection Event as <-. exact (ProductionRejection.fopen_read_excludes_output_reply _ _ _ _ _ _ _ _ _ Read Reply).
    - pose proof (mono _ _ _ _ (S j) i Exec More). lia. }
  assert (Suffix : forall n, S close <= n <= finish -> output_not_opened (at_state run n)).
  { eapply unopened_span; [exact Exec|exact Shut|]. intros j Range pid Event Reply Increase.
    pose proof (mono _ _ _ _ (S close) j Exec (proj1 Range)) as X. pose proof (mono _ _ _ _ (S j) finish Exec (proj2 Range)).
    rewrite Final in X. lia. }
  intro n. destruct (Nat.le_gt_cases n opened); [exact (proj2 (Prefix n ltac:(lia)))|].
  destruct (Nat.le_gt_cases n close); [exact (proj2 (held_span _ _ _ _ (S opened) close Exec Held ltac:(now rewrite Resources) n ltac:(lia)))|].
  destruct (Nat.le_ge_cases n finish); [exact (proj2 (Suffix n ltac:(lia)))|].
  rewrite (returned_state_persists _ _ _ _ _ finish n Exec eq_refl Returned ltac:(assumption)). exact (proj2 (Suffix finish ltac:(lia))).
Qed.
