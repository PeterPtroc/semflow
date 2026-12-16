From Coq Require Import ZArith Lia.
From compcert Require Import Integers.
From SemFlow Require Import ProductionExecution.
From SemFlow Require ProductionDiagnostics ProductionFileOpen ProductionInput ProductionKill ProductionLibc
  ProductionOutputFile ProductionSignalSetup ProductionUnmap.
Local Open Scope Z_scope.

Definition valid_handle s := forall d, output_handle s = Some d -> 0 <= Int.signed (descriptor_number d).

Local Lemma external_valid_handle points program pid reply s s' :
  valid_handle s -> external_call (ProductionDiagnostics.linux_integration points) program pid reply s s' ->
  valid_handle s'.
Proof.
  intro Valid.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - destruct Print. exact Valid.
  - destruct Unmap; exact Valid.
  - destruct Kill. exact Valid.
  - destruct Signal. exact Valid.
  - destruct Libc. exact Valid.
  - destruct Output as [before who code process pending imported returned view effects Present Running Sync Reply Export].
    destruct Reply; try exact Valid; intros d Handle; try discriminate Handle.
    injection Handle as <-. assumption.
  - destruct Input; exact Valid.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold ProductionInput.project_reader. destruct next; exact Valid.
  - contradiction.
Qed.

Theorem reachable_output_descriptor points program call s :
  reachable program (ProductionDiagnostics.linux_integration points) call s -> valid_handle s.
Proof.
  intro Reach. induction Reach as [s Initial | s event s' Reach IH Active Step].
  - destruct Initial as (_ & globals & m & fnblock & fn & argv & ep & cell & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Empty & _).
    intros d Handle. rewrite Empty in Handle. discriminate Handle.
  - destruct Step; try exact IH. eapply external_valid_handle; eassumption.
Qed.

Lemma open_descriptor_not_minus_one points program call run n pid fd :
  execution program (ProductionDiagnostics.linux_integration points) call run ->
  output_handle (at_state run n) = Some (output_descriptor pid fd) -> fd <> Int.mone.
Proof.
  intros Exec Handle ->.
  pose proof (reachable_output_descriptor _ _ _ _ (execution_reaches_states _ _ _ _ Exec n) _ Handle) as Bound.
  change (0 <= Int.signed Int.mone) in Bound. rewrite Int.signed_mone in Bound. lia.
Qed.
