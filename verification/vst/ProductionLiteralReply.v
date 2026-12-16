From Coq Require Import Bool List PArith Strings.String ZArith.
From compcert Require Import AST Ctypes Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionDiagnostics.
From SemFlow Require ConfigEndDiagnostics ConfigHeap ConfigLibc ConfigReadReportIO ConfigReadEOF ConfigWords ProcessDiagnostics
  ProcessInputClose ProductionFileOpen ProductionFormat ProductionInput ProductionKill ProductionLibc
  ProductionOutputFile ProductionSignalSetup ProductionUnmap.
Import ListNotations.

Definition literal_request stream fmt k m := Callstate fprintf_fn [Vptr stream Ptrofs.zero; fmt] k m.
Local Ltac identify Found Life :=
  match goal with At : current_process _ _ = Some ?p, Live : life ?p = Running ?st |- _ =>
    let E := fresh in rewrite Found in At; injection At as E; subst p; rewrite Life in Live;
    first [discriminate Live|injection Live as <-]
  end.

Local Lemma literal_not_missing m fmt msg : ConfigLibc.dry_cstring m fmt (literal_bytes msg) ->
  ConfigLibc.dry_cstring m fmt (ConfigWords.bytes ConfigReadEOF.missing_text) -> False.
Proof.
  intros A B. pose proof (ConfigLibc.dry_cstring_unique _ _ _ _ A B) as E. destruct msg; vm_compute in E; discriminate E.
Qed.

Local Lemma reader_excludes_literal program pid reply s s' p stream fmt k m msg :
  current_process s pid = Some p -> life p = Running (literal_request stream fmt k m) ->
  input_stream (libc s) = None -> ConfigLibc.dry_cstring m fmt (literal_bytes msg) ->
  ProductionInput.reader_external program pid reply s s' -> False.
Proof.
  intros Found Life Closed Label Reader. destruct Reader as [before session event next who code Active Step Class Visible].
  unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active. rewrite Closed in Active.
  destruct (diagnostics (libc before)) as [log|]; [|discriminate Active].
  injection Active as <-. inversion Step; subst.
  match goal with Run : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => inversion Run; subst end.
  - discriminate Class.
  - cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
    unfold current_process in Found. match goal with At : PTree.get _ (processes _) = Some ?pr, L : life ?pr = Running _ |- _ =>
      rewrite Found in At; injection At as <-; rewrite Life in L; discriminate L end.
  - cbn [ProductionInput.reader_reply] in Class. injection Class as <- <-.
    unfold current_process in Found. match goal with At : PTree.get _ (processes _) = Some ?pr, L : life ?pr = Running _ |- _ =>
      rewrite Found in At; injection At as <-; rewrite Life in L; destruct kind; try discriminate L;
      injection L as _ <- <- <- end.
    match goal with R : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ => inversion R; subst end.
    eapply literal_not_missing; [exact Label|eassumption].
Qed.

Lemma linux_literal_reply points program pid reply s s' p stream fmt k m msg :
  current_process s pid = Some p -> life p = Running (literal_request stream fmt k m) ->
  mapping (host_of s) = None -> input_stream (libc s) = None -> ConfigLibc.dry_cstring m fmt (literal_bytes msg) ->
  external_call (linux_integration points) program pid reply s s' -> scheduled_diagnostic pid reply s s'.
Proof.
  intros Found Life Map Closed Label.
  cbn [linux_integration integrate_diagnostics ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - exact Print.
  - inversion Unmap; subst; congruence.
  - inversion Kill; subst. identify Found Life.
    match goal with R : ProductionKill.kill_reply _ _ _ _ _ _ _ _ |- _ => inversion R end.
  - inversion Signal; subst. identify Found Life.
    match goal with R : ProductionSignalSetup.signal_setup_reply _ _ _ _ _ _ |- _ => inversion R end.
  - inversion Libc; subst. identify Found Life.
    match goal with R : ProductionLibc.libc_reply _ _ _ _ _ _ |- _ => inversion R; subst end.
    + match goal with R : ConfigHeap.free_call _ _ _ _ |- _ => inversion R end.
    + match goal with R : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ => inversion R end.
    + match goal with R : ProductionFormat.format_reply _ _ |- _ => inversion R end.
  - inversion Output; subst. identify Found Life.
    match goal with R : ProductionOutputFile.output_reply _ _ _ _ _ _ _ _ |- _ => inversion R end.
  - inversion Input; subst; identify Found Life.
  - exfalso. exact (reader_excludes_literal _ _ _ _ _ _ _ _ _ _ _ Found Life Closed Label Reader).
  - contradiction.
Qed.

Lemma literal_return pid reply s s' p stream fmt k m :
  current_process s pid = Some p -> life p = Running (literal_request stream fmt k m) ->
  mapping (host_of s) = None -> scheduled_diagnostic pid reply s s' ->
  exists ret m' error log, s' = ProductionLibc.update_libc s pid p (Returnstate (Vint ret) k m') None
    (libc_state (input_stream (libc s)) (Some log) (allocations (libc s))) /\
    ConfigReadReportIO.report_errno p m error m'.
Proof.
  intros Found Life Map Print. inversion Print as [src who pr before imported code after view updated At Live Import D Export]; subst.
  rewrite Found in At. injection At as <-. rewrite Life in Live. injection Live as <-.
  assert (Invisible : visible_mapping s (Some pid) = None).
  { unfold visible_mapping. rewrite Map. now destruct (uses_shared_view s (Some pid)). }
  rewrite Invisible in Import,Export. injection Import as <-. injection Export as <-.
  inversion D; subst. do 4 eexists. split; [reflexivity|eassumption].
Qed.
