From Coq Require Import Bool List PArith Strings.String ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionDiagnostics ProductionControl ProductionExecution
  ProductionWorkerBase ProductionWorkerInterval ProductionConcurrentReport ProductionRootKernel.
From SemFlow Require ConfigEndDiagnostics ConfigHeap ProcessDiagnostics ProcessInputClose ProcessProjectionLifecycle
  ProductionInput ProductionLibc ProductionFormat SharedProjection.
Import ListNotations.
Local Notation linux := linux_integration.

Definition assert_request st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
      String.eqb name "__assert_fail"
  | _ => false
  end.

Local Ltac exclude_pending caller :=
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
    let C := fresh in pose proof (caller _ _ At Life) as C;
    first [discriminate C | match goal with Reply : context[with_mem st ?m] |- _ =>
      let Eq := fresh in assert (Eq : assert_request (with_mem st m) = assert_request st) by (destruct st; reflexivity);
      rewrite <- Eq in C; revert C; inversion Reply; subst; discriminate end]
  end.

(* In a mapped child no Linux integration case can reply to __assert_fail. *)
Lemma assertion_has_no_external_reply points program pid reply s after view :
  mapping (host_of s) = Some view ->
  (forall p st, current_process s pid = Some p -> life p = Running st -> assert_request st = true) ->
  external_call (linux points) program pid reply s after -> False.
Proof.
  intros Map Caller.
  intros [Print | [Unmap | [Kill | [Signal | [Libc | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - inversion Print; subst. exclude_pending Caller.
  - destruct Unmap; match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
      pose proof (Caller _ _ At Life) as C; discriminate C end.
  - inversion Kill; subst. exclude_pending Caller.
  - inversion Signal; subst. exclude_pending Caller.
  - destruct Libc as [_ Libc]. inversion Libc; subst.
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
      pose proof (Caller _ _ At Life) as C;
      match goal with Reply : ProductionLibc.libc_reply _ _ _ (with_mem st ?m) _ _ |- _ =>
        assert (Eq : assert_request (with_mem st m) = assert_request st) by (destruct st; reflexivity);
        rewrite <- Eq in C; revert C; inversion Reply; subst
      end
    end.
    + match goal with R : ConfigHeap.free_call _ _ _ _ |- _ => inversion R; discriminate end.
    + match goal with R : ConfigEndDiagnostics.libc_end_report _ _ _ _ _ _ _ _ |- _ => inversion R; discriminate end.
    + match goal with R : ProductionFormat.format_reply _ _ |- _ => inversion R; discriminate end.
  - inversion Output; subst. exclude_pending Caller.
  - inversion Input; subst; exclude_pending Caller.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    pose proof (ProductionInput.reader_host_projects _ _ Active) as Host.
    rewrite <- Host in Map. destruct Step.
    + match goal with D : ProcessInput.input_step _ _ _ _ |- _ => destruct D end;
        try match goal with D : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => destruct D end;
        cbn [ProductionInput.reader_host ProcessInput.input_diagnostics ProcessDiagnostics.diagnostic_processes] in Map;
        try discriminate Class; congruence.
    + cbn [ProductionInput.reader_host ProcessInput.input_diagnostics ProcessDiagnostics.diagnostic_processes] in Map. congruence.
    + match goal with D : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => destruct D end;
        cbn [ProductionInput.reader_host ProcessDiagnostics.diagnostic_processes] in Map;
        try discriminate Class; congruence.
  - contradiction.
Qed.


Theorem assertion_request_unsafe points program call s pid p sg args ret cc vs k m view :
  let st := syscall "__assert_fail" sg args ret cc vs k m in
  pid <> root_pid call ->
  current_process s pid = Some p -> life p = Running st ->
  PTree.get pid (pending_sleeps (runtime s)) = None ->
  PTree.get pid (pending_sigkills s) = None ->
  uses_shared_view s (Some pid) = true ->
  mapping (host_of s) = Some view ->
  ~ state_safe program (linux points) call s.
Proof.
  intros st Child Found Active Idle Clear Uses Map (_ & _ & Safe).
  destruct (Safe _ _ _ Found Active) as [[Eq _]|[(event & next & Selected & Move)|Wait]]; [contradiction| |].
  - assert (NoKill : event <> SigkillDelivered pid).
    { intros ->. inversion Move; subst. congruence. }
    assert (Ordinary : ~ timed_control st).
    { unfold timed_control, kernel_control, st, syscall. cbn. intuition discriminate. }
    destruct (external_unless_killed _ _ _ _ _ _ _ _ Found Active Idle Uses Ordinary Move Selected NoKill)
      as (reply & -> & Ext).
    eapply assertion_has_no_external_reply; [exact Map| |exact Ext].
    intros q code At Live. rewrite Found in At. injection At as <-. rewrite Active in Live. injection Live as <-. reflexivity.
  - destruct Wait as (after & Import & [(a & b & c & d & e & f & g & h & i & j & l & Bad & _)|
      [(a & b & c & d & e & f & g & h & i & j & l & Bad & _)|(req & Sleep & _)]]).
    + discriminate.
    + discriminate.
    + congruence.
Qed.
