From Coq Require Import Bool List PArith Strings.String ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionDiagnostics ProductionControl ProductionExecution
  ProductionWorkerBase ProductionWorkerInterval ProductionConcurrentReport ProductionRootKernel.
From SemFlow Require ConfigEndDiagnostics ConfigHeap ProcessDiagnostics ProcessInputClose ProcessProjectionLifecycle
  ProductionInput ProductionLibc ProductionFormat SharedProjection.
Import ListNotations.
Local Notation linux := linux_integration.

Definition diagnostic_call st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
      String.eqb name "strerror" || String.eqb name "fprintf"
  | _ => false
  end.

Local Ltac exclude_pending caller :=
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
    let C := fresh in pose proof (caller _ _ At Life) as C;
    first [discriminate C | match goal with Reply : context[with_mem st ?m] |- _ =>
      let Eq := fresh in assert (Eq : diagnostic_call (with_mem st m) = diagnostic_call st) by (destruct st; reflexivity);
      rewrite <- Eq in C; revert C; inversion Reply; subst; discriminate end]
  end.

(* The reader projection of an end report requires an unmapped host. *)
Lemma mapped_diagnostic points program pid reply s after view :
  mapping (host_of s) = Some view ->
  (forall p st, current_process s pid = Some p -> life p = Running st -> diagnostic_call st = true) ->
  external_call (linux points) program pid reply s after -> scheduled_diagnostic pid reply s after.
Proof.
  intros Map Caller.
  intros [Print | [Unmap | [Kill | [Signal | [Libc | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - exact Print.
  - destruct Unmap; match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
      pose proof (Caller _ _ At Life) as C; discriminate C end.
  - inversion Kill; subst. exclude_pending Caller.
  - inversion Signal; subst. exclude_pending Caller.
  - destruct Libc as [_ Libc]. inversion Libc; subst.
    match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
      pose proof (Caller _ _ At Life) as C;
      match goal with Reply : ProductionLibc.libc_reply _ _ _ (with_mem st ?m) _ _ |- _ =>
        assert (Eq : diagnostic_call (with_mem st m) = diagnostic_call st) by (destruct st; reflexivity);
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


(* The call contract ranges over the current shared image and the
   current log. Both may have changed since the caller evaluated its args. *)
Definition diagnostic_contract run pid parent ep b base fn args k (Q : val -> mem -> Prop) :=
  forall i archived bytes m,
    let s := at_state run i in let view := Some (shared_view b bytes) in
    let p := process parent ep (Running (Callstate fn args k archived)) in
    import_shared view base = Some m ->
    (exists reply out updated, diagnostic_reply s pid p (Callstate fn args k m) reply out updated) /\
    forall reply out updated, diagnostic_reply s pid p (Callstate fn args k m) reply out updated ->
    exists v after, out = Returnstate v k after /\ import_shared view after = Some after /\ Q v after.

Theorem interruptible_diagnostic points program call run n stop pid parent ep b base fn args k Q :
  execution program (linux points) call run -> (n <= stop)%nat ->
  (forall m, diagnostic_call (Callstate fn args k m) = true /\ ~ timed_control (Callstate fn args k m)) ->
  diagnostic_contract run pid parent ep b base fn args k Q ->
  at_control pid parent ep b base (Callstate fn args k) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (fun t => exists v after, Q v after /\
    at_control pid parent ep b after (Returnstate v k) (at_state run t)).
Proof.
  intros Exec Time Kind Reply At. eapply worker_selection; [exact Exec|exact Time|exact At|apply at_control_peer| |].
  - intros i Range Here. split; [exact (control_running _ _ _ _ _ _ _ Here)|]. left.
    destruct Here as (old & bytes & archived & Found & Idle & Map & Size & Import).
    destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (m & Direct & Refresh).
    destruct (Reply i archived bytes m Direct) as [(code & out & updated & D) All].
    destruct (All _ _ _ D) as (v & after & -> & Sync & _).
    exists (ExternalEvent pid code). eexists. split; [reflexivity|].
    eapply scheduled_diagnostic_projects; [exact Idle|].
    eapply ScheduleDiagnostic with (imported:=m) (view:=Some (shared_view b bytes)); [exact Found|reflexivity|now rewrite Map|exact D|].
    rewrite Map. exact (shared_snapshot_round_trip _ _ _ Sync).
  - intros j event Range (old & bytes & archived & Found & Idle & Map & Size & Import) Act Sel Step Other.
    destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (m & Direct & Refresh).
    pose proof Map as Visible. unfold visible_mapping in Map. destruct (uses_shared_view _ _) eqn:Uses; [|discriminate].
    destruct (external_unless_killed _ _ _ _ _ _ _ _ Found eq_refl Idle Uses (proj2 (Kind archived)) Step Sel Other)
      as (code & -> & Ext).
    split; [intros batch Eq;discriminate|].
    assert (Caller : forall p st, current_process (at_state run j) pid = Some p -> life p = Running st -> diagnostic_call st = true).
    { intros p st Lookup Live. rewrite Found in Lookup. injection Lookup as <-. injection Live as <-. apply Kind. }
    pose proof (mapped_diagnostic _ _ _ _ _ _ _ Map Caller Ext) as Print.
    split; [exact Print|]. inversion Print as [src who pr before imported reply out region updated Lookup Live Read D Write Eq]; subst.
    rewrite Found in Lookup. injection Lookup as <-. injection Live as <-.
    rewrite Visible in Read,Write. change (import_shared (Some (shared_view b bytes)) archived = Some imported) in Read.
    rewrite Refresh in Read. injection Read as <-.
    destruct (proj2 (Reply j archived bytes m Direct) _ _ _ D) as (v & after & -> & Sync & Post).
    change (export_shared (Some (shared_view b bytes)) after = Some region) in Write.
    rewrite (shared_snapshot_round_trip _ _ _ Sync) in Write. injection Write as <-.
    exists v,after. split; [exact Post|].
    exists bytes,bytes,after. split; [apply PTree.gss|]. split; [exact Idle|].
    split; [|exact (conj eq_refl Sync)].
    pose proof (resumed_visible (linux points) _ _ (process parent ep (Running (Callstate fn args k archived)))
      (Returnstate v k after) b bytes Uses) as Back.
    unfold ProductionOrdinary.ordinary_resume, runtime_for in Back. rewrite Uses in Back. exact Back.
Qed.
