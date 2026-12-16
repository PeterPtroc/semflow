From Coq Require Import Lia List PArith Strings.String ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClockFrame ProductionExecution ProductionFormat
  ProductionLibc ProductionRootKernel ProductionSoloIO ProductionWriteSite.
From SemFlow Require ProcessInputClose ProcessLinuxFile ProcessWritev ProductionDiagnostics ProductionInput
  ProductionSingleRoot ProductionUnmap.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition output_or_unmap st := match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ => name = "snprintf"%string \/ name = "strlen"%string \/ name = "munmap"%string
  | _ => False end.
Local Lemma format_mem st m : output_or_unmap (with_mem st m) = output_or_unmap st.
Proof. destruct st; reflexivity. Qed.
Local Ltac exclude C := exfalso; clear - C; simpl in C; intuition discriminate.
Local Ltac reject Caller := match goal with
  | Found : current_process _ _ = Some ?p, Life : life ?p = Running _ |- _ =>
    let C := fresh in pose proof (Caller _ _ Found Life) as C; exclude C
  | Found : PTree.get _ (processes _) = Some ?p, Life : life ?p = Running _ |- _ =>
    let C := fresh in pose proof (Caller _ _ Found Life) as C; exclude C
  end.

Lemma external_output_or_unmap points program pid reply s t : input_stream (libc s) = None ->
  (forall p st, current_process s pid = Some p -> life p = Running st -> output_or_unmap st) ->
  external_call (linux points) program pid reply s t ->
  ProductionUnmap.scheduled_munmap pid reply s t \/
  exists p st synced next view, current_process s pid = Some p /\ life p = Running st /\
    import_shared (visible_mapping s (Some pid)) (state_mem st) = Some synced /\
    format_reply (with_mem st synced) next /\
    export_shared (visible_mapping s (Some pid)) (state_mem next) = Some view /\
    t = update_libc s pid p next view (libc s).
Proof.
  intros Closed Caller.
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - destruct Print as [before who p st synced code next view updated Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as C. rewrite <- (format_mem _ synced) in C. destruct Reply; exclude C.
  - left. exact Unmap.
  - destruct Kill as [before who p child st synced code next view pending Owner Other Range Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as C. rewrite <- (format_mem _ synced) in C. destruct Reply; exclude C.
  - destruct Signal as [before who p st synced code next view configured Owner Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as C. rewrite <- (format_mem _ synced) in C. destruct Reply; exclude C.
  - destruct Libc as [before who p st synced next view updated Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as C. rewrite <- (format_mem _ synced) in C.
    inversion Reply as [request returned rest NoInput Free | request returned log label attempt emitted Present Owner Report | request returned Format]; subst.
    + destruct st; inversion Free; subst; exclude C.
    + destruct st; inversion Report; subst; exclude C.
    + right. exists p,st,synced,next,view. auto 8.
  - destruct Output as [before who code p st synced next view effects Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as C. rewrite <- (format_mem _ synced) in C. destruct Reply; exclude C.
  - destruct Input; reject Caller.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold current_process in Caller. unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active.
    rewrite Closed in Active. destruct (diagnostics (libc before)) as [log|]; [|discriminate Active].
    injection Active as <-. inversion Step; subst; clear Step.
    match goal with D : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => inversion D; subst end;
      cbn [ProductionInput.reader_reply] in Class; try discriminate Class; injection Class as <- <-;
      try destruct kind; reject Caller.
  - contradiction.
Qed.

Lemma solo_external_selected points program call w ep s st event after :
  attached_root call w s -> root_alone call ep st w -> ~ timed_control st ->
  event_process event = Some (root_pid call) -> production_step program (linux points) s event after ->
  exists reply, event = ExternalEvent (root_pid call) reply /\ external_call (linux points) program (root_pid call) reply s after.
Proof.
  intros Phase Alone Untimed Selected Step.
  assert (Present : forall pid p, current_process s pid = Some p -> p = process None ep (Running st)).
  { unfold current_process. rewrite (attached_host _ _ _ Phase). intros pid p At.
    exact (proj2 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone At)). }
  destruct Step as [s timed local Timed | s file local output result Open Write |
    s result who reply pr ef args ret cc operands cont memory Found Live Free Clock External |
    s who pr state Pending Nonroot Found Parent Live].
  - rewrite (ProductionRootKernel.attached_runtime _ _ _ Phase) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [before now requests future Advances | before now requests kind pid next' Free Move |
      before now requests pid p source synced req Free Found Live Imported Enter |
      before now requests pid p source synced req wake next' view Ticket Found Live Imported Wake Exported].
    all: assert (before = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
    + discriminate Selected.
    + destruct Move as (linked & Link & Move). inversion Move as [a z who p src sync op life' region At Life Import Reduced Export]; subst.
      rewrite (Present _ _ At) in Life. cbn [life] in Life. injection Life as <-.
      pose proof (ProductionRootKernel.has_kernel_control _ _ _ _ _ _ _ _ Reduced) as C.
      exfalso. apply Untimed. left. now rewrite <- (ProductionRootKernel.kernel_control_with_mem st sync).
    + rewrite (Present _ _ Found) in Live. cbn [life] in Live. injection Live as <-. exfalso. apply Untimed. rewrite <- (ProductionRootKernel.timed_control_with_mem st synced). inversion Enter; subst. right;left;reflexivity.
    + pose proof (attached_idle _ _ _ Phase) as Idle. rewrite <- Runtime in Idle. cbn in Idle.
      rewrite Idle, PTree.gempty in Ticket. discriminate Ticket.
  - rewrite (ProductionRootKernel.attached_runtime _ _ _ Phase) in Write.
    inversion Write as [|before now requests file' p source synced result' next' bytes view
      Free Found Live Import Reply Export]; subst.
    assert (before = host_of s) as -> by (unfold host_of; match goal with Eq : timed_host _ _ _ = runtime s |- _ => now rewrite <- Eq end).
    rewrite (Present _ _ Found) in Live. cbn [life] in Live. injection Live as <-.
    exfalso. apply (ProductionSingleRoot.regular_file_call_is_writev _ _ _ _ _ _ _ Reply).
    rewrite <- (ProductionRootKernel.timed_control_with_mem st synced) in Untimed.
    remember (with_mem st synced) as src in Untimed,Reply |- *. clear Heqsrc.
    destruct Reply. exfalso. apply Untimed. right;right;reflexivity.
  - cbn [event_process] in Selected. injection Selected as ->.
    exists reply. now split.
  - exfalso. apply Nonroot. rewrite (attached_launch _ _ _ Phase). now injection Selected.
Qed.

