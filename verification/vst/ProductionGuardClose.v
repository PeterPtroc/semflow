From Coq Require Import Lia List Strings.String ZArith.
From compcert Require Import AST Clight Clightdefs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionOutputFile ProductionSingleRoot ProductionMainOutput
  ProductionLiteralSchedule ProductionOutputMemory ProductionGuardReport ProductionReportSites.
From SemFlow Require ProductionConfigImage ProductionDiagnostics ProductionFileOpen ConfigReadReportIO ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition closed_frame before after := disk_input after = disk_input before /\ disk_output after = disk_output before /\
  input_stream (libc after) = input_stream (libc before) /\ allocations (libc after) = allocations (libc before) /\
  acquired_resources after = acquired_resources before /\ output_handle after = None /\
  sigchld_configured after = sigchld_configured before.
Lemma close_prefix a b c : report_frame a b -> closed_frame b c -> closed_frame a c.
Proof. unfold report_frame, closed_frame. intros (? & ? & ? & ? & ? & ? & ?) (? & ? & ? & ? & ? & ? & ?). repeat split; congruence. Qed.
Lemma close_suffix a b c : closed_frame a b -> report_frame b c -> closed_frame a c.
Proof. unfold report_frame, closed_frame. intros (? & ? & ? & ? & ? & ? & ?) (? & ? & ? & ? & ? & ? & ?). repeat split; congruence. Qed.
Lemma errno_join ep m m' m'' : errno_effect ep m m' -> errno_effect ep m' m'' -> errno_effect ep m m''.
Proof.
  intros (A & B & C) (D & E & F). exact (conj (eq_trans D A) (conj (ProductionConfigImage.image_join _ _ _ B E)
    (Mem.unchanged_on_trans _ _ _ _ C F))).
Qed.

Theorem fair_guard_close {writer} points program call run ep fd k m n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  single_root_with_writer output_phase_ledger writer call ep (close_request fd k m) (at_state run n) ->
  input_stream (libc (at_state run n)) = None ->
  output_handle (at_state run n) = Some (output_descriptor (root_pid call) fd) ->
  output_diagnostics program run ep m ->
  exists j code after, (n <= j)%nat /\ output_handle (at_state run j) <> None /\ active_output (at_state run j) = writer /\
    acquired_resources (at_state run j) = acquired_resources (at_state run n) /\
    let finish := S j in (code = Int.zero \/ code = Int.mone) /\
    output_root call ep (Returnstate (Vint code) k after) (at_state run finish) /\
    closed_frame (at_state run n) (at_state run finish) /\ errno_effect ep m after /\ output_diagnostics program run ep after.
Proof.
  intros Link Exec Fair Root Closed Handle Diag.
  set (P := fun s => output_handle s = Some (output_descriptor (root_pid call) fd)).
  assert (Preserve : forall s s', P s -> single_root_resources s s' -> P s').
  { intros s s' Open (_ & _ & _ & _ & Same & _). unfold P. now rewrite Same. }
  assert (Possible : forall s, single_root_with_writer output_phase_ledger writer call ep (close_request fd k m) s -> P s ->
    exists reply next effects, output_reply program s (root_pid call)
      (process None ep (Running (close_request fd k m))) (close_request fd k m) reply next effects).
  { intros s Here Open. exists ExternalOK, (Returnstate (int_arg 0) k m), (close_effects s).
    apply OutputCloseSuccess with (err := None); [exact Open|now split]. }
  destruct (ProductionMainOutput.fair_output_management_reply output_phase_ledger points program call run ep "close"%string
    (mksignature [AST.Xint] AST.Xint cc_default) [tint] tint cc_default [Vint fd] k m n P Link Exec Fair
    (or_intror (or_intror (or_intror (or_introl eq_refl)))) Preserve Possible Root Closed Handle)
    as (j & reply & next & effects & Later & Event & Here & Held & (In & Out & Lib & Acq & _ & Sig & Sem & _) & Reply & Returned).
  set (req := close_request fd k m).
  set (pr := process None ep (Running req)).
  assert (Shape : exists code after error, (code = Int.zero \/ code = Int.mone) /\ next = Returnstate (Vint code) k after /\
    effects = close_effects (at_state run j) /\ ConfigReadReportIO.report_errno pr m error after).
  { inversion Reply; subst.
    - match goal with H : ProductionFileOpen.errno_reply _ _ ?e ?new |- _ =>
        exists Int.zero,new,e; exact (conj (or_introl eq_refl) (conj eq_refl (conj eq_refl (proj2 H)))) end.
    - match goal with H : set_errno _ _ ?e = Some ?new |- _ =>
        exists Int.mone,new,(Some e); exact (conj (or_intror eq_refl) (conj eq_refl (conj eq_refl H))) end. }
  destruct Shape as (code & after & error & Codes & -> & -> & Store).
  exists j,code,after. split; [exact Later|]. split; [unfold P in Held; rewrite Held; discriminate|].
  split; [exact (root_no_output _ _ _ _ Here)|]. split; [exact Acq|]. cbn zeta. split; [exact Codes|]. rewrite Returned.
  split.
  - eapply (ProductionMainOutput.published_output_keeps_root _ output_phase_ledger _ _ _ _ _ (close_effects _) Here).
    cbn [close_effects output_acquisitions]. rewrite app_nil_r. exact (root_input_ledger _ _ _ _ Here).
  - split.
    + unfold closed_frame. cbn [publish_output close_effects disk_input disk_output libc acquired_resources output_handle
        output_acquisitions changed_handle input_bytes_after output_bytes_after sigchld_configured]. rewrite app_nil_r,Lib. auto 9.
    + split; [exact (ProductionMainOutput.errno_preserves_access _ _ _ _ Store)|].
      exact (diagnostic_frame _ _ _ _ _ _ Diag (ProductionFileOpen.errno_reply_frames_memory _ _ _ _ (fun _ => False) Store) ltac:(tauto)).
Qed.
