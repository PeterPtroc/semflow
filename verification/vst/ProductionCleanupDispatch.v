From Coq Require Import Bool Lia List PArith Strings.String ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution ProductionLibc ProductionOutputFile
  ProductionRootKernel ProductionCleanupRoot ProductionSingleRoot.
From SemFlow Require ProcessDiagnostics ProcessInputClose ProductionDiagnostics ProductionInput ProductionUnmap ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma cleanup_current call ep region st s : cleanup_root call ep region st s ->
  current_process s (root_pid call) = Some (process None ep (Running st)).
Proof. intros (_ & Only & _). unfold current_process,root_alone in *. rewrite Only. apply PTree.gss. Qed.

Definition cleanup_call st := match st with
  | Callstate (External EF_free _ _ _) _ _ _ => true
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
    existsb (String.eqb name) ["close"%string;"free"%string;"perror"%string]
  | _ => false end.
Local Ltac exclude_pending caller :=
  match goal with At : current_process _ _ = Some ?p, Life : life ?p = Running ?st |- _ =>
    let C := fresh in pose proof (caller _ _ At Life) as C;
    first [discriminate C | match goal with Reply : context[with_mem st ?m] |- _ =>
      let Eq := fresh in assert (Eq : cleanup_call (with_mem st m) = cleanup_call st) by (destruct st; reflexivity);
      rewrite <- Eq in C; revert C; inversion Reply; subst; discriminate end]
  end.

Lemma cleanup_dispatch points program call ep region request reply s after :
  cleanup_root call ep region request s -> cleanup_call request = true ->
  external_call (linux points) program (root_pid call) reply s after ->
  (reply = ExternalOK /\ scheduled_libc (root_pid call) s after) \/ output_management program (root_pid call) reply s after.
Proof.
  intros Root Kind. pose proof (cleanup_current _ _ _ _ _ Root) as Here.
  assert (Caller : forall p st, current_process s (root_pid call) = Some p -> life p = Running st -> cleanup_call st = true).
  { intros p st Found Live. rewrite Here in Found. injection Found as <-. injection Live as <-. exact Kind. }
  destruct Root as (Launch & Alone & Map & Idle & Mode & Closed).
  intros [Print | [Unmap | [Kill | [Signal | [Libc | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - inversion Print; subst. exclude_pending Caller.
  - inversion Unmap; subst; exclude_pending Caller.
  - inversion Kill; subst. exclude_pending Caller.
  - inversion Signal; subst. exclude_pending Caller.
  - now left.
  - now right.
  - inversion Input; subst; exclude_pending Caller.
  - inversion Reader as [before session event next who code Active Step Class Visible]; subst before who code after.
    unfold uses_shared_view in Visible. rewrite Launch,Pos.eqb_refl, Mode in Visible.
    destruct region as [view|]; [|discriminate Visible].
    unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active. rewrite Closed in Active.
    destruct (diagnostics (libc s)) as [log|]; [|discriminate Active]. injection Active as <-.
    inversion Step; subst; clear Step.
    match goal with D : ProcessDiagnostics.diagnostic_step _ _ _ _ |- _ => inversion D; subst end;
      cbn [ProductionInput.reader_reply] in Class; try discriminate Class; congruence.
  - contradiction.
Qed.

Lemma cleanup_update call ep region st s next updated : cleanup_root call ep region st s ->
  input_stream updated = None ->
  cleanup_root call ep region next (update_libc s (root_pid call) (process None ep (Running st)) next region updated).
Proof.
  intros (Launch & Alone & Map & Idle & Mode & Closed) End.
  unfold cleanup_root,root_alone,update_libc,merge_runtime in *. rewrite Mode.
  cbn [host_of runtime timed_process_host launch processes host_mapping update_life replace_processes
    parent_pid errno_cell mapping pending_sleeps root_mapping_detached libc].
  rewrite Alone, PTree.set2. refine (conj Launch (conj eq_refl (conj _ (conj Idle (conj eq_refl End))))).
  destruct region; [reflexivity|]. unfold retain_child_mapping. rewrite Map. destruct has_running_child; [destruct uses_shared_view|];reflexivity.
Qed.

Lemma cleanup_libc_enabled points program call ep region ef args ret cc operands k m s next updated :
  let request := Callstate (External ef args ret cc) operands k m in let pid := root_pid call in
  cleanup_root call ep region request s -> import_shared region m = Some m ->
  libc_reply s pid (process None ep (Running request)) request next updated ->
  import_shared region (state_mem next) = Some (state_mem next) -> pid_enabled program (linux points) pid s.
Proof.
  intros request pid Root Sync Reply Post. pose proof (cleanup_current _ _ _ _ _ Root) as At.
  pose proof (cleanup_visible _ _ _ _ _ (Some pid) Root) as Visible. destruct Root as (_ & _ & _ & Idle & _).
  exists (ExternalEvent pid ExternalOK), (update_libc s pid (process None ep (Running request)) next region updated).
  split; [reflexivity|]. eapply ProductionExternal; [exact At|reflexivity|rewrite Idle;apply PTree.gempty|reflexivity|].
  do 4 right. left. split; [reflexivity|]. eapply ScheduledLibc with (before := request) (imported := m).
  - exact At.
  - reflexivity.
  - rewrite Visible. exact Sync.
  - exact Reply.
  - rewrite Visible. exact (shared_snapshot_round_trip _ _ _ Post).
Qed.

Theorem fair_cleanup_reply points program call run ep region ef args ret cc operands k m n :
  let request := Callstate (External ef args ret cc) operands k m in let pid := root_pid call in
  let p := process None ep (Running request) in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run -> cleanup_root call ep region request (at_state run n) ->
  cleanup_call request = true -> ~ timed_control request -> import_shared region m = Some m ->
  (forall s, cleanup_root call ep region request s -> attached_resources (at_state run n) s ->
    pid_enabled program (linux points) pid s) ->
  exists j reply next view, let s := at_state run j in (n <= j)%nat /\ cleanup_root call ep region request s /\
    attached_resources (at_state run n) s /\ action_at run j = Some (ExternalEvent pid reply) /\
    export_shared region (state_mem next) = Some view /\
    ((reply = ExternalOK /\ exists updated, libc_reply s pid p request next updated /\
      at_state run (S j) = update_libc s pid p next view updated) \/
     (exists effects, output_reply program s pid p request reply next effects /\
      at_state run (S j) = publish_output s pid p next view effects)).
Proof.
  intros request pid p Link Exec Fair Root Kind Untimed Sync Enabled.
  destruct (fair_cleanup_external _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Fair Root Untimed Enabled)
    as (j & reply & Le & Here & Frame & Action & Ext).
  pose proof (cleanup_current _ _ _ _ _ Here) as At.
  pose proof (cleanup_visible _ _ _ _ _ (Some pid) Here) as Visible.
  destruct (cleanup_dispatch _ _ _ _ _ _ _ _ _ Here Kind Ext) as [[Ok Libc]|Output].
  - inversion Libc as [before who q st imported next view updated Found Life Import Reply Export]; subst before who.
    rewrite At in Found. injection Found as <-. injection Life as <-.
    unfold pid in Visible. rewrite Visible in Import,Export. change (import_shared region m = Some imported) in Import.
    rewrite Sync in Import. injection Import as <-. exists j,reply,next,view.
    refine (conj Le (conj Here (conj Frame (conj Action (conj Export (or_introl (conj Ok _))))))).
    exists updated. split; [exact Reply|symmetry;assumption].
  - inversion Output as [before who code q st imported next view effects Found Life Import Reply Export]; subst before who code.
    rewrite At in Found. injection Found as <-. injection Life as <-.
    unfold pid in Visible. rewrite Visible in Import,Export. change (import_shared region m = Some imported) in Import.
    rewrite Sync in Import. injection Import as <-. exists j,reply,next,view.
    refine (conj Le (conj Here (conj Frame (conj Action (conj Export (or_intror _)))))).
    exists effects. split; [exact Reply|symmetry;assumption].
Qed.
