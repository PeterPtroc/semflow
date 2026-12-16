From Coq Require Import Arith Lia List PArith.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ClightStackPrivate ProcessCore ProcessSleep ProductionControl ProductionExecution ProductionPeer
  ProductionWorkerInterval ProductionWorkerBase ProductionPrivateReply ProductionPrivateSteps ProductionStackPrivate
  ProductionErrorText SysV.
From SemFlow Require MmapGuard ProductionDiagnostics ProductionKill ProductionClientInduction ProgramLink ProductionLibc.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* One block outside the mapping and errno. The stack side condition
   tracks saved delay frames as well as the current function. *)
Definition saved_block pid a b original s :=
  (exists bytes, visible_mapping s (Some pid) = Some (shared_view b bytes)) /\
  stack_frame below_main a pid (runtime s) /\
  forall p st, current_process s pid = Some p -> life p = Running st ->
    Mem.valid_block (state_mem st) a /\ away a (errno_cell p) /\ keeps_block a original (state_mem st).

Lemma imported_static a b bytes m next : a <> b ->
  import_shared (Some (shared_view b bytes)) m = Some next -> keeps_block a m next.
Proof.
  intros Apart Copy. eapply Mem.storebytes_unchanged_on; [exact Copy|intros z Range;exact (not_eq_sym Apart)].
Qed.

Local Lemma stack_destination a req : stack_ticket req -> apart_cont below_main a (continuation req) ->
  away a (timespec_address req).
Proof.
  intros (dst & f & e & te & k & id & slot & ty & ofs & K & Length & Found & Addr) Saved.
  rewrite K in Saved. rewrite Addr. assert (Other : below_main f) by (unfold below_main;intros ->;discriminate Length).
  exact (proj1 Saved Other id _ ty Found).
Qed.

Local Lemma scheduled_static program s pid a b bytes original op w :
  ProgramLink.linked = Some program -> a <> b -> mapping (host_of s) = Some (shared_view b bytes) ->
  saved_block pid a b original s -> worker_action s (KernelEvent (ProcessAction pid op)) s ->
  schedule MmapGuard.linux_step (globalenv program) (host_of s) pid op w ->
  forall q st, PTree.get pid (processes w) = Some q -> life q = Running st ->
    Mem.valid_block (state_mem st) a /\ away a (errno_cell q) /\ keeps_block a original (state_mem st).
Proof.
  intros Link Apart Map (Visible & Stack & Protected) Ticket Schedule.
  inversion Schedule as [before reduced self proc source m action result view Found Active Read Move Export]; subst.
  intros q st After Live. cbn [update_life replace_processes processes] in After.
  rewrite PTree.gss in After. injection After as <-. cbn [life] in Live. subst result.
  destruct (Protected _ _ Found Active) as (Valid & Err & Old).
  pose proof Read as Import. rewrite Map in Import.
  pose proof (imported_static _ _ _ _ _ Apart Import) as Refresh.
  assert (Kept : keeps_block a m (state_mem st)).
  { destruct op; try contradiction.
    - destruct Ticket as [Cert _].
      assert (On : visible_mapping s (Some pid) = mapping (host_of s)).
      { destruct Visible as (data & View). unfold visible_mapping in *. destruct uses_shared_view; congruence. }
      assert (Safe : forall p c, current_process s pid = Some p -> life p = Running c ->
        Mem.valid_block (state_mem c) a /\ apart_stack below_main a c).
      { intros p c At L. exact (conj (proj1 (Protected p c At L)) (proj1 Stack p c At L)). }
      destruct (Cert program a Link On Safe True ltac:(intros _ data H;congruence)
        _ _ _ Found Active Read _ _ Move ltac:(congruence)) as [Keep|[Bad _]]; [|contradiction].
      eapply Mem.unchanged_on_implies; [exact Keep|intros x z E _;exact (conj E (or_introl I))].
    - inversion Move; subst.
    - inversion Move; subst; cbn [state_mem].
      assert (m0 = m) as ->.
      { apply (f_equal state_mem) in H. destruct source;exact H. }
      match goal with H : errno_after_semop _ _ ?r _ _ |- _ =>
        destruct r; cbn [errno_after_semop] in H; intuition subst; try apply Mem.unchanged_on_refl; eapply private_errno; eassumption end. }
  split; [eapply Mem.valid_block_unchanged_on; [exact Kept|eapply Mem.valid_block_unchanged_on; eassumption]|].
  split; [exact Err|]. eapply Mem.unchanged_on_trans; [exact Old|]. eapply Mem.unchanged_on_trans; eassumption.
Qed.

Local Lemma timed_static program s pid a b bytes original op rt :
  ProgramLink.linked = Some program -> a <> b -> mapping (host_of s) = Some (shared_view b bytes) ->
  saved_block pid a b original s -> worker_action s (KernelEvent op) s ->
  timed_step MmapGuard.linux_step (runtime s) op rt -> timed_actor op = Some pid ->
  forall q st, PTree.get pid (processes (timed_process_host rt)) = Some q -> life q = Running st ->
    Mem.valid_block (state_mem st) a /\ away a (errno_cell q) /\ keeps_block a original (state_mem st).
Proof.
  intros Link Apart Map Start Ticket Step Sel.
  inversion Step as [w now sleeps later Tick|w now sleeps action who next Idle Ordinary|
    w now sleeps who p st m req Idle At Live Read Enter|
    w now sleeps who p st m req wake next region Waiting At Live Read Wake Export]; subst;
    try discriminate Sel; injection Sel as ->;
    match goal with Eq : timed_host _ _ _ = runtime s |- _ =>
      assert (World : w = host_of s) by (unfold host_of;rewrite <- Eq;reflexivity);
      assert (Clock : sleeps = pending_sleeps (runtime s)) by (rewrite <- Eq;reflexivity);
      subst w sleeps end.
  - destruct Ordinary as (prog & L & Schedule). assert (prog = program) as -> by congruence.
    exact (scheduled_static _ _ _ _ _ _ _ _ _ Link Apart Map Start Ticket Schedule).
  - exact (proj2 (proj2 Start)).
  - intros q dst Found Running. cbn [timed_process_host update_life replace_processes processes] in Found.
    rewrite PTree.gss in Found. injection Found as <-. injection Running as <-.
    destruct Start as (_ & [_ Saved] & Protected).
    destruct (Protected _ _ At Live) as (Valid & Err & Old).
    rewrite Map in Read. pose proof (imported_static _ _ _ _ _ Apart Read) as Refresh.
    pose proof (private_wake _ _ _ _ _ _ _ Wake Err
      (stack_destination _ _ (proj1 (Ticket req Waiting)) (Saved _ Waiting))) as Kept.
    split; [eapply Mem.valid_block_unchanged_on; [exact Kept|eapply Mem.valid_block_unchanged_on; eassumption]|].
    split; [exact Err|]. eapply Mem.unchanged_on_trans; [exact Old|]. eapply Mem.unchanged_on_trans; eassumption.
Qed.

Lemma worker_kernel_static points program s pid a b original op after :
  ProgramLink.linked = Some program -> a <> b -> production_step program (linux points) s (KernelEvent op) after ->
  timed_actor op = Some pid -> worker_action s (KernelEvent op) after ->
  running_at pid after -> saved_block pid a b original s -> saved_block pid a b original after.
Proof.
  intros Link Apart Step Sel Ticket (p & st & At & Live) Start.
  pose proof Start as [(bytes & Visible) [Stack Protected]].
  pose proof (ProductionClientInduction.step_running _ _ _ _ _ _ Step Sel) as Active.
  pose proof (ProductionStackPrivate.advance_stack below_main a _ _ _ _ _ _ Link Step Active
    (fun p st F L => proj1 (Protected p st F L)) Stack) as Next.
  split; [|split; [exact Next|]]; inversion Step as [before event rt Timed| | |]; subst.
  - assert (Frame : backing_frame (visible_mapping s (timed_actor op)) (mapping (timed_process_host rt))).
    { pose proof (ProductionPeer.timed_frame _ _ _ _ Timed) as F. unfold visible_mapping,runtime_for in *.
      destruct (uses_shared_view s (timed_actor op));exact F. }
    destruct (ProductionPeer.merged_visible s (project_kernel (linux points) s op rt) _ rt pid p st
      eq_refl eq_refl eq_refl Frame At Live _ _ Visible) as (now & View & _). now exists now.
  - rewrite Sel in Timed. unfold visible_mapping in Visible. unfold runtime_for in Timed.
    destruct (uses_shared_view _ _) eqn:Uses; [|discriminate].
    exact (timed_static program s pid a b bytes original op rt Link Apart Visible Start ltac:(destruct op;exact Ticket) Timed Sel).
Qed.

Local Lemma diagnostic_static s pid p a st m reply out updated :
  ProductionDiagnostics.diagnostic_reply s pid p (with_mem st m) reply out updated ->
  Mem.valid_block m a -> away a (errno_cell p) -> apart_stack below_main a st ->
  apart_stack below_main a out /\ keeps_block a m (state_mem out).
Proof.
  destruct st; inversion 1; subst; intros Valid Err Stack; split; try exact Stack.
  - match goal with W : ConfigReadReportIO.report_errno _ _ ?error _ |- _ =>
      destruct error; cbn [ConfigReadReportIO.report_errno] in W; [eapply private_errno; eassumption|subst; apply Mem.unchanged_on_refl] end.
  - match goal with Text : ProductionDiagnostics.readonly_text _ _ _ _ |- _ =>
      destruct (text_reply_frame _ _ _ _ _ Text) as (_ & Frame & _);
      eapply Mem.unchanged_on_implies; [exact Frame|intros x z -> _;exact Valid] end.
Qed.

Lemma worker_diagnostic_static s pid a b original reply after :
  a <> b -> ProductionDiagnostics.scheduled_diagnostic pid reply s after ->
  saved_block pid a b original s -> saved_block pid a b original after.
Proof.
  intros Apart Diag. destruct Diag as [s pid p before m reply out view updated Found Active Read D Export].
  intros ((bytes & Visible) & [Stack Timers] & Protected).
  destruct (Protected _ _ Found Active) as (Valid & Err & Old).
  pose proof Read as Import. rewrite Visible in Import.
  pose proof (imported_static _ _ _ _ _ Apart Import) as Refresh.
  destruct (diagnostic_static _ _ _ _ _ _ _ _ _ D (Mem.valid_block_unchanged_on _ _ _ _ Refresh Valid)
    Err (Stack _ _ Found Active)) as [Safe Frame].
  split.
  - assert (Back : backing_frame (visible_mapping s (Some pid)) view) by
      exact (ProductionPeer.export_frame _ _ _ Export).
    set (next := ProductionLibc.update_libc s pid p out view updated).
    set (w := host_of s).
    set (rt := timed_host (update_life (host (processes w) view (semaphore_set w) (adjustments w)) pid p (Running out))
      (monotonic_now (runtime s)) (pending_sleeps (runtime s))).
    assert (Present : current_process next pid = Some (process (parent_pid p) (errno_cell p) (Running out))) by apply PTree.gss.
    destruct (ProductionPeer.merged_visible s next (Some pid) rt pid _ _ eq_refl eq_refl eq_refl Back Present eq_refl
      _ _ Visible) as (data & View & _). now exists data.
  - split.
    + split; [|exact Timers]. intros q c At Live.
      change (PTree.get pid (PTree.set pid (process (parent_pid p) (errno_cell p) (Running out))
        (processes (host_of s))) = Some q) in At. rewrite PTree.gss in At. injection At as <-. injection Live as <-. exact Safe.
    + intros q c At Live. change (PTree.get pid (PTree.set pid (process (parent_pid p) (errno_cell p) (Running out))
        (processes (host_of s))) = Some q) in At. rewrite PTree.gss in At. injection At as <-. injection Live as <-.
      split; [eapply Mem.valid_block_unchanged_on; [exact Frame|eapply Mem.valid_block_unchanged_on; eassumption]|].
      split; [exact Err|]. eapply Mem.unchanged_on_trans; [exact Old|]. eapply Mem.unchanged_on_trans; eassumption.
Qed.

Lemma progress_running program ext pid s :
  worker_progress program ext pid s -> running_at pid s.
Proof.
  intros [(e & after & Sel & Step)|(p & st & At & Live & _)].
  - exact (ProductionClientInduction.step_running _ _ _ _ _ _ Step Sel).
  - exists p,st. now split.
Qed.

Theorem worker_static_interval points program call run pid n t a b original :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> a <> b ->
  n <= t -> worker_interval program (linux points) run pid n t ->
  saved_block pid a b original (at_state run n) -> running_at pid (at_state run t) ->
  saved_block pid a b original (at_state run t).
Proof.
  intros Link Exec Apart Time [_ [Actions Progress]] Start. induction Time as [|j Time IH]; [exact (fun _ => Start)|].
  intro End. pose proof (progress_running _ _ _ _ (Progress j ltac:(lia))) as Active.
  specialize (IH ltac:(intros i e B; apply Actions;lia) ltac:(intros i B;apply Progress;lia) Active).
  pose proof (proj2 Exec j) as Step. destruct (action_at run j) as [e|] eqn:Act; [|rewrite (proj1 Step);exact IH].
  destruct Step as [_ Step]. destruct (Classical_Prop.classic (event_process e = Some pid)) as [Sel|Other].
  - specialize (Actions j e ltac:(lia) Act Sel). destruct e as [op|who result|who code|who].
    + exact (worker_kernel_static _ _ _ _ _ _ _ _ _ Link Apart Step Sel Actions End IH).
    + contradiction.
    + injection Sel as ->. exact (worker_diagnostic_static _ _ _ _ _ _ _ Apart Actions IH).
    + injection Sel as ->. destruct End as (q & c & Lookup & Running).
      destruct (ProductionKill.sigkill_delivery_cancels_sleep_and_sets_wait_status _ _ _ _ _ Step)
        as (_ & _ & victim & At & _ & Dead). congruence.
  - destruct Active as (p & st & Found & Live).
    destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Other Found Live) as (At & Sleep).
    destruct IH as ((bytes & Map) & [Stack Timer] & Old).
    destruct (linux_step_frames_peer_backing _ _ _ _ _ _ _ _ Step Other Found Live _ _ Map) as (data & View & _).
    split; [now exists data|]. split.
    + split; [|intros req Pending;rewrite Sleep in Pending;now apply Timer].
      intros q c Lookup Life. change (current_process (at_state run (S j)) pid = Some q) in Lookup. rewrite At in Lookup. injection Lookup as <-.
      exact (Stack _ _ Found Life).
    + intros q c Lookup Life. rewrite At in Lookup. injection Lookup as <-. exact (Old _ _ Found Life).
Qed.
