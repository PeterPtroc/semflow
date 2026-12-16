From Coq Require Import Lia List PArith Strings.String ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClockFrame ProductionExecution ProductionFormat
  ProductionLibc ProductionRootKernel ProductionSoloIO ProductionSoloExternal ProductionWriteSite.
From SemFlow Require ProcessInputClose ProcessLinuxFile ProcessWritev ProductionDiagnostics ProductionInput
  ProductionSingleRoot.
Local Notation linux := ProductionDiagnostics.linux_integration.

Local Lemma format_selected points program call w ep s st next event after :
  attached_root call w s -> root_alone call ep st w -> format_reply st next ->
  import_shared (mapping w) (state_mem st) = Some (state_mem st) ->
  import_shared (mapping w) (state_mem next) = Some (state_mem next) ->
  event_process event = Some (root_pid call) -> production_step program (linux points) s event after ->
  after = update_libc s (root_pid call) (process None ep (Running st)) next (mapping w) (libc s).
Proof.
  intros Phase Alone Format Sync Final Selected Step.
  assert (Untimed : ~ timed_control st) by (destruct Format; unfold timed_control, kernel_control; simpl; intuition discriminate).
  destruct (solo_external_selected _ _ _ _ _ _ _ _ _ Phase Alone Untimed Selected Step) as (reply & -> & External).
  assert (Present : forall pid p, current_process s pid = Some p -> p = process None ep (Running st)).
  { unfold current_process. rewrite (attached_host _ _ _ Phase). intros pid p At.
    exact (proj2 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone At)). }
    assert (Caller : forall p src, current_process s (root_pid call) = Some p -> life p = Running src -> output_or_unmap src).
    { intros p src At Life. rewrite (Present _ _ At) in Life. injection Life as <-. destruct Format; [left|right;left]; reflexivity. }
    destruct (external_output_or_unmap _ _ _ _ _ _ (attached_closed _ _ _ Phase) Caller External)
      as [Unmap|(p & src & synced & returned & view & At & Life & Import & Reply & Export & ->)].
    { inversion Unmap; subst; match goal with F : current_process _ _ = Some ?p, L : life ?p = Running _ |- _ =>
        rewrite (Present _ _ F) in L; injection L as E; rewrite E in Format; inversion Format end. }
    rewrite (Present _ _ At) in Life |- *. injection Life as <-.
    unfold visible_mapping,uses_shared_view in Import,Export.
    rewrite (attached_view _ _ _ Phase),(attached_host _ _ _ Phase) in Import,Export.
    change (import_shared (mapping w) (state_mem st) = Some synced) in Import.
    rewrite Sync in Import. injection Import as <-.
    rewrite ProductionSingleRoot.same_state_mem in Reply.
    replace returned with next in * by (eapply format_reply_unique; eassumption).
    change (export_shared (mapping w) (state_mem next) = Some view) in Export.
    rewrite (shared_snapshot_round_trip _ _ _ Final) in Export. injection Export as <-. reflexivity.
Qed.

Local Lemma format_enabled points program call w ep s st next :
  attached_root call w s -> root_alone call ep st w -> format_reply st next ->
  import_shared (mapping w) (state_mem st) = Some (state_mem st) ->
  import_shared (mapping w) (state_mem next) = Some (state_mem next) ->
  forall now, pid_enabled program (linux points) (root_pid call) (at_clock s now).
Proof.
  intros Phase Alone Format Sync Final now.
  assert (Found : current_process (at_clock s now) (root_pid call) = Some (process None ep (Running st))).
  { change (PTree.get (root_pid call) (processes (host_of s)) = Some (process None ep (Running st))). unfold root_alone in Alone.
    rewrite (attached_host _ _ _ Phase),Alone,PTree.gss. reflexivity. }
  assert (View : visible_mapping (at_clock s now) (Some (root_pid call)) = mapping w).
  { change (visible_mapping s (Some (root_pid call)) = mapping w). unfold visible_mapping,uses_shared_view.
    rewrite (attached_view _ _ _ Phase),(attached_host _ _ _ Phase). reflexivity. }
  assert (Scheduled : scheduled_libc (root_pid call) (at_clock s now)
    (update_libc (at_clock s now) (root_pid call) (process None ep (Running st)) next (mapping w) (libc (at_clock s now)))).
  { eapply ScheduledLibc with (before := st) (imported := state_mem st); [exact Found|reflexivity| | |].
    - rewrite View. exact Sync.
    - constructor 3. rewrite ProductionSingleRoot.same_state_mem. exact Format.
    - rewrite View. exact (shared_snapshot_round_trip _ _ _ Final). }
  exists (ExternalEvent (root_pid call) ExternalOK). match type of Scheduled with scheduled_libc _ _ ?t => exists t end. split; [reflexivity|].
  assert (Free : PTree.get (root_pid call) (pending_sleeps (runtime (at_clock s now))) = None).
  { change (PTree.get (root_pid call) (pending_sleeps (runtime s)) = None). rewrite (attached_idle _ _ _ Phase). apply PTree.gempty. }
  destruct Format. all: eapply ProductionExternal; [exact Found|reflexivity|exact Free|reflexivity|right; right; right; right; left; exact (conj eq_refl Scheduled)].
Qed.

Theorem write_site_format points program call run origin view ep fd out st next n :
  execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  write_site call origin view ep fd out st (at_state run n) -> format_reply st next ->
  import_shared (Some view) (state_mem st) = Some (state_mem st) ->
  import_shared (Some view) (state_mem next) = Some (state_mem next) ->
  exists j, (n < j)%nat /\ write_site call origin view ep fd out next (at_state run j).
Proof.
  intros Exec Fair Site Format Sync Final. pose proof Site as [Root Alone Map File].
  rewrite <- Map in Sync,Final.
  pose proof (format_enabled points program _ _ _ _ _ _ Root Alone Format Sync Final) as Enabled.
  assert (Call : exists ef args ret cc operands k m, st = Callstate (External ef args ret cc) operands k m).
  { destruct Format; repeat eexists. }
  destruct Call as (ef & args & ret & cc & operands & k & m & ->).
  destruct (fair_solo_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Fair Root Alone Enabled)
    as (t & e & Time & Here & Frame & _ & _ & Selected & Step).
  pose proof (format_selected _ _ _ _ _ _ _ _ _ _ Here Alone Format Sync Final Selected Step) as Result.
  exists (S t). split; [lia|]. rewrite Result.
  eapply site_framed with (w := host_of (update_libc (at_state run t) (root_pid call)
     (process None ep (Running (Callstate (External ef args ret cc) operands k m))) next
     (mapping (host_of (at_state run n))) (libc (at_state run t)))); [exact Site| | | |].
  - constructor; [reflexivity|exact (attached_launch _ _ _ Here)|exact (attached_idle _ _ _ Here)|
      exact (attached_view _ _ _ Here)|exact (attached_closed _ _ _ Here)].
  - unfold root_alone in *. cbn [host_of update_libc merge_runtime host_mapping runtime timed_process_host processes
      update_life replace_processes parent_pid errno_cell]. rewrite (attached_host _ _ _ Here), Alone, PTree.set2. reflexivity.
  - exact Frame.
  - unfold host_of, update_libc, merge_runtime. rewrite (attached_view _ _ _ Here). reflexivity.
Qed.
