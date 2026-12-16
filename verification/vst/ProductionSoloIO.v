From Coq Require Import Lia List PArith Strings.String ZArith.
From compcert Require Import AST Clight Ctypes Globalenvs Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProcessWritev ProductionClockFrame ProductionExecution
  ProductionRootKernel WriteAllEntry.
From SemFlow Require ProcessLinuxFile ProductionDiagnostics ProductionProgress ProductionSingleRoot.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

(* During final serialization no other process can change the memory or
   the output between a request and its selection by the scheduler. *)
Local Lemma solo_peer points program call w s ep st event after :
  attached_root call w s -> root_alone call ep st w ->
  production_step program (linux points) s event after -> event_process event <> Some (root_pid call) ->
  exists future, after = at_clock s future.
Proof.
  intros Phase Alone Step Other.
  assert (Present : forall pid p, PTree.get pid (processes (host_of s)) = Some p -> pid = root_pid call).
  { rewrite (attached_host _ _ _ Phase). intros pid p At. exact (proj1 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone At)). }
  inversion Step as [before timed local Timed | before out local output result Open Write |
    before result who reply pr ef args ret cc operands cont memory Found Live Free Clock External |
    before who pr state Pending Nonroot Found Parent Live]; subst before event after.
  - rewrite (ProductionRootKernel.attached_runtime _ _ _ Phase) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [before now requests future Advances | before now requests kind pid next Free Move |
      before now requests pid p source synced req Free Found Live Imported Enter |
      before now requests pid p source synced req wake next view Ticket Found Live Imported Wake Exported].
    all: assert (before = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
    + exists future. unfold project_kernel, merge_runtime, at_clock. rewrite (attached_view _ _ _ Phase).
      cbn [kernel_acquisitions timed_process_host monotonic_now pending_sleeps]. rewrite app_nil_r.
      replace requests with (pending_sleeps (runtime s)) by now rewrite <- Runtime.
      replace (host_mapping (host_of s) (mapping (host_of s))) with (host_of s) by now destruct (host_of s).
      reflexivity.
    + destruct Move as (linked & Link & Move). inversion Move; subst.
      match goal with At : PTree.get pid (processes (host_of s)) = Some _ |- _ =>
        apply False_ind; apply Other; rewrite (Present _ _ At); reflexivity end.
    + exfalso. apply Other. rewrite (Present _ _ Found). reflexivity.
    + exfalso. apply Other. rewrite (Present _ _ Found). reflexivity.
  - rewrite (ProductionRootKernel.attached_runtime _ _ _ Phase) in Write.
    inversion Write as [|before now requests file p source synced result' next bytes view
      Free Found Live Import Reply Export]; subst.
    assert (before = host_of s) as -> by (unfold host_of; match goal with Eq : timed_host _ _ _ = runtime s |- _ => now rewrite <- Eq end).
    exfalso. apply Other. cbn [event_process]. now rewrite (Present _ _ Found).
  - exfalso. apply Other. rewrite (Present _ _ Found). reflexivity.
  - exfalso. apply Other. rewrite (Present _ _ Found). reflexivity.
Qed.

Theorem fair_solo_call points program call run w ep ef args ret cc operands k m n :
  execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) ->
  root_alone call ep (Callstate (External ef args ret cc) operands k m) w ->
  (forall now, pid_enabled program (linux points) (root_pid call) (at_clock (at_state run n) now)) ->
  exists j event, (n <= j)%nat /\ attached_root call w (at_state run j) /\
    attached_resources (at_state run n) (at_state run j) /\ timeline (at_state run j) = timeline (at_state run n) /\
    action_at run j = Some event /\ event_process event = Some (root_pid call) /\
    production_step program (linux points) (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec Fair Root Alone Enabled.
  set (phase := fun s => exists now, s = at_clock (at_state run n) now).
  assert (Initial : phase (at_state run n)) by (eexists; symmetry; apply at_current_clock).
  assert (Stable : forall s, phase s -> attached_root call w s).
  { intros s [now ->]. destruct Root. now constructor. }
  assert (Active : forall s, phase s -> ~ returned call s /\ pid_enabled program (linux points) (root_pid call) s).
  { intros s [now ->]. split; [|exact (Enabled now)]. intros (status & p & memory & Found & _ & Live).
    change (PTree.get (root_pid call) (processes (host_of (at_state run n))) = Some p) in Found.
    rewrite (attached_host _ _ _ Root) in Found. destruct (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone Found) as (_ & ->).
    discriminate Live. }
  assert (Peers : forall s e t, phase s -> production_step program (linux points) s e t ->
    event_process e <> Some (root_pid call) -> phase t).
  { intros s e t Here Move Other. destruct (solo_peer _ _ _ _ _ _ _ _ _ (Stable s Here) Alone Move Other) as (time & ->).
    destruct Here as [now ->]. exists time. reflexivity. }
  destruct (ProductionProgress.fair_phase_selects_process _ _ _ _ _ _ phase Exec Fair Initial Active Peers)
    as (j & event & Later & Here & Action & Selected & Step).
  exists j,event. refine (conj Later (conj (Stable _ Here) (conj _ (conj _ (conj Action (conj Selected Step))))));
    destruct Here as [now ->]; unfold attached_resources, ProductionSingleRoot.single_root_resources; repeat split.
Qed.

From SemFlow Require WaitOracle WriteAllIO.

Local Definition writer ep caller regs fd table ofs count m := process None ep
  (Running (at_write_all_writev caller regs fd (Vptr table ofs) count m)).

Local Lemma solo_writev_enabled points program call w ep s caller regs fd table ofs count m out vectors :
  attached_root call w s ->
  root_alone call ep (at_write_all_writev caller regs fd (Vptr table ofs) count m) w ->
  import_shared (mapping w) m = Some m -> active_output s = Some (output_file (root_pid call) fd out) ->
  1 <= Int.signed count <= 1024 ->
  read_write_vectors m table (Ptrofs.unsigned ofs) (Z.to_nat (Int.signed count)) = Some vectors ->
  forall now, pid_enabled program (linux points) (root_pid call) (at_clock s now).
Proof.
  intros Root Alone Sync Open Range Read now.
  assert (Attached : attached_root call w (at_clock s now)) by (destruct Root; now constructor).
  exists (OutputEvent (root_pid call) (Transferred O)). eexists. split; [reflexivity|].
  eapply ProductionOutput with (output := output_file (root_pid call) fd out); [exact Open|].
  rewrite (ProductionRootKernel.attached_runtime _ _ _ Attached). unfold at_clock. cbn [runtime].
  rewrite (attached_host _ _ _ Root), (attached_idle _ _ _ Root).
  eapply ScheduledWritev with (pr := writer ep caller regs fd table ofs count m) (synchronized := m).
  - apply PTree.gempty.
  - unfold root_alone in Alone. rewrite Alone. apply PTree.gss.
  - reflexivity.
  - exact Sync.
  - eapply RegularFileWritev; [exact Range|exact Read|]. apply TransferBytes; [lia|vm_compute; discriminate].
  - exact (ProcessCore.shared_snapshot_round_trip _ _ _ Sync).
Qed.

Local Lemma solo_writev_selected points program call w ep s caller regs fd table ofs count m out event after :
  attached_root call w s -> root_alone call ep (at_write_all_writev caller regs fd (Vptr table ofs) count m) w ->
  active_output s = Some (output_file (root_pid call) fd out) ->
  event_process event = Some (root_pid call) -> production_step program (linux points) s event after ->
  exists result next output, event = OutputEvent (root_pid call) result /\
    ProcessLinuxFile.linux_file_step (file_host (timed_host w (monotonic_now (runtime s)) (pending_sleeps (runtime s)))
      (output_file (root_pid call) fd out)) (FileWritev result) (file_host next output) /\
    after = project_output s next output.
Proof.
  intros Phase Alone Active Selected Step.
  assert (Present : forall pid p, current_process s pid = Some p -> p = writer ep caller regs fd table ofs count m).
  { unfold current_process. rewrite (attached_host _ _ _ Phase). intros pid p At.
    exact (proj2 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Alone At)). }
  unfold current_process in Present.
  destruct Step as [s timed local Timed | s file local output result Open Write |
    s result who reply pr ef args ret cc operands cont memory Found Live Free Clock External |
    s who pr state Pending Nonroot Found Parent Live].
  - rewrite (ProductionRootKernel.attached_runtime _ _ _ Phase) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [before now requests future Advances | before now requests kind pid next Free Move |
      before now requests pid p source synced req Free Found Live Imported Enter |
      before now requests pid p source synced req wake next view Ticket Found Live Imported Wake Exported].
    all: assert (before = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
    + discriminate Selected.
    + destruct Move as (linked & Link & Move). inversion Move as [a z who p src sync op life' region At Life Import Reduced Export]; subst.
      rewrite (Present _ _ At) in Life. cbn [writer life] in Life. injection Life as <-.
      pose proof (ProductionRootKernel.has_kernel_control _ _ _ _ _ _ _ _ Reduced) as Control.
      exfalso. clear - Control. cbn [with_mem at_write_all_writev syscall kernel_control] in Control. simpl in Control. intuition discriminate.
    + rewrite (Present _ _ Found) in Live. cbn [writer life] in Live. injection Live as <-. inversion Enter.
    + pose proof (attached_idle _ _ _ Phase) as Idle. rewrite <- Runtime in Idle. cbn in Idle.
      rewrite Idle, PTree.gempty in Ticket. discriminate Ticket.
  - rewrite Active in Open. injection Open as <-. rewrite (ProductionRootKernel.attached_runtime _ _ _ Phase) in Write.
    exists result,local,output. split; [reflexivity|]. split; [|reflexivity].
    rewrite <- (attached_host _ _ _ Phase). unfold host_of. destruct (runtime s). exact Write.
  - exfalso. eapply linux_external_excludes_timed_control; [|exact External]. intros p src At Life.
    rewrite (Present _ _ At) in Life. cbn [writer life] in Life. injection Life as <-. right. right. reflexivity.
  - exfalso. apply Nonroot. rewrite (attached_launch _ _ _ Phase). now injection Selected.
Qed.

Definition written_frame call fd bytes before after :=
  active_output after = Some (output_file (root_pid call) fd bytes) /\
  disk_output after = Some (map ascii_of_byte bytes) /\ disk_input after = disk_input before /\
  libc after = libc before /\ acquired_resources after = acquired_resources before /\
  output_handle after = output_handle before /\ sigchld_configured after = sigchld_configured before /\
  semaphore_set (host_of after) = semaphore_set (host_of before) /\
  adjustments (host_of after) = adjustments (host_of before) /\ mapping (host_of after) = mapping (host_of before).

Theorem fair_solo_writev points program call run w ep caller regs fd table ofs count m out vectors view n :
  execution program (linux points) call run -> fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) ->
  root_alone call ep (at_write_all_writev caller regs fd (Vptr table ofs) count m) w ->
  mapping w = Some view -> import_shared (Some view) m = Some m -> WaitOracle.private_wait_cell (Some view) ep ->
  aliased_paths call = false -> active_output (at_state run n) = Some (output_file (root_pid call) fd out) ->
  1 <= Int.signed count <= 1024 ->
  read_write_vectors m table (Ptrofs.unsigned ofs) (Z.to_nat (Int.signed count)) = Some vectors ->
  exists j result value m' bytes,
    let s := at_state run (S j) in
    (n <= j)%nat /\ action_at run j = Some (OutputEvent (root_pid call) result) /\
    transfer (writer ep caller regs fd table ofs count m) m vectors out result value m' bytes /\
    import_shared (Some view) m' = Some m' /\ attached_root call (host_of s) s /\
    root_alone call ep (Returnstate value (writev_cont caller regs) m') (host_of s) /\
    timeline s = timeline (at_state run n) /\ written_frame call fd bytes (at_state run n) s.
Proof.
  intros Exec Fair Root Alone Map Sync Private Distinct Open Range Read.
  assert (Current : import_shared (mapping w) m = Some m) by now rewrite Map.
  pose proof (solo_writev_enabled points program _ _ _ _ _ _ _ _ _ _ _ _ _ Root Alone Current Open Range Read) as Enabled.
  destruct (fair_solo_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Fair Root Alone Enabled)
    as (j & event & Later & Here & (Active & Frame) & Timeline & Action & Selected & Step).
  destruct (solo_writev_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Alone (eq_trans Active Open) Selected Step)
    as (result & next & output & -> & Move & Project).
  set (req := at_write_all_writev caller regs fd (Vptr table ofs) count m) in *.
  set (pr := writer ep caller regs fd table ofs count m).
  assert (Found : PTree.get (root_pid call) (processes w) = Some pr).
  { unfold root_alone in Alone. rewrite Alone. apply PTree.gss. }
  destruct (WriteAllIO.scheduled_writev_inv w _ _ (output_file (root_pid call) fd out) pr req m result _
    Found eq_refl Current Move) as (ret & bytes & region & Reply & Export & Change).
  change (regular_file_writev pr fd out req result ret bytes) in Reply.
  pose proof (WriteAllIO.writev_reply_preserves_import pr fd out req result ret bytes view Private Sync Reply) as Keep.
  rewrite Map, (ProcessCore.shared_snapshot_round_trip _ _ _ Keep) in Export. injection Export as <-.
  assert (Same : host (processes w) (Some view) (semaphore_set w) (adjustments w) = w).
  { destruct w; cbn in Map. now subst. }
  rewrite Same in Change. injection Change as -> ->.
  assert (Effect : exists value mem', ret = Returnstate value (writev_cont caller regs) mem' /\
    transfer pr m vectors out result value mem' bytes).
  { unfold req, at_write_all_writev, syscall in Reply. inversion Reply; subst.
    match goal with Dec : read_write_vectors _ _ _ _ = Some ?vs |- _ =>
      first [constr_eq Dec Read; fail 1 | rewrite Read in Dec; injection Dec as <-] end.
    eexists _,_. split; [reflexivity|assumption]. }
  destruct Effect as (value & m' & -> & Transfer).
  exists j,result,value,m',bytes. cbn zeta. refine (conj Later (conj Action (conj Transfer (conj Keep _)))).
  rewrite Project. unfold written_frame, project_output, write_output_bytes, merge_runtime, host_of.
  rewrite (attached_view _ _ _ Here), (attached_launch _ _ _ Here), Distinct.
  destruct Frame as (Input & Disk & Lib & Ledger & Handle & Signal & Sem & Adj).
  rewrite (attached_host _ _ _ Here) in Sem, Adj. unfold host_of in Sem, Adj.
  unfold root_alone in *. cbn [runtime timed_process_host host_mapping update_life replace_processes
    processes parent_pid errno_cell pr writer mapping semaphore_set adjustments active_output disk_output
    disk_input libc acquired_resources output_handle sigchld_configured timeline file_contents file_owner].
  split; [constructor; [reflexivity|reflexivity|exact (attached_idle _ _ _ Here)|reflexivity|exact (attached_closed _ _ _ Here)]|].
  split; [rewrite Alone, PTree.set2; reflexivity|].
  repeat split; try assumption. exact (f_equal mapping (eq_sym (attached_host _ _ _ Root))).
Qed.
