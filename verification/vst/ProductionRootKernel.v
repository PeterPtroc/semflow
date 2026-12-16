From Coq Require Import Arith Classical Lia List PArith Relation_Operators Strings.String.
From VST.veric Require Import Clight_lemmas.
From compcert Require Import AST Clight Cop Ctypes Globalenvs Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution.
From SemFlow Require ClightLocal MainMmap MmapGuard ProcessDiagnostics ProcessInputClose ProcessLinuxFile
  ProcessSequential ProcessWritev ProductionClockFrame ProductionDiagnostics ProductionFileOpen ProductionInput ProductionKill ProductionLibc
  ProductionOutputFile ProductionProgress ProductionSignalSetup ProductionSingleRoot ProductionUnmap ProgramLink.

Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation linux_step := MmapGuard.linux_step.
Local Notation at_clock := ProductionClockFrame.at_clock.

Definition kernel_control st :=
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ =>
      In name ["fork"; "getpid"; "__errno_location"; "_exit"; "waitpid";
        "__atomic_load_4"; "__atomic_store_4"; "mmap"; "semget"; "semctl"; "semop"]%string
  | Callstate (External _ _ _ _) _ _ _ => False
  | _ => True
  end.

Local Lemma kernel_control_with_mem st m : kernel_control (with_mem st m) = kernel_control st.
Proof. destruct st; reflexivity. Qed.

(* Kernel, timer and vector write requests all have dedicated transitions
   outside the production libc union. *)
Definition timed_control st := kernel_control st \/
  match st with
  | Callstate (External (EF_external name _) _ _ _) _ _ _ => name = "nanosleep"%string \/ name = "writev"%string
  | _ => False
  end.

Local Lemma timed_control_with_mem st m : timed_control (with_mem st m) = timed_control st.
Proof. destruct st; reflexivity. Qed.

Local Lemma has_kernel_control ge w pid p st event l w' :
  reduce linux_step ge pid p w st event l w' -> kernel_control st.
Proof.
  destruct 1; try solve [unfold syscall, kernel_control; simpl; tauto].
  destruct s as [|[|fn]|]; try exact I. contradiction.
Qed.

Local Ltac reject_kernel_control Control :=
  lazymatch type of Control with
  | timed_control _ => unfold timed_control, kernel_control in Control; simpl in Control; intuition discriminate
  | kernel_control ?st =>
      let IsKernel := eval hnf in (kernel_control st) in
      change IsKernel in Control; simpl in Control; intuition discriminate
  end.

Local Ltac reject_reader Caller :=
  match goal with Found : PTree.get _ (processes _) = Some ?p, Live : life ?p = Running _ |- _ =>
    let Control := fresh "Control" in pose proof (Caller _ _ Found Live) as Control; reject_kernel_control Control
  end.

Local Lemma diagnostic_excludes_kernel ge w log w' event pid :
  ProcessDiagnostics.diagnostic_step ge (ProcessDiagnostics.diagnostic_host w log) event w' ->
  ProductionInput.reader_reply (ProcessInputClose.ReaderAfterClose event) = Some (pid, ExternalOK) ->
  (forall p st, PTree.get pid (processes w) = Some p -> life p = Running st -> timed_control st) -> False.
Proof.
  intros Step Class Caller. inversion Step; subst; cbn [ProductionInput.reader_reply] in Class.
  - discriminate Class.
  - injection Class as <-. reject_reader Caller.
  - injection Class as <-. destruct kind; reject_reader Caller.
Qed.

Lemma linux_external_excludes_timed_control points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> timed_control st) ->
  ~ external_call (linux points) program pid reply s s'.
Proof.
  intros Caller.
  cbn [ProductionDiagnostics.linux_integration ProductionDiagnostics.integrate_diagnostics
    ProductionUnmap.integrate_cleanup ProductionUnmap.integrate_munmap
    ProductionKill.integrate_kill_signal_libc_files ProductionKill.integrate_kill
    ProductionSignalSetup.integrate_signal_libc_files ProductionSignalSetup.integrate_signal_setup
    ProductionLibc.integrate_libc_files ProductionLibc.integrate_libc ProductionOutputFile.integrate_files
    ProductionOutputFile.integrate_output_management ProductionFileOpen.integrate_input_management
    ProductionInput.integrate_reader external_call].
  intros [Print | [Unmap | [Kill | [Signal | [[_ Libc] | [Output | [[_ Input] | [Reader | Impossible]]]]]]]].
  - destruct Print as [before who p st synced code next view updated Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as Control. rewrite <- (timed_control_with_mem _ synced) in Control.
    destruct Reply; reject_kernel_control Control.
  - destruct Unmap;
      match goal with Found : current_process _ _ = Some _, Live : life _ = Running _ |- _ =>
        let Control := fresh "Control" in pose proof (Caller _ _ Found Live) as Control; reject_kernel_control Control
      end.
  - destruct Kill as [before who p child st synced code next view pending Owner Other Range Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as Control. rewrite <- (timed_control_with_mem _ synced) in Control.
    destruct Reply; reject_kernel_control Control.
  - destruct Signal as [before who p st synced code next view configured Owner Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as Control. rewrite <- (timed_control_with_mem _ synced) in Control.
    destruct Reply; reject_kernel_control Control.
  - destruct Libc as [before who p st synced next view updated Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as Control. rewrite <- (timed_control_with_mem _ synced) in Control.
    destruct Reply as [request returned rest NoInput Free | request returned log label attempt emitted Present Owner Report | request returned Format].
    + destruct Free. reject_kernel_control Control.
    + inversion Report; subst. reject_kernel_control Control.
    + destruct Format; reject_kernel_control Control.
  - destruct Output as [before who code p st synced next view effects Found Live Import Reply Export].
    pose proof (Caller _ _ Found Live) as Control. rewrite <- (timed_control_with_mem _ synced) in Control.
    destruct Reply; reject_kernel_control Control.
  - destruct Input;
      match goal with Found : current_process _ _ = Some _, Live : life _ = Running _ |- _ =>
        let Control := fresh "Control" in pose proof (Caller _ _ Found Live) as Control; reject_kernel_control Control
      end.
  - destruct Reader as [before session event next who code Active Step Class Visible].
    unfold current_process in Caller. unfold ProductionInput.reader_of, ProductionInput.input_host_of in Active.
    destruct (diagnostics (libc before)) as [log|]; destruct (input_stream (libc before)) as [stream|];
      try discriminate Active; injection Active as <-; inversion Step; subst; clear Step.
    + match goal with Read : ProcessInput.input_step _ _ _ _ |- _ => inversion Read; subst end.
      * eapply diagnostic_excludes_kernel; [eassumption| |exact Caller]. destruct action0; cbn in Class |- *; congruence.
      * destruct status; injection Class as <- <-; reject_reader Caller.
      * injection Class as <- <-. destruct indicator; reject_reader Caller.
      * lazymatch goal with Call : ProcessInput.input_memory_call ?p ?kind ?pending ?returned |- _ =>
          destruct kind as [| | | |from to|from [allocated|]|]; cbn [ProductionInput.reader_reply] in Class;
          injection Class as <- <-; cbn [ProcessInput.input_memory_call] in Call; inversion Call; subst;
          reject_reader Caller
        end.
    + match goal with Close : ProcessInputClose.libc_fclose _ _ _ _ _ |- _ => inversion Close; subst end.
      destruct reply; cbn [ProductionInput.reader_reply] in Class; injection Class as <- <-; reject_reader Caller.
    + eapply diagnostic_excludes_kernel; [eassumption| |exact Caller]. destruct action; cbn in Class |- *; congruence.
  - exact Impossible.
Qed.

Lemma linux_external_excludes_kernel_control points program pid reply s s' :
  (forall p st, current_process s pid = Some p -> life p = Running st -> kernel_control st) ->
  ~ external_call (linux points) program pid reply s s'.
Proof.
  intro Caller. apply linux_external_excludes_timed_control. intros p st Found Live.
  left. exact (Caller p st Found Live).
Qed.

Record attached_root call w s : Prop := {
  attached_host : host_of s = w;
  attached_launch : launch s = call;
  attached_idle : pending_sleeps (runtime s) = PTree.empty _;
  attached_view : root_mapping_detached s = false;
  attached_closed : input_stream (libc s) = None
}.

Definition root_alone call ep st w :=
  processes w = PTree.set (root_pid call) (process None ep (Running st)) (PTree.empty _).

Local Lemma only_running_root call ep st w pid p :
  root_alone call ep st w -> PTree.get pid (processes w) = Some p ->
  pid = root_pid call /\ p = process None ep (Running st).
Proof.
  intros Alone Found. unfold root_alone in Alone. rewrite Alone in Found.
  destruct (Pos.eq_dec pid (root_pid call)) as [-> | Different].
  - rewrite PTree.gss in Found. injection Found as <-. now split.
  - rewrite PTree.gso, PTree.gempty in Found by exact Different. discriminate Found.
Qed.

Local Lemma attached_runtime call w s :
  attached_root call w s -> forall actor, runtime_for s actor = runtime s.
Proof. intros [_ _ _ Attached _] [pid|]; [unfold runtime_for, uses_shared_view; now rewrite Attached|reflexivity]. Qed.

Local Lemma attached_kernel_host points call w s event local :
  attached_root call w s ->
  runtime (project_kernel (linux points) s event local) = local.
Proof.
  intros [_ _ _ Attached _]. unfold project_kernel, merge_runtime.
  rewrite Attached. destruct local as [[ps view sem adj] now sleeps]. reflexivity.
Qed.

Local Lemma attached_root_after_kernel points call w s event local :
  attached_root call w s -> pending_sleeps local = pending_sleeps (runtime s) ->
  attached_root call (timed_process_host local) (project_kernel (linux points) s event local).
Proof.
  intros Phase Queue. pose proof (attached_kernel_host points call w s event local Phase) as Runtime.
  destruct Phase as [Host Launch Idle Attached Closed]. constructor.
  - unfold host_of. now rewrite Runtime.
  - exact Launch.
  - now rewrite Runtime, Queue.
  - exact Attached.
  - exact Closed.
Qed.

Local Lemma root_kernel_production_step points program call w s action next :
  ProgramLink.linked = Some program -> attached_root call w s ->
  schedule linux_step (globalenv program) w (root_pid call) action next ->
  production_step program (linux points) s (ProductionExecution.KernelEvent (ProcessAction (root_pid call) action))
    (project_kernel (linux points) s (ProcessAction (root_pid call) action)
      (timed_host next (monotonic_now (runtime s)) (pending_sleeps (runtime s)))).
Proof.
  intros Linked Phase Move. apply ProductionKernel. rewrite (attached_runtime _ _ _ Phase).
  replace (runtime s) with (timed_host w (monotonic_now (runtime s)) (pending_sleeps (runtime s))).
  - apply ScheduleOrdinary.
    + rewrite (attached_idle _ _ _ Phase). apply PTree.gempty.
    + exists program. now split.
  - symmetry. rewrite <- (attached_host _ _ _ Phase). unfold host_of.
    generalize (runtime s). intros []; reflexivity.
Qed.

Local Lemma attached_root_step points program call w s ep st event after :
  ProgramLink.linked = Some program -> attached_root call w s -> root_alone call ep st w ->
  kernel_control st -> production_step program (linux points) s event after ->
  (exists future, event = ProductionExecution.KernelEvent Tick /\ after = at_clock s future) \/
  (exists kind local, event = ProductionExecution.KernelEvent (ProcessAction (root_pid call) kind) /\
    schedule linux_step (globalenv program) w (root_pid call) kind local /\
    after = project_kernel (linux points) s (ProcessAction (root_pid call) kind)
      (timed_host local (monotonic_now (runtime s)) (pending_sleeps (runtime s)))).
Proof.
  intros Linked Phase Alone Control Step.
  pose proof (attached_host _ _ _ Phase) as Host.
  pose proof (attached_idle _ _ _ Phase) as Idle.
  assert (Present : forall pid p, current_process s pid = Some p ->
    pid = root_pid call /\ p = process None ep (Running st)).
  { unfold current_process. rewrite Host. intros pid p. exact (only_running_root call ep st w pid p Alone). }
  unfold current_process in Present.
  inversion Step as [before timed local Timed | before out local output result Open Write |
    before result who reply pr ef args ret cc operands cont memory Found Live Free Clock External |
    before who pr state Pending Other Found Parent Live]; subst before.
  - rewrite (attached_runtime _ _ _ Phase) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [before now requests future Advances | before now requests kind pid next Free Move |
      before now requests pid p source synced req Free Found Live Imported Enter |
      before now requests pid p source synced req wake next view Ticket Found Live Imported Wake Exported].
    all: assert (before = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
    + left. exists future. split; [reflexivity|].
      unfold project_kernel, merge_runtime, at_clock. rewrite (attached_view _ _ _ Phase).
      cbn [kernel_acquisitions timed_process_host monotonic_now pending_sleeps]. rewrite app_nil_r.
      replace requests with (pending_sleeps (runtime s)) by now rewrite <- Runtime.
      replace (host_mapping (host_of s) (mapping (host_of s))) with (host_of s) by now destruct (host_of s).
      reflexivity.
    + destruct Move as (linked & Link & Move). assert (linked = program) as -> by congruence.
      assert (pid = root_pid call) as ->.
      { inversion Move; subst. match goal with At : PTree.get pid (processes (host_of s)) = Some _ |- _ =>
          exact (proj1 (Present _ _ At))
        end. }
      right. exists kind, next. split; [reflexivity|]. split; [now rewrite <- Host|].
      rewrite <- Runtime. reflexivity.
    + destruct (Present _ _ Found) as (-> & ->). cbn [life] in Live. injection Live as <-.
      rewrite <- (kernel_control_with_mem _ synced) in Control. destruct Enter. reject_kernel_control Control.
    + rewrite <- Runtime in Idle. cbn in Idle. rewrite Idle, PTree.gempty in Ticket. discriminate Ticket.
  - rewrite (attached_runtime _ _ _ Phase) in Write.
    inversion Write as [|before now requests file p source synced result' next bytes view
      Free Found Live Import Reply Export].
    assert (before = host_of s) as ->.
    { unfold host_of. match goal with Eq : _ = runtime s |- _ =>
        now rewrite <- Eq
      | Eq : runtime s = _ |- _ => now rewrite Eq
      end. }
    destruct (Present _ _ Found) as (_ & ->). cbn [life] in Live. injection Live as <-.
    rewrite <- (kernel_control_with_mem _ synced) in Control. destruct Reply. reject_kernel_control Control.
  - exfalso. eapply linux_external_excludes_kernel_control; [|exact External].
    intros p source At Life. destruct (Present _ _ At) as (_ & ->). cbn [life] in Life. now injection Life as <-.
  - destruct (Present _ _ Found) as (-> & _). now rewrite (attached_launch _ _ _ Phase) in Other.
Qed.

Definition attached_resources before after := active_output after = active_output before /\
  ProductionSingleRoot.single_root_resources before after.

Local Lemma attached_trans a b c : attached_resources a b -> attached_resources b c -> attached_resources a c.
Proof.
  intros [First L] [Second R]. split; [congruence|].
  exact (ProductionSingleRoot.single_root_resources_trans _ _ _ L R).
Qed.

(* Actual intermediate actions, including arbitrarily many clock advances. *)
Definition root_moves call run lo hi := forall i, (lo <= i < hi)%nat ->
  action_at run i = Some (ProductionExecution.KernelEvent Tick) \/
  action_at run i = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) CStep)).

Theorem fair_attached_root_kernel_step points program call run w ep st action candidate n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  attached_root call w (at_state run n) -> root_alone call ep st w ->
  schedule linux_step (globalenv program) w (root_pid call) action candidate ->
  exists j kind local, (n <= j)%nat /\
    attached_root call w (at_state run j) /\
    attached_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ProductionExecution.KernelEvent (ProcessAction (root_pid call) kind)) /\
    schedule linux_step (globalenv program) w (root_pid call) kind local /\
    at_state run (S j) = project_kernel (linux points) (at_state run j) (ProcessAction (root_pid call) kind)
      (timed_host local (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))) /\
    attached_root call local (at_state run (S j)) /\ root_moves call run n j.
Proof.
  intros Linked Exec Fair Root Alone Candidate.
  assert (Control : kernel_control st).
  { inversion Candidate as [before changed who p source synced op lifetime view Found Live Import Reduced Export]; subst.
    destruct (only_running_root _ _ _ _ _ _ Alone Found) as (_ & ->).
    cbn [life] in Live. injection Live as <-.
    rewrite <- (kernel_control_with_mem _ synced). eapply has_kernel_control; exact Reduced. }
  set (phase := fun s => attached_root call w s /\
    attached_resources (at_state run n) s).
  assert (Initial : phase (at_state run n)).
  { split; [exact Root|]. unfold attached_resources, ProductionSingleRoot.single_root_resources. repeat split. }
  assert (Enabled : forall s, phase s -> ~ returned call s /\ pid_enabled program (linux points) (root_pid call) s).
  { intros s [Here Frame]. split.
    - intros (status & p & memory & Found & _ & Live).
      unfold current_process in Found. rewrite (attached_host _ _ _ Here) in Found.
      destruct (only_running_root _ _ _ _ _ _ Alone Found) as (_ & ->).
      cbn [life] in Live. injection Live as ->.
      inversion Candidate as [before changed who p source synced op lifetime view At Running Import Reduced Export]; subst.
      destruct (only_running_root _ _ _ _ _ _ Alone At) as (_ & ->). cbn [life] in Running.
      injection Running as <-. cbn [with_mem] in Reduced. inversion Reduced; subst.
      match goal with Local : linux_step _ (Returnstate _ Kstop _) _ |- _ =>
        inversion Local; subst;
        match goal with Ordinary : ClightLocal.ordinary_step _ (Returnstate _ Kstop _) _ |- _ =>
          inversion Ordinary
        end
      end.
    - exists (ProductionExecution.KernelEvent (ProcessAction (root_pid call) action)).
      eexists. split; [reflexivity|]. exact (root_kernel_production_step _ _ _ _ _ _ _ Linked Here Candidate). }
  assert (Stutter : forall s event next, phase s -> production_step program (linux points) s event next ->
    event_process event <> Some (root_pid call) -> phase next).
  { intros s event next [Here Frame] Step Other.
    destruct (attached_root_step points program call w s ep st event next Linked Here Alone Control Step)
      as [(future & -> & ->) | (kind & local & -> & _)]; [|contradiction Other; reflexivity].
    split; [now destruct Here; constructor|exact Frame]. }
  apply NNPP. intro Deny.
  assert (Always : forall j, (n <= j)%nat -> phase (at_state run j) /\ root_moves call run n j).
  { intros j Later. induction Later as [|j Later [[Here Frame] Moves]].
    - split; [exact Initial|intros i Time; lia].
    - pose proof (proj2 Exec j) as Step. destruct (action_at run j) as [event|] eqn:Action.
      2: { destruct (Enabled _ (conj Here Frame)) as [NotDone (ev & after & _ & Actual)].
           destruct (proj2 Step) as [Done|Stuck]; [contradiction|exfalso; exact (Stuck _ _ Actual)]. }
      destruct (attached_root_step points program call w (at_state run j) ep st event (at_state run (S j))
        Linked Here Alone Control (proj2 Step)) as [(future & -> & Next) | (kind & local & -> & Move & Project)].
      + split; [eapply Stutter; [exact (conj Here Frame)|exact (proj2 Step)|discriminate]|].
        intros i Time. destruct (Nat.eq_dec i j) as [->|Ne]; [left; exact Action|apply Moves; lia].
      + exfalso. apply Deny. exists j, kind, local.
        refine (conj Later (conj Here (conj Frame (conj Action (conj Move (conj Project (conj _ Moves))))))).
        rewrite Project. exact (attached_root_after_kernel points call w (at_state run j) (ProcessAction (root_pid call) kind)
          (timed_host local (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))) Here eq_refl). }
  destruct (ProductionProgress.fair_phase_selects_process _ _ _ _ _ _ phase Exec Fair Initial Enabled Stutter)
    as (j & event & Later & (Here & Frame) & Action & Selected & Step).
  destruct (attached_root_step points program call w (at_state run j) ep st event (at_state run (S j))
    Linked Here Alone Control Step) as [(future & -> & _) | (kind & local & -> & Move & Project)]; [discriminate Selected|].
  apply Deny. exists j, kind, local. refine (conj Later (conj Here (conj Frame (conj Action (conj Move (conj Project (conj _ (proj2 (Always j Later))))))))).
  rewrite Project. exact (attached_root_after_kernel points call w (at_state run j) (ProcessAction (root_pid call) kind)
    (timed_host local (monotonic_now (runtime (at_state run j))) (pending_sleeps (runtime (at_state run j)))) Here eq_refl).
Qed.

Local Lemma cstep_reduction_forces_reply ge w pid p st next chosen event lifetime actual :
  reduce linux_step ge pid p w st CStep next chosen ->
  reduce linux_step ge pid p w st event lifetime actual ->
  event = CStep /\ lifetime = next /\ actual = chosen.
Proof.
  intros Candidate Taken.
  inversion Candidate; subst.
  - eapply ProcessLinuxFile.linux_enabled_reduction_forced; eassumption.
  - inversion Taken; subst.
    all: try solve [match goal with Local : linux_step _ _ _ |- _ =>
        destruct (ProcessLinuxFile.linux_enabled_reduction_forced _ _ _ _ _ _ _ _ _ Local Candidate)
          as (_ & Same & _); now symmetry in Same
      end].
    repeat match goal with
      | A : classify_fun ?ty = fun_case_f ?fixed ?ret ?cc,
        B : classify_fun ?ty = fun_case_f ?fixed' ?ret' ?cc' |- _ =>
          first [constr_eq fixed fixed'; constr_eq ret ret'; constr_eq cc cc'; fail 1 | idtac];
          let Same := fresh "FunctionType" in
          assert (Same : fun_case_f fixed ret cc = fun_case_f fixed' ret' cc') by congruence;
          clear B; inversion Same; clear Same; subst
      | A : eval_expr ?ge ?le ?te ?mem ?expr ?value,
        B : eval_expr ?ge ?le ?te ?mem ?expr ?value' |- _ =>
          first [constr_eq value value'; fail 1 | idtac];
          let Same := fresh "Target" in pose proof (eval_expr_fun A B) as Same; clear B; subst
      | A : eval_exprlist ?ge ?le ?te ?mem ?exprs ?types ?values,
        B : eval_exprlist ?ge ?le ?te ?mem ?exprs ?types ?values' |- _ =>
          first [constr_eq values values'; fail 1 | idtac];
          let Same := fresh "Arguments" in pose proof (eval_exprlist_fun A B) as Same; clear B; subst
      | A : Genv.find_funct ?ge ?ptr = Some ?f, B : Genv.find_funct ?ge ?ptr = Some ?f' |- _ =>
          first [constr_eq f f'; fail 1 | idtac];
          let Same := fresh "Function" in assert (Same : f = f') by congruence; clear B; inversion Same; clear Same; subst
    end.
    repeat split.
  - inversion Taken; subst; try solve [exfalso; assumption]; repeat split; try congruence.
  - inversion Taken; subst; try solve [exfalso; assumption]; repeat split; try congruence.
  - inversion Taken; subst; try solve [exfalso; assumption]; repeat split; try congruence.
  - inversion Taken; subst; try solve [exfalso; assumption]; repeat split; try congruence.
Qed.

Local Lemma cstep_schedule_forces_reply ge w pid chosen event actual :
  schedule linux_step ge w pid CStep chosen ->
  schedule linux_step ge w pid event actual ->
  event = CStep /\ actual = chosen.
Proof.
  intros Candidate Taken.
  inversion Candidate as [before changed who p st synced op lifetime view Found Live Import Reduced Export]; subst.
  inversion Taken as [before changed' who p' st' synced' op lifetime' view' Found' Live' Import' Reduced' Export']; subst.
  assert (p' = p) as -> by congruence. assert (st' = st) as -> by congruence.
  assert (synced' = synced) as -> by congruence.
  destruct (cstep_reduction_forces_reply _ _ _ _ _ _ _ _ _ _ Reduced Reduced') as (-> & -> & ->).
  assert (view' = view) as -> by congruence. now split.
Qed.

Local Lemma cstep_preserves_root_process ge call ep st w next :
  root_alone call ep st w -> schedule linux_step ge w (root_pid call) CStep next ->
  exists st', root_alone call ep st' next.
Proof.
  intros Alone Candidate.
  inversion Candidate as [before changed who p source synced op lifetime view Found Live Import Reduced Export]; subst.
  destruct (only_running_root _ _ _ _ _ _ Alone Found) as (_ & ->).
  inversion Reduced; subst;
    eexists; unfold root_alone in *; cbn [update_life replace_processes processes parent_pid errno_cell];
    rewrite Alone, PTree.set2; reflexivity.
Qed.

Theorem fair_attached_root_follows_c_steps points program call run ep st w target n :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  fairly_scheduled program (linux points) call run ->
  MainMmap.linux_c_steps (globalenv program) (root_pid call) w target ->
  attached_root call w (at_state run n) -> root_alone call ep st w ->
  exists j st', (n <= j)%nat /\ attached_root call target (at_state run j) /\ root_alone call ep st' target /\
    attached_resources (at_state run n) (at_state run j) /\ root_moves call run n j.
Proof.
  intros Linked Exec Fair Path. revert n st.
  induction Path as [w | w next target Candidate Rest IH]; intros n st Attached Alone.
  - exists n, st. split; [lia|]. split; [exact Attached|]. split; [exact Alone|].
    split; [|intros i Time; lia]. unfold attached_resources, ProductionSingleRoot.single_root_resources. repeat split.
  - destruct (fair_attached_root_kernel_step points program call run w ep st CStep next n Linked Exec Fair Attached Alone Candidate)
      as (j & action & local & Later & Here & Frame & Event & Actual & Project & NewAttached & Ticks).
    destruct (cstep_schedule_forces_reply _ _ _ _ _ _ Candidate Actual) as (-> & ->).
    destruct (cstep_preserves_root_process _ _ _ _ _ _ Alone Candidate) as (source & Source).
    destruct (IH (S j) source NewAttached Source) as (finish & final & End & AtFinish & Final & Kept & Moves).
    exists finish, final. split; [lia|]. refine (conj AtFinish (conj Final _)).
    split.
    2: { intros i Time. destruct (lt_eq_lt_dec i j) as [[Lt| ->]|Gt].
         - apply Ticks; lia.
         - right; exact Event.
         - apply Moves; lia. }
    eapply attached_trans; [exact Frame|].
    eapply attached_trans; [|exact Kept].
    rewrite Project. split; [reflexivity|]. unfold ProductionSingleRoot.single_root_resources, project_kernel, merge_runtime.
    cbn [disk_input disk_output libc acquired_resources output_handle sigchld_configured kernel_acquisitions].
    rewrite app_nil_r, (attached_view _ _ _ Here).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. rewrite (attached_host _ _ _ Here).
    inversion Candidate; subst; match goal with Reduction : reduce _ _ _ _ _ _ CStep _ _ |- _ =>
      inversion Reduction; now split
    end.
Qed.

Theorem file_c_steps_are_host_c_steps program pid before after :
  ProgramLink.linked = Some program -> ProcessLinuxFile.linux_file_c_steps pid before after ->
  MainMmap.linux_c_steps (globalenv program) pid
    (timed_process_host (ProcessWritev.file_timed_host before)) (timed_process_host (ProcessWritev.file_timed_host after)).
Proof.
  intros Linked Steps. induction Steps as [w | w next after Step Rest IH]; [constructor|].
  eapply rt1n_trans; [|exact IH].
  inversion Step; subst.
  match goal with Timed : timed_step _ _ (ProcessAction _ CStep) _ |- _ => inversion Timed; subst end.
  match goal with Fragment : production_fragment_step _ _ _ CStep _ |- _ =>
    destruct Fragment as (linked & Link & Move);
    assert (linked = program) as -> by congruence; exact Move
  end.
Qed.

Theorem stock_c_steps_are_linux_c_steps ge pid w after :
  ProcessSequential.scheduled_c_steps ge pid w after -> MainMmap.linux_c_steps ge pid w after.
Proof.
  induction 1 as [w | w next after Step Rest IH]; [constructor|].
  eapply rt1n_trans with (y := next).
  - exact (MmapGuard.stock_schedule_is_linux_schedule _ _ _ _ _ Step).
  - exact IH.
Qed.

Lemma root_alone_at call ep w observed target :
  root_alone call ep observed w ->
  PTree.get (root_pid call) (processes w) = Some (process None ep (Running target)) ->
  root_alone call ep target w.
Proof.
  intros Alone Present. unfold root_alone in Alone. rewrite Alone, PTree.gss in Present.
  now injection Present as <-.
Qed.

Theorem linux_external_schedule_is_stock ge w pid p ef types ret cc args k m event after :
  PTree.get pid (processes w) = Some p ->
  life p = Running (Callstate (External ef types ret cc) args k m) ->
  schedule linux_step ge w pid event after -> schedule clight_internal_step ge w pid event after.
Proof.
  intros Present Live Move.
  inversion Move as [before changed who pr source synced op lifetime region Found RunningAt Import Reduced Export]; subst.
  assert (pr = p) as -> by congruence.
  assert (source = Callstate (External ef types ret cc) args k m) as -> by congruence.
  eapply Scheduled; [exact Present | exact Live | exact Import | | exact Export].
  cbn [with_mem] in Reduced |- *.
  inversion Reduced; subst; cbn [local_c_state ClightLocal.local_c_state] in *;
    try contradiction; econstructor; eassumption.
Qed.

