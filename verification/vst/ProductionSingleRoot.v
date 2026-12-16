From Coq Require Import Arith List PArith Relation_Operators Lia Classical_Prop Strings.String.
From compcert Require Import Clight Cop Maps Memory Values.
From VST.veric Require Import Clight_lemmas.
From SemFlow Require Import ProcessCore ProcessSleep ProductionExecution.
From SemFlow Require ClightLocal ClightStackInit ClightStepDeterminism ConfigOwned MmapGuard Observation
  ProcessLinuxFile ProcessSequential ProcessWritev ProgramLink.

Definition file_handle_count (ledger : list Observation.Resource) :=
  List.length (filter (fun r => match Observation.resource_kind r with
    | Observation.FileHandle => true | _ => false end) ledger).

Lemma file_handle_count_app left right :
  file_handle_count (left ++ right) = (file_handle_count left + file_handle_count right)%nat.
Proof. unfold file_handle_count. now rewrite filter_app, length_app. Qed.

Record input_phase_ledger (ledger : list Observation.Resource) : Prop := {
  input_phase_no_ipc : forall r, In r ledger -> ~ Observation.is_child_or_ipc r;
  input_phase_file_bound : (file_handle_count ledger <= 1)%nat
}.

Lemma input_phase_empty_ledger : input_phase_ledger nil.
Proof. split; [intros r [] | cbn; lia]. Qed.

Lemma input_phase_ledger_append ledger added :
  input_phase_ledger ledger ->
  (forall r, In r added -> ~ Observation.is_child_or_ipc r) ->
  (file_handle_count ledger + file_handle_count added <= 1)%nat ->
  input_phase_ledger (ledger ++ added).
Proof.
  intros [Old Bound] New Files. split.
  - intros r Member. apply in_app_or in Member as [Member | Member]; auto.
  - now rewrite file_handle_count_app.
Qed.

Lemma input_phase_ledger_add_heap ledger ids :
  input_phase_ledger ledger -> input_phase_ledger (ledger ++ map (fun a =>
    Observation.resource Observation.HeapAllocation (Pos.to_nat (ConfigOwned.id_block a))) ids).
Proof.
  intro Ledger. apply input_phase_ledger_append; [exact Ledger | |].
  - intros r Member. apply in_map_iff in Member as (a & <- & _).
    intros [Bad | [Bad | Bad]]; discriminate Bad.
  - assert (Files : file_handle_count (map (fun a =>
      Observation.resource Observation.HeapAllocation (Pos.to_nat (ConfigOwned.id_block a))) ids) = O).
    { induction ids as [|id rest IH]; [reflexivity|exact IH]. }
    rewrite Files, Nat.add_0_r. exact (input_phase_file_bound _ Ledger).
Qed.

(* The scheduler transports the ledger unchanged across clock and local
   steps. The input-only bound is supplied by the caller during parsing. *)
Record single_root_at (detached : bool) (ledger_ok : list Observation.Resource -> Prop)
    (writer : option ProcessWritev.OutputFile) call ep st s : Prop := {
  root_invocation : launch s = call;
  root_processes : processes (host_of s) = PTree.set (root_pid call)
    (process None ep (Running st)) (PTree.empty _);
  root_no_mapping : mapping (host_of s) = None;
  root_no_timer : pending_sleeps (runtime s) = PTree.empty _;
  root_active_output : active_output s = writer;
  root_not_detached : root_mapping_detached s = detached;
  root_input_ledger : ledger_ok (acquired_resources s)
}.

Arguments root_invocation {detached ledger_ok writer} _ _ _ _ _.
Arguments root_processes {detached ledger_ok writer} _ _ _ _ _.
Arguments root_no_mapping {detached ledger_ok writer} _ _ _ _ _.
Arguments root_no_timer {detached ledger_ok writer} _ _ _ _ _.
Arguments root_active_output {detached ledger_ok writer} _ _ _ _ _.
Arguments root_not_detached {detached ledger_ok writer} _ _ _ _ _.
Arguments root_input_ledger {detached ledger_ok writer} _ _ _ _ _.

Notation single_root_with_writer := (single_root_at false).
Notation root_no_output := root_active_output.
Notation single_root_with := (fun ledger => single_root_with_writer ledger None).
Notation single_root := (single_root_with_writer input_phase_ledger None).

Definition no_writev_request st :=
  match st with
  | Callstate (Ctypes.External (AST.EF_external name _) _ _ _) _ _ _ => name <> "writev"%string
  | _ => True
  end.

Local Lemma local_source_excludes_writev st : local_c_state st -> no_writev_request st.
Proof. destruct st as [|[|ef]|]; try exact (fun _ => I). destruct ef; contradiction. Qed.

Local Lemma writev_request_with_mem st m : no_writev_request (with_mem st m) = no_writev_request st.
Proof. destruct st; reflexivity. Qed.

Local Lemma regular_file_call_is_writev pr fd bytes st result next out :
  ProcessWritev.regular_file_writev pr fd bytes st result next out -> ~ no_writev_request st.
Proof. destruct 1. intro NoWritev. exact (NoWritev eq_refl). Qed.

(* Once the backing is absent, merging a local step without a new
   mapping is independent of whether the root previously unmapped. *)
Lemma merge_without_mapping s actor next :
  mapping (host_of s) = None -> mapping (timed_process_host next) = None ->
  merge_runtime s actor next = next.
Proof.
  intros Before After. unfold merge_runtime, retain_child_mapping. rewrite Before, After.
  destruct next as [[ps view sem adj] now sleeps]. cbn in After. subst.
  destruct (root_mapping_detached s), (uses_shared_view s actor); try reflexivity; match goal with |- context [has_running_child ?c ?w] => destruct (has_running_child c w); reflexivity end.
Qed.

Section SingleRootSchedule.
Context {detached : bool} {ledger_ok : list Observation.Resource -> Prop}.

Section WithOutputWriter.
Context {writer : option ProcessWritev.OutputFile}.

Local Lemma single_root_current call ep st s pid p :
  single_root_at detached ledger_ok writer call ep st s -> current_process s pid = Some p ->
  pid = root_pid call /\ p = process None ep (Running st).
Proof.
  intros Root Found. unfold current_process in Found. rewrite (root_processes _ _ _ _ Root) in Found.
  destruct (Pos.eq_dec pid (root_pid call)) as [-> | Other].
  - rewrite PTree.gss in Found. injection Found as <-. now split.
  - rewrite PTree.gso, PTree.gempty in Found; [discriminate | exact Other].
Qed.

Local Lemma single_root_runtime call ep st s :
  single_root_at detached ledger_ok writer call ep st s -> forall actor, runtime_for s actor = runtime s.
Proof.
  intros Root actor. unfold runtime_for. destruct (uses_shared_view s actor); [reflexivity|].
  pose proof (root_no_mapping _ _ _ _ Root) as Map. unfold host_of in *.
  destruct (runtime s) as [[ps view sem adj] now sleeps]. cbn in Map. subst. reflexivity.
Qed.

Lemma single_root_excludes_writev call ep st s out result after :
  single_root_at detached ledger_ok writer call ep st s -> no_writev_request st ->
  ~ ProcessLinuxFile.linux_file_step (ProcessWritev.file_host (runtime_for s (Some (ProcessWritev.file_owner out))) out)
    (ProcessWritev.FileWritev result) after.
Proof.
  intros Root NoWritev Scheduled. rewrite (single_root_runtime _ _ _ _ Root) in Scheduled.
  destruct (runtime s) as [w now sleeps] eqn:Runtime.
  inversion Scheduled as [|w' now' sleeps' out' p original synced reply next bytes region Idle Found Live Import Call Export]; subst.
  assert (Host : w = host_of s) by (unfold host_of; now rewrite Runtime).
  rewrite Host in Found. destruct (single_root_current _ _ _ _ _ _ Root Found) as [_ ->].
  cbn [life] in Live. injection Live as <-.
  exact (regular_file_call_is_writev _ _ _ _ _ _ _ Call (eq_ind_r (fun P => P) NoWritev (writev_request_with_mem st synced))).
Qed.

Local Lemma single_root_no_sleep call ep st s :
  single_root_at detached ledger_ok writer call ep st s -> forall pid, PTree.get pid (pending_sleeps (runtime s)) = None.
Proof. intros Root pid. rewrite (root_no_timer _ _ _ _ Root). apply PTree.gempty. Qed.

Local Lemma same_state_mem st : with_mem st (state_mem st) = st.
Proof. now destruct st. Qed.

Local Definition root_state ep st := process None ep (Running st).
Local Definition root_next call ep st next s :=
  ProcessSequential.install_view (host_of s) (root_pid call) (root_state ep st) (next, None).

Local Lemma single_root_cstep_enabled program ext call ep st next s :
  ProgramLink.linked = Some program -> single_root_at detached ledger_ok writer call ep st s ->
  reduce MmapGuard.linux_step (globalenv program) (root_pid call) (root_state ep st) (host_of s)
    st CStep (Running next) (host_of s) -> pid_enabled program ext (root_pid call) s.
Proof.
  intros Linked Root Reduce.
  set (pid := root_pid call).
  assert (Found : current_process s pid = Some (root_state ep st)).
  { unfold current_process, pid. rewrite (root_processes _ _ _ _ Root). apply PTree.gss. }
  assert (Scheduled : production_fragment_step MmapGuard.linux_step (host_of s) pid CStep (root_next call ep st next s)).
  { exists program. split; [exact Linked|]. unfold root_next, ProcessSequential.install_view. cbn [fst snd].
    eapply Scheduled with (w' := host_of s) (original := st) (synchronized := state_mem st);
      try (exact Found || reflexivity).
    - now rewrite (root_no_mapping _ _ _ _ Root).
    - now rewrite same_state_mem.
    - cbn [reconcile]. now rewrite (root_no_mapping _ _ _ _ Root). }
  set (local := timed_host (root_next call ep st next s) (monotonic_now (runtime s)) (pending_sleeps (runtime s))).
  assert (Move : timed_step MmapGuard.linux_step (runtime_for s (Some pid)) (ProcessAction pid CStep) local).
  { rewrite (single_root_runtime _ _ _ _ Root). pose proof (single_root_no_sleep _ _ _ _ Root pid) as Sleep.
    unfold local, host_of in Scheduled |- *. destruct (runtime s). now apply ScheduleOrdinary. }
  exists (ProductionExecution.KernelEvent (ProcessAction pid CStep)), (project_kernel ext s (ProcessAction pid CStep) local).
  split; [reflexivity | now apply ProductionKernel].
Qed.

Theorem single_root_local_enabled program ext call ep st next s :
  ProgramLink.linked = Some program -> single_root_at detached ledger_ok writer call ep st s ->
  ClightLocal.ordinary_step (globalenv program) st next -> pid_enabled program ext (root_pid call) s.
Proof.
  intros Linked Root Local. eapply single_root_cstep_enabled; [exact Linked | exact Root |].
  apply ReduceC; [eapply ClightLocal.ordinary_step_has_local_source | apply MmapGuard.LinuxOrdinary]; exact Local.
Qed.

Definition single_root_resources before after :=
  disk_input after = disk_input before /\ disk_output after = disk_output before /\
  libc after = libc before /\ acquired_resources after = acquired_resources before /\
  output_handle after = output_handle before /\ sigchld_configured after = sigchld_configured before /\
  semaphore_set (host_of after) = semaphore_set (host_of before) /\
  adjustments (host_of after) = adjustments (host_of before).

Lemma single_root_resources_trans a b c :
  single_root_resources a b -> single_root_resources b c -> single_root_resources a c.
Proof. intros (In & Out & Libc & Acq & Handle & Sig & Sem & Adj) (In' & Out' & Libc' & Acq' & Handle' & Sig' & Sem' & Adj'). repeat split; congruence. Qed.

(* Before the first external request, interleaving with the clock is the
   only scheduling nondeterminism of a single root process. *)
Local Lemma single_root_cstep_schedule program ext call ep st next s event s' :
  ProgramLink.linked = Some program -> single_root_at detached ledger_ok writer call ep st s -> no_writev_request st ->
  (forall action life w',
    reduce MmapGuard.linux_step (globalenv program) (root_pid call) (root_state ep st) (host_of s)
      st action life w' -> action = CStep /\ life = Running next /\ w' = host_of s) ->
  (forall time req, ~ enter_sleep time st req) ->
  (forall ef args ret cc operands k m reply, st = Callstate (Ctypes.External ef args ret cc) operands k m ->
    ~ external_call ext program (root_pid call) reply s s') ->
  production_step program ext s event s' ->
  single_root_resources s s' /\
  ((event = ProductionExecution.KernelEvent Tick /\ single_root_at detached ledger_ok writer call ep st s') \/
   (event = ProductionExecution.KernelEvent (ProcessAction (root_pid call) CStep) /\ single_root_at detached ledger_ok writer call ep next s')).
Proof.
  intros Linked Root NoWritev Only NoSleep NoExternal Step.
  pose proof (root_processes _ _ _ _ Root) as Processes.
  pose proof (root_no_mapping _ _ _ _ Root) as NoView.
  pose proof (root_no_timer _ _ _ _ Root) as NoTimer.
  pose proof (root_not_detached _ _ _ _ Root) as Attached.
  inversion Step as [before action local Timed | before output local output' result Open Io |
    before after who reply pr ef args ret cc operands k mem Found Life Idle Clock Call |
    before who pr state Queued Other Found Parent Life]; subst before.
  - rewrite (single_root_runtime _ _ _ _ Root) in Timed.
    remember (runtime s) as initial_time eqn:Runtime in Timed.
    destruct Timed as [w time requests future Advances | w time requests op who updated Idle Scheduled |
       w time requests who pr original imported req Idle Found Life Imported Begin |
       w time requests who pr original imported req wake next_state region Sleeping Found Life Imported Wake Exported].
    + subst event s'. assert (w = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
      unfold project_kernel. cbn [disk_input disk_output libc acquired_resources kernel_acquisitions output_handle sigchld_configured].
      rewrite app_nil_r. split; [unfold single_root_resources, merge_runtime; repeat split|]. left. split; [reflexivity|].
      rewrite merge_without_mapping by assumption. rewrite Attached. constructor.
      * exact (root_invocation _ _ _ _ Root).
      * exact Processes.
      * exact NoView.
      * rewrite <- Runtime in NoTimer. exact NoTimer.
      * exact (root_no_output _ _ _ _ Root).
      * reflexivity.
      * exact (root_input_ledger _ _ _ _ Root).
    + destruct Scheduled as [linked [LinkedAlso Scheduled]]. assert (linked = program) as -> by congruence.
      assert (w = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
      inversion Scheduled as [start effects actor pr original synchronized kind next_life view Found Life Imported Reduced Export];
        subst start actor kind updated.
      destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> ->].
      cbn [life root_state] in Life. injection Life as <-.
      rewrite NoView in Imported. injection Imported as <-. rewrite same_state_mem in Reduced.
      destruct (Only _ _ _ Reduced) as (Event & Live & Effects). subst op next_life effects.
      cbn [reconcile] in Export. rewrite NoView in Export. injection Export as <-.
      subst event s'.
      unfold project_kernel. cbn [disk_input disk_output libc acquired_resources kernel_acquisitions output_handle sigchld_configured].
      rewrite app_nil_r. split; [unfold single_root_resources, merge_runtime; repeat split|]. right. split; [reflexivity|].
      rewrite merge_without_mapping by (exact NoView || reflexivity). rewrite Attached. constructor.
      * exact (root_invocation _ _ _ _ Root).
      * cbn [host_of runtime timed_process_host host_mapping ProcessSequential.install_view fst snd update_life
           replace_processes processes root_state parent_pid errno_cell]. now rewrite Processes, PTree.set2.
      * reflexivity.
      * rewrite <- Runtime in NoTimer. exact NoTimer.
      * exact (root_no_output _ _ _ _ Root).
      * reflexivity.
      * exact (root_input_ledger _ _ _ _ Root).
    + assert (w = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
      destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> ->]. cbn [life] in Life. injection Life as <-.
      rewrite NoView in Imported. injection Imported as <-. rewrite same_state_mem in Begin.
      exact (False_rect _ (NoSleep _ _ Begin)).
    + rewrite <- Runtime in NoTimer. cbn in NoTimer. rewrite NoTimer, PTree.gempty in Sleeping. discriminate.
  - exact (False_rect _ (single_root_excludes_writev _ _ _ _ _ _ _ Root NoWritev Io)).
  - destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> ->].
    injection Life as Live. exact (False_rect _ (NoExternal _ _ _ _ _ _ _ _ Live Call)).
  - destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> _].
    now rewrite (root_invocation _ _ _ _ Root) in Other.
Qed.

Theorem single_root_local_schedule program ext call ep st next s event s' :
  ProgramLink.linked = Some program -> single_root_at detached ledger_ok writer call ep st s ->
  ClightLocal.ordinary_step (globalenv program) st next ->
  production_step program ext s event s' ->
  single_root_resources s s' /\
  ((event = ProductionExecution.KernelEvent Tick /\ single_root_at detached ledger_ok writer call ep st s') \/
   (event = ProductionExecution.KernelEvent (ProcessAction (root_pid call) CStep) /\ single_root_at detached ledger_ok writer call ep next s')).
Proof.
  intros Linked Root Local Step. eapply single_root_cstep_schedule; [exact Linked | exact Root | | | | | exact Step].
  - apply local_source_excludes_writev. eapply ClightLocal.ordinary_step_has_local_source; exact Local.
  - intros action lifetime w' Reduced.
    exact (ProcessLinuxFile.linux_enabled_reduction_forced _ _ _ _ _ _ _ _ _
      (MmapGuard.LinuxOrdinary _ _ _ Local) Reduced).
  - intros time req Begin. pose proof (ClightLocal.ordinary_step_has_local_source _ _ _ Local) as OnlyLocal.
    inversion Begin; subst; exact OnlyLocal.
  - intros ef args ret cc operands k m reply -> _. exact (ClightLocal.ordinary_step_has_local_source _ _ _ Local).
Qed.

Local Lemma single_root_local_not_returned program call ep st next s :
  single_root_at detached ledger_ok writer call ep st s -> ClightLocal.ordinary_step (globalenv program) st next -> ~ returned call s.
Proof.
  intros Root Step [status [p [m [Found [_ Done]]]]].
  destruct (single_root_current _ _ _ _ _ _ Root Found) as [_ ->].
  cbn [life] in Done. injection Done as ->. inversion Step.
Qed.

Theorem single_root_local_safe program ext call ep st next s :
  ProgramLink.linked = Some program -> single_root_at detached ledger_ok writer call ep st s -> disk_input s = input_image call ->
  ClightLocal.ordinary_step (globalenv program) st next -> state_safe program ext call s.
Proof.
  intros Linked Root Image Local.
  pose proof (single_root_local_enabled _ ext _ _ _ _ _ Linked Root Local) as Enabled.
  split; [exact Image|]. split.
  - exists (root_state ep st), st. split; [|now split].
    unfold current_process. rewrite (root_processes _ _ _ _ Root). apply PTree.gss.
  - intros pid p t Found Life. destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> _].
    right. now left.
Qed.

Theorem fair_single_root_cstep program ext call run ep st next :
  execution program ext call run -> fairly_scheduled program ext call run ->
  (forall s, single_root_at detached ledger_ok writer call ep st s -> ~ returned call s) ->
  (forall s, single_root_at detached ledger_ok writer call ep st s -> pid_enabled program ext (root_pid call) s) ->
  (forall s event s', single_root_at detached ledger_ok writer call ep st s -> production_step program ext s event s' ->
    single_root_resources s s' /\
    ((event = ProductionExecution.KernelEvent Tick /\ single_root_at detached ledger_ok writer call ep st s') \/
    (event = ProductionExecution.KernelEvent (ProcessAction (root_pid call) CStep) /\ single_root_at detached ledger_ok writer call ep next s'))) ->
  forall n, single_root_at detached ledger_ok writer call ep st (at_state run n) ->
  exists j, (n < j)%nat /\ single_root_at detached ledger_ok writer call ep next (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros [_ Steps] Fairly NotReturned Enabled Classify n Root. apply NNPP. intro NoMove.
  assert (Always : forall j, (n <= j)%nat ->
      single_root_at detached ledger_ok writer call ep st (at_state run j) /\ single_root_resources (at_state run n) (at_state run j)).
  { intros j Range. induction Range as [|j Range IH].
    - split; [exact Root|repeat split].
    - destruct IH as [Here Frame]. specialize (Steps j) as Step.
      destruct (action_at run j) as [event|] eqn:Action.
      + destruct Step as [_ Step].
        destruct (Classify _ _ _ Here Step) as [Same Cases].
        pose proof (single_root_resources_trans _ _ _ Frame Same) as Extended.
        destruct Cases as [[_ Tick] | [_ Move]].
        * exact (conj Tick Extended).
        * exfalso. apply NoMove. exists (S j). split; [lia | now split].
      + destruct Step as [Same _]. rewrite Same. now split. }
  destruct (Fairly (root_pid call) n) as [[j [Later Returned]] | [j [event [Later [Action Selected]]]]].
  - intros j Later _. destruct (Always j Later) as [Here _].
    exact (Enabled _ Here).
  - destruct (Always j Later) as [Here _]. exact (NotReturned _ Here Returned).
  - destruct (Always j Later) as [Here Frame]. specialize (Steps j) as Step.
    rewrite Action in Step. destruct Step as [_ Step].
    destruct (Classify _ _ _ Here Step) as [Same [[-> _] | [_ Move]]].
    + discriminate Selected.
    + apply NoMove. exists (S j). split; [lia |]. split; [exact Move | eapply single_root_resources_trans; eassumption].
Qed.

Local Lemma fair_single_root_move program ext call run ep st next :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ClightLocal.ordinary_step (globalenv program) st next ->
  forall n, single_root_at detached ledger_ok writer call ep st (at_state run n) ->
  exists j, (n < j)%nat /\ single_root_at detached ledger_ok writer call ep next (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly Local.
  eapply fair_single_root_cstep; [exact Exec | exact Fairly | | |].
  - intros s Root. eapply single_root_local_not_returned; eassumption.
  - intros s Root. eapply single_root_local_enabled; eassumption.
  - intros s event s' Root Step. eapply single_root_local_schedule; eassumption.
Qed.

Theorem fair_single_root_follows_ordinary_steps program ext call run ep st final :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  ClightStackInit.ordinary_steps (globalenv program) st final ->
  forall n, single_root_at detached ledger_ok writer call ep st (at_state run n) ->
  exists j, (n <= j)%nat /\ single_root_at detached ledger_ok writer call ep final (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly Path.
  induction Path as [st | st mid final Move Rest IH]; intros n Root.
  - exists n. split; [lia|]. split; [exact Root|repeat split].
  - destruct (fair_single_root_move _ _ _ _ _ _ _ Linked Exec Fairly Move n Root) as (middle & Later & At & First).
    destruct (IH _ At) as (finish & End & Final & Second).
    exists finish. split; [lia|]. split; [exact Final | eapply single_root_resources_trans; eassumption].
Qed.

End WithOutputWriter.

(* The application supplies this boundary for external calls implemented by
   [external_call] rather than by the kernel/sleep scheduler. *)
Definition kernel_unsupported (ge : genv) st :=
  (forall pid p w action next w', ~ reduce MmapGuard.linux_step ge pid p w st action next w') /\
  (forall now req, ~ enter_sleep now st req).

Section ExternalWriter.
Context {writer : option ProcessWritev.OutputFile}.
Theorem single_root_external_schedule_writer program ext call ep ef args ret cc operands k m s event s' :
  ProgramLink.linked = Some program ->
  let request := Callstate (Ctypes.External ef args ret cc) operands k m in
  (writer = None \/ no_writev_request request) ->
  single_root_at detached ledger_ok writer call ep request s -> kernel_unsupported (globalenv program) request ->
  production_step program ext s event s' ->
  (event = ProductionExecution.KernelEvent Tick /\ single_root_at detached ledger_ok writer call ep request s' /\ single_root_resources s s') \/
  (exists reply, event = ExternalEvent (root_pid call) reply /\ external_call ext program (root_pid call) reply s s').
Proof.
  intros Linked request Exclude Root [NoKernel NoSleep] Step.
  pose proof (root_processes _ _ _ _ Root) as Processes.
  pose proof (root_no_mapping _ _ _ _ Root) as NoView.
  pose proof (root_no_timer _ _ _ _ Root) as NoTimer.
  pose proof (root_not_detached _ _ _ _ Root) as Attached.
  inversion Step as [before action local Timed | before output local output' result Open Io |
    before after who reply pr ef' args' ret' cc' operands' cont memory Found Life Idle Clock External |
    before who pr st Queued Other Found Parent Life]; subst before.
  - rewrite (single_root_runtime _ _ _ _ Root) in Timed.
    remember (runtime s) as runtime_before eqn:Runtime in Timed.
    destruct Timed as [w time requests future Advances | w time requests op who updated Idle Scheduled |
       w time requests who pr original imported req Idle Found Life Imported Begin |
       w time requests who pr original imported req wake next_state region Sleeping Found Life Imported Wake Exported].
    + subst event s'. assert (w = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
      left. split; [reflexivity|]. unfold project_kernel. rewrite merge_without_mapping by assumption. rewrite Attached.
      split.
      * constructor.
        -- exact (root_invocation _ _ _ _ Root).
        -- exact Processes.
        -- exact NoView.
        -- rewrite <- Runtime in NoTimer. exact NoTimer.
        -- exact (root_no_output _ _ _ _ Root).
        -- reflexivity.
        -- change (ledger_ok (acquired_resources s ++ nil)).
           rewrite app_nil_r. exact (root_input_ledger _ _ _ _ Root).
      * unfold single_root_resources. cbn [disk_input disk_output libc acquired_resources kernel_acquisitions].
        rewrite app_nil_r. repeat split.
    + destruct Scheduled as [linked [LinkedAlso Scheduled]]. assert (linked = program) as -> by congruence.
      assert (w = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
      inversion Scheduled as [start effects actor pr original synchronized kind next_life view Found Life Imported Reduced Export];
        subst start actor kind updated.
      destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> ->]. cbn [life] in Life. injection Life as <-.
      rewrite NoView in Imported. injection Imported as <-. rewrite same_state_mem in Reduced.
      exact (False_rect _ (NoKernel _ _ _ _ _ _ Reduced)).
    + assert (w = host_of s) as -> by (unfold host_of; now rewrite <- Runtime).
      destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> ->]. cbn [life] in Life. injection Life as <-.
      rewrite NoView in Imported. injection Imported as <-. rewrite same_state_mem in Begin.
      exact (False_rect _ (NoSleep _ _ Begin)).
    + rewrite <- Runtime in NoTimer. cbn in NoTimer. rewrite NoTimer, PTree.gempty in Sleeping. discriminate.
  - destruct Exclude as [-> | NoWritev].
    + rewrite (root_no_output _ _ _ _ Root) in Open. discriminate.
    + exact (False_rect _ (single_root_excludes_writev _ _ _ _ _ _ _ Root NoWritev Io)).
  - destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> _]. right. exists reply. exact (conj eq_refl External).
  - destruct (single_root_current _ _ _ _ _ _ Root Found) as [-> _].
    now rewrite (root_invocation _ _ _ _ Root) in Other.
Qed.

Theorem fair_single_root_external_reply_writer program ext call run ep ef args ret cc operands k m n
  (P : ProductionState -> Prop) :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  let request := Callstate (Ctypes.External ef args ret cc) operands k m in
  (writer = None \/ no_writev_request request) ->
  kernel_unsupported (globalenv program) request ->
  (forall s s', P s -> single_root_resources s s' -> P s') ->
  (forall s, single_root_at detached ledger_ok writer call ep request s -> P s -> pid_enabled program ext (root_pid call) s) ->
  single_root_at detached ledger_ok writer call ep request (at_state run n) -> P (at_state run n) ->
  exists j reply,
    (n <= j)%nat /\ single_root_at detached ledger_ok writer call ep request (at_state run j) /\ P (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    external_call ext program (root_pid call) reply (at_state run j) (at_state run (S j)).
Proof.
  intros Linked [_ Steps] Fairly request Exclude Kernel Preserve Enabled Root Phase. apply NNPP. intro NoReply.
  assert (Always : forall j, (n <= j)%nat ->
    single_root_at detached ledger_ok writer call ep request (at_state run j) /\ P (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j)).
  { intros j Range. induction Range as [|j Later IH].
    - split; [exact Root|]. split; [exact Phase|repeat split].
    - destruct IH as (Here & InPhase & Frame). pose proof (Steps j) as Step.
      destruct (action_at run j) as [event|] eqn:Action.
      + destruct Step as [_ Step].
        destruct (single_root_external_schedule_writer _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exclude Here Kernel Step)
          as [[_ [Tick Same]] | [reply [Event External]]].
        * split; [exact Tick|]. split; [eapply Preserve; eassumption|].
          eapply single_root_resources_trans; eassumption.
        * exfalso. apply NoReply. exists j, reply. split; [exact Later|]. split; [exact Here|].
          split; [exact InPhase|]. split; [exact Frame|]. split; [now rewrite <- Event | exact External].
      + destruct Step as [Same _]. rewrite Same. exact (conj Here (conj InPhase Frame)). }
  destruct (Fairly (root_pid call) n) as [[j [Later Returned]] | [j [event [Later [Action Selected]]]]].
  - intros j Later _. destruct (Always j Later) as (Here & InPhase & _). now apply Enabled.
  - destruct (Always j Later) as (Here & _).
    destruct Returned as (status & p & m' & Found & _ & Return).
    destruct (single_root_current _ _ _ _ _ _ Here Found) as [_ ->]. discriminate Return.
  - destruct (Always j Later) as (Here & InPhase & Frame).
    pose proof (Steps j) as Step. rewrite Action in Step. destruct Step as [_ Step].
    destruct (single_root_external_schedule_writer _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exclude Here Kernel Step)
      as [[-> _] | [reply [Event External]]].
    + discriminate Selected.
    + apply NoReply. exists j, reply. split; [exact Later|]. split; [exact Here|].
      split; [exact InPhase|]. split; [exact Frame|]. split; [now rewrite <- Event | exact External].
Qed.

End ExternalWriter.

Theorem single_root_external_schedule program ext call ep ef args ret cc operands k m s event s' :
  ProgramLink.linked = Some program ->
  let request := Callstate (Ctypes.External ef args ret cc) operands k m in
  single_root_at detached ledger_ok None call ep request s -> kernel_unsupported (globalenv program) request ->
  production_step program ext s event s' ->
  (event = ProductionExecution.KernelEvent Tick /\ single_root_at detached ledger_ok None call ep request s' /\ single_root_resources s s') \/
  (exists reply, event = ExternalEvent (root_pid call) reply /\ external_call ext program (root_pid call) reply s s').
Proof. intros Linked. exact (single_root_external_schedule_writer (writer := None) program ext call ep ef args ret cc operands k m s event s' Linked (or_introl eq_refl)). Qed.

Theorem fair_single_root_external_reply program ext call run ep ef args ret cc operands k m n
  (P : ProductionState -> Prop) :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  let request := Callstate (Ctypes.External ef args ret cc) operands k m in
  kernel_unsupported (globalenv program) request ->
  (forall s s', P s -> single_root_resources s s' -> P s') ->
  (forall s, single_root_at detached ledger_ok None call ep request s -> P s -> pid_enabled program ext (root_pid call) s) ->
  single_root_at detached ledger_ok None call ep request (at_state run n) -> P (at_state run n) ->
  exists j reply,
    (n <= j)%nat /\ single_root_at detached ledger_ok None call ep request (at_state run j) /\ P (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j) /\
    action_at run j = Some (ExternalEvent (root_pid call) reply) /\
    external_call ext program (root_pid call) reply (at_state run j) (at_state run (S j)).
Proof. intros Linked Exec Fairly. exact (fair_single_root_external_reply_writer (writer := None) program ext call run ep ef args ret cc operands k m n P Linked Exec Fairly (or_introl eq_refl)). Qed.

Section LocalKernelActions.
Context {writer : option ProcessWritev.OutputFile}.

Theorem fair_single_root_errno_reply program ext call run ep sg args ret cc k m :
  let request := syscall "__errno_location"%string sg args ret cc nil k m in
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  (forall s s' reply, single_root_at detached ledger_ok writer call ep request s -> ~ external_call ext program (root_pid call) reply s s') ->
  forall n, single_root_at detached ledger_ok writer call ep request (at_state run n) ->
  exists j, (n < j)%nat /\ single_root_at detached ledger_ok writer call ep (Returnstate ep k m) (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros request Linked Exec Fairly NoExternal.
  eapply fair_single_root_cstep; [exact Exec | exact Fairly | | |].
  - intros s Root [status [p [mem [Found [_ Done]]]]].
    destruct (single_root_current _ _ _ _ _ _ Root Found) as [_ ->]. discriminate Done.
  - intros s Root. eapply single_root_cstep_enabled; [exact Linked | exact Root | apply ReduceErrno].
  - intros s event s' Root Step. eapply single_root_cstep_schedule; [exact Linked | exact Root | discriminate | | | | exact Step].
    + intros action lifetime w' Reduced. inversion Reduced; subst; try solve [contradiction | repeat split].
    + intros time req Begin. inversion Begin.
    + intros ef operands_ty result conv operands cont mem reply _. now apply NoExternal.
Qed.

Local Lemma linux_local_c_reduction_forced ge pid p w st next action lifetime w' :
  local_c_state st -> reduce clight_internal_step ge pid p w st CStep (Running next) w ->
  reduce MmapGuard.linux_step ge pid p w st action lifetime w' ->
  action = CStep /\ lifetime = Running next /\ w' = w.
Proof.
  intros Local Candidate Actual. inversion Candidate; subst;
    try solve [cbn [syscall local_c_state ClightLocal.local_c_state] in Local; contradiction].
  - eapply ProcessLinuxFile.linux_enabled_reduction_forced; [apply MmapGuard.LinuxOrdinary; eassumption | exact Actual].
  - inversion Actual; subst.
    + match goal with Run : MmapGuard.linux_step _ _ _ |- _ => inversion Run; subst end.
      match goal with Move : ClightLocal.ordinary_step _ _ _ |- _ =>
        destruct (ClightStepDeterminism.ordinary_reduction_forced _ _ _ _ _ _ _ _ _ Move Candidate) as (_ & Same & _)
      end.
      injection Same as ->. repeat split.
    + match goal with
        | A : classify_fun ?ty = fun_case_f _ _ _, B : classify_fun ?ty = fun_case_f _ _ _ |- _ =>
            tryif constr_eq A B then fail else (rewrite A in B; inversion B; clear B; subst)
        end.
      repeat match goal with
        | A : eval_expr ?ge ?ve ?te ?m ?expr ?x, B : eval_expr ?ge ?ve ?te ?m ?expr ?y |- _ =>
            first [constr_eq x y; fail 1 | pose proof (eval_expr_fun A B); clear B; subst]
        | A : eval_exprlist ?ge ?ve ?te ?m ?xs ?types ?x, B : eval_exprlist ?ge ?ve ?te ?m ?xs ?types ?y |- _ =>
            first [constr_eq x y; fail 1 | pose proof (eval_exprlist_fun A B); clear B; subst]
        end.
      match goal with
      | A : Globalenvs.Genv.find_funct _ _ = Some (Ctypes.External ?f _ _ _),
        B : Globalenvs.Genv.find_funct _ _ = Some (Ctypes.External ?g _ _ _) |- _ =>
          assert (f = g) by congruence; subst
      end. repeat split.
Qed.

(* A stable local reduction includes generated variadic dispatch. These
   local source states cannot take an external reply or enter nanosleep. *)
Definition local_kernel_step ge st next :=
  local_c_state st /\ forall pid p w, reduce clight_internal_step ge pid p w st CStep (Running next) w.

Theorem fair_single_root_follows_local_kernel_steps program ext call run ep st final :
  ProgramLink.linked = Some program -> execution program ext call run -> fairly_scheduled program ext call run ->
  clos_refl_trans_1n _ (local_kernel_step (globalenv program)) st final ->
  forall n, single_root_at detached ledger_ok writer call ep st (at_state run n) ->
  exists j, (n <= j)%nat /\ single_root_at detached ledger_ok writer call ep final (at_state run j) /\
    single_root_resources (at_state run n) (at_state run j).
Proof.
  intros Linked Exec Fairly Path.
  induction Path as [st | st mid final (Local & Move) Rest IH]; intros n Root.
  - exists n. split; [lia |]. split; [exact Root | repeat split].
  - assert (One : exists j, (n < j)%nat /\ single_root_at detached ledger_ok writer call ep mid (at_state run j) /\
        single_root_resources (at_state run n) (at_state run j)).
    { eapply fair_single_root_cstep; [exact Exec | exact Fairly | | | | exact Root].
      - intros s Here [status [p [mem [Found [_ Done]]]]].
        destruct (single_root_current _ _ _ _ _ _ Here Found) as [_ ->].
        injection Done as ->.
        specialize (Move (root_pid call) (root_state ep (Returnstate (Vint status) Kstop mem)) (host_of s)).
        inversion Move; subst. match goal with Step : clight_internal_step _ _ _ |- _ => inversion Step end.
      - intros s Here. eapply single_root_cstep_enabled with (next := mid); [exact Linked | exact Here |].
        specialize (Move (root_pid call) (root_state ep st) (host_of s)).
        inversion Move; subst; try solve [cbn [syscall local_c_state ClightLocal.local_c_state] in Local; contradiction].
        + apply ReduceC; [exact Local | apply MmapGuard.LinuxOrdinary; assumption].
        + eapply ReduceVararg; eassumption.
      - intros s event s' Here Step.
        eapply single_root_cstep_schedule; [exact Linked | exact Here | | | | | exact Step].
        + exact (local_source_excludes_writev _ Local).
        + intros action lifetime next_host Reduced.
          exact (linux_local_c_reduction_forced _ _ _ _ _ _ _ _ _ Local (Move _ _ _) Reduced).
        + intros time req Begin. inversion Begin; subst. exact Local.
        + intros ef args ret cc operands k m reply -> _. exact Local. }
    destruct One as (middle & Later & At & First).
    destruct (IH _ At) as (finish & End & Final & Second).
    exists finish. split; [lia |]. split; [exact Final | eapply single_root_resources_trans; eassumption].
Qed.

End LocalKernelActions.
End SingleRootSchedule.
