From Coq Require Import Arith Lia PArith ZArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClockFrame ProductionExecution.
From SemFlow Require ProductionDiagnostics ProductionRuntimeInvariant.

Local Notation linux := ProductionDiagnostics.linux_integration.

Definition only_root_process call s := forall pid p, current_process s pid = Some p -> pid = root_pid call.

Definition sleep_requests_match s :=
  forall pid req, PTree.get pid (pending_sleeps (runtime s)) = Some req ->
    exists p st, current_process s pid = Some p /\ life p = Running st /\ enter_sleep (began req) st req.

Local Lemma with_current_memory st : with_mem st (state_mem st) = st.
Proof. now destruct st. Qed.

Lemma linux_step_keeps_unmapped_sleep_requests points program s event s' :
  production_step program (linux points) s event s' ->
  mapping (host_of s) = None -> active_output s = None -> sleep_requests_match s -> sleep_requests_match s'.
Proof.
  intros Step Unmapped NoWriter Matched.
  destruct Step as [s timed next Timed | s out next out' reply Active Step |
    s s' pid reply p ef args ret cc operands k m Found Live Idle Clock External |
    s pid p st Queued Other Found Parent Live].
  - rewrite (runtime_for_unmapped _ _ Unmapped) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [w now rs future Later | w now rs kind who after Free Step |
      w now rs who proc st memory req Free Present Running Import Enter |
      w now rs who proc st memory req wake after view Ticket Present Running Import Wake Export];
      intros peer ticket Pending;
      assert (Original : w = host_of s) by (unfold host_of; now rewrite <- Runtime); subst w.
    + apply Matched. change (PTree.get peer rs = Some ticket) in Pending. now rewrite <- Runtime.
    + change (PTree.get peer rs = Some ticket) in Pending.
      destruct (Matched peer ticket ltac:(rewrite <- Runtime; exact Pending)) as (owner & source & Lookup & Life & Request).
      destruct Step as (linked & Link & Step). exists owner, source. split; [|now split].
      change (PTree.get peer (processes after) = Some owner).
      eapply schedule_preserves_running_peer; [exact Step | congruence | exact Lookup | exact Life].
    + change (PTree.get peer (PTree.set who req rs) = Some ticket) in Pending.
      destruct (Pos.eq_dec peer who) as [-> | Different].
      * rewrite PTree.gss in Pending. injection Pending as <-. rewrite Unmapped in Import. injection Import as <-.
        rewrite with_current_memory in Enter. exists proc, st. split; [exact Present | split; [exact Running|]].
        inversion Enter; subst. exact Enter.
      * rewrite PTree.gso in Pending by exact Different. apply Matched. now rewrite <- Runtime.
    + change (PTree.get peer (PTree.remove who rs) = Some ticket) in Pending.
      assert (Other : peer <> who) by (intro Same; subst peer; rewrite PTree.grs in Pending; discriminate).
      rewrite PTree.gro in Pending by exact Other.
      destruct (Matched peer ticket ltac:(rewrite <- Runtime; exact Pending)) as (owner & source & Lookup & Life & Request).
      exists owner, source. split; [|now split].
      unfold current_process. cbn [project_kernel host_of runtime merge_runtime timed_process_host host_mapping update_life replace_processes processes].
      now rewrite PTree.gso.
  - congruence.
  - destruct (ProductionRuntimeInvariant.linux_external_updates_only_caller _ _ _ _ _ _ External)
      as (caller & after & _ & Processes & Queue & _).
    intros peer req Pending. rewrite Queue in Pending.
    assert (Other : peer <> pid) by (intro Same; subst peer; congruence).
    destruct (Matched _ _ Pending) as (owner & source & Lookup & Life & Request).
    exists owner, source. split; [|now split]. unfold current_process. now rewrite Processes, PTree.gso.
  - intros peer req Pending. change (PTree.get peer (PTree.remove pid (pending_sleeps (runtime s))) = Some req) in Pending.
    assert (OtherPid : peer <> pid) by (intro Same; subst peer; rewrite PTree.grs in Pending; discriminate).
    rewrite PTree.gro in Pending by exact OtherPid.
    destruct (Matched _ _ Pending) as (owner & source & Lookup & Life & Request).
    exists owner, source. split; [|now split].
    unfold current_process. cbn [host_of runtime deliver_sigkill merge_runtime timed_process_host
      host_mapping update_life replace_processes exit_semantics processes]. now rewrite PTree.gso.
Qed.

Local Lemma single_process_state_safe program ext call s p st :
  only_root_process call s -> disk_input s = input_image call ->
  current_process s (root_pid call) = Some p -> parent_pid p = None -> life p = Running st ->
  (returned call s \/ pid_enabled program ext (root_pid call) s \/ kernel_waiting s (root_pid call) p st) ->
  state_safe program ext call s.
Proof.
  intros Only Image Found Parent Life Available. split; [exact Image|]. split; [now exists p, st|].
  intros pid proc source Lookup Running. rewrite (Only _ _ Lookup) in Lookup |- *.
  rewrite Found in Lookup. injection Lookup as <-. rewrite Life in Running. injection Running as <-.
  destruct Available as [Returned|Available]; [left; now split|now right].
Qed.

Local Lemma selected_process_safe points program call s s' event pid p st :
  only_root_process call s -> disk_input s = input_image call ->
  production_step program (linux points) s event s' -> event_process event = Some pid ->
  current_process s pid = Some p -> life p = Running st ->
  (exists p' st', current_process s' (root_pid call) = Some p' /\ parent_pid p' = None /\ life p' = Running st') ->
  (exists q, current_process s' pid = Some q /\ parent_pid q = parent_pid p) -> state_safe program (linux points) call s.
Proof.
  intros Only Image Step Actor Found Life (p' & st' & Found' & Parent & _) (q & Lookup & SameParent).
  pose proof (Only _ _ Found) as SamePid. subst pid. rewrite Found' in Lookup. injection Lookup as <-.
  eapply single_process_state_safe; [exact Only|exact Image|exact Found|congruence|exact Life|].
  right; left. now exists event, s'.
Qed.

Local Lemma unmapped_sleep_is_waiting s pid p st req :
  mapping (host_of s) = None -> PTree.get pid (pending_sleeps (runtime s)) = Some req ->
  current_process s pid = Some p -> life p = Running st -> sleep_requests_match s -> pending_sleeps_live (runtime s) ->
  kernel_waiting s pid p st.
Proof.
  intros Unmapped Pending Found Live Matched TimerLive.
  destruct (Matched _ _ Pending) as (proc & waiting & Lookup & Running & Request).
  rewrite Found in Lookup. injection Lookup as <-. rewrite Live in Running. injection Running as <-.
  destruct (TimerLive _ _ Pending) as [Began _].
  assert (Invisible : visible_mapping s (Some pid) = None) by (unfold visible_mapping; now destruct (uses_shared_view s (Some pid))).
  exists (state_mem st). rewrite Invisible. split; [reflexivity|]. right; right. exists req.
  rewrite with_current_memory. refine (conj Pending (conj Request (conj Began _))).
  exists DeadlineReached, (Returnstate (int_arg 0) (continuation req) (state_mem st)), None.
  split; [constructor; lia|reflexivity].
Qed.

Local Lemma clock_frame_safe_back points program call s future :
  only_root_process call s -> disk_input s = input_image call -> mapping (host_of s) = None -> active_output s = None ->
  sleep_requests_match s -> pending_sleeps_live (runtime s) ->
  state_safe program (linux points) call (at_clock s future) -> state_safe program (linux points) call s.
Proof.
  intros Only Image Unmapped NoWriter Matched Live [_ [(p & st & Found & Parent & Running) Safe]].
  eapply single_process_state_safe; [exact Only | exact Image | exact Found | exact Parent | exact Running |].
  destruct (PTree.get (root_pid call) (pending_sleeps (runtime s))) as [req|] eqn:Pending.
  - right; right. eapply unmapped_sleep_is_waiting; eassumption.
  - destruct (Safe _ _ _ Found Running) as [[_ Returned] | [Enabled | Waiting]].
    + now left.
    + right; left.
      pose proof (linux_idle_enabled_at_clock points program (at_clock s future) (root_pid call)
        (monotonic_now (runtime s)) Unmapped NoWriter Pending Enabled) as Replayed.
      change (pid_enabled program (linux points) (root_pid call) (at_clock s (monotonic_now (runtime s)))) in Replayed.
      now rewrite at_current_clock in Replayed.
    + right; right. destruct Waiting as (m & Import & [Wait | [Sem | (req & Ticket & _)]]).
      * exists m. split; [exact Import|now left].
      * exists m. split; [exact Import|now right; left].
      * change (PTree.get (root_pid call) (pending_sleeps (runtime s)) = Some req) in Ticket. congruence.
Qed.

Local Lemma linux_safe_single_process_predecessor points program call s event s' :
  only_root_process call s -> disk_input s = input_image call -> mapping (host_of s) = None -> active_output s = None ->
  sleep_requests_match s -> pending_sleeps_live (runtime s) ->
  production_step program (linux points) s event s' -> state_safe program (linux points) call s' ->
  state_safe program (linux points) call s.
Proof.
  intros Only Image Unmapped NoWriter Matched Live Step Safe.
  pose proof (proj1 (proj2 Safe)) as Root. pose proof Step as Actual.
  destruct Step as [s timed next Timed | s out next out' reply Active Step |
    s s' pid reply p ef args ret cc operands k m Found Running Idle Clock External |
    s pid p st Queued Child Found Parent Running].
  - rewrite (runtime_for_unmapped _ _ Unmapped) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [w now rs future Later | w now rs kind pid next Free Step |
      w now rs pid p st memory req Free Found Running Import Enter |
      w now rs pid p st memory req wake after view Ticket Found Running Import Wake Export];
      assert (Original : w = host_of s) by (unfold host_of; now rewrite <- Runtime); subst w.
    + assert (SameQueue : rs = pending_sleeps (runtime s)) by now rewrite <- Runtime.
      rewrite SameQueue, tick_only_changes_clock in Safe by exact Unmapped.
      eapply clock_frame_safe_back; eassumption.
    + destruct Step as (linked & Link & Scheduled).
      inversion Scheduled as [from effects actor p st synced action after view Found Running Import Reduce Export]; subst.
      eapply selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
      exists (process (parent_pid p) (errno_cell p) after). split; [|reflexivity]. unfold current_process.
      cbn [host_of runtime project_kernel merge_runtime timed_process_host host_mapping update_life replace_processes processes].
      apply PTree.gss.
    + eapply selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
      exists p. split; [exact Found|reflexivity].
    + eapply selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
      exists (process (parent_pid p) (errno_cell p) (ProcessCore.Running after)). split; [|reflexivity]. unfold current_process.
      cbn [host_of runtime project_kernel merge_runtime timed_process_host host_mapping update_life replace_processes processes].
      apply PTree.gss.
  - congruence.
  - destruct (ProductionRuntimeInvariant.linux_external_updates_only_caller _ _ _ _ _ _ External)
      as (caller & after & Lookup & Update & _). rewrite Found in Lookup. injection Lookup as <-.
    eapply selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
    exists (process (parent_pid p) (errno_cell p) (ProcessCore.Running after)). split; [|reflexivity].
    unfold current_process. rewrite Update. apply PTree.gss.
  - eapply selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
    exists (process (parent_pid p) (errno_cell p) (Zombie sigkill_wait_status)). split; [|reflexivity]. unfold current_process.
    cbn [host_of runtime deliver_sigkill merge_runtime timed_process_host host_mapping update_life replace_processes processes].
    apply PTree.gss.
Qed.

Theorem linux_single_process_returning_run_safe points program call run finish :
  execution program (linux points) call run -> returned call (at_state run finish) ->
  (forall n, only_root_process call (at_state run n) /\ mapping (host_of (at_state run n)) = None /\
    active_output (at_state run n) = None /\ disk_input (at_state run n) = input_image call) ->
  forall n, state_safe program (linux points) call (at_state run n).
Proof.
  intros Exec Returned Phase. destruct Exec as [Initial Steps].
  assert (Matched : forall n, sleep_requests_match (at_state run n)).
  { induction n as [|n IH].
    - destruct Initial as [_ (globals & m & main & fn & argv & ep & cell & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        _ & _ & _ & _ & Empty & _)].
      intros pid req Pending. rewrite Empty, PTree.gempty in Pending. discriminate.
    - pose proof (Steps n) as Step. destruct (action_at run n) as [event|].
      + destruct (Phase n) as (_ & Unmapped & NoOutput & _).
        eapply linux_step_keeps_unmapped_sleep_requests; [exact (proj2 Step)|exact Unmapped|exact NoOutput|exact IH].
      + now rewrite (proj1 Step). }
  assert (FinalSafe : state_safe program (linux points) call (at_state run finish)).
  { destruct (Phase finish) as (Only & _ & _ & In). destruct Returned as (status & p & m & Found & Parent & Running).
    eapply single_process_state_safe; [exact Only|exact In|exact Found|exact Parent|exact Running|].
    left. exists status, p, m. exact (conj Found (conj Parent Running)). }
  assert (PrefixSafe : forall distance n, (n + distance = finish)%nat -> state_safe program (linux points) call (at_state run n)).
  { induction distance as [|distance IH]; intros n End; [replace n with finish by lia; exact FinalSafe|].
    specialize (IH (S n) ltac:(lia)). pose proof (Steps n) as Step. destruct (action_at run n) as [event|].
    - destruct (Phase n) as (Only & Unmapped & NoWriter & Image).
      eapply linux_safe_single_process_predecessor; [exact Only|exact Image|exact Unmapped|exact NoWriter|
        exact (Matched n)| |exact (proj2 Step)|exact IH].
      eapply ProductionRuntimeInvariant.linux_reachable_sleepers_live.
      exact (execution_reaches_states _ _ _ _ (conj Initial Steps) n).
    - now rewrite <- (proj1 Step). }
  intro n. destruct (Nat.le_ge_cases n finish) as [Earlier|Later].
  - apply (PrefixSafe (finish - n)%nat). lia.
  - now rewrite (returned_state_persists _ _ _ _ _ _ _ (conj Initial Steps) eq_refl Returned Later).
Qed.
