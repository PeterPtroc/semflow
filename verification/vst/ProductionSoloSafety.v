From Coq Require Import Arith Bool List Lia PArith ZArith.
From compcert Require Import Clight Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionClockFrame ProductionExecution
  ProductionSingleProcessSafety ProductionRuntimeInvariant ProductionSoloView ProductionClientInduction.
From SemFlow Require ProcessWritev ProductionDiagnostics.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* The timer stores an imported duration. Keep the witness for that import,
   including when the root still has its shared mapping. *)
Definition solo_requests s := forall pid req, PTree.get pid (pending_sleeps (runtime s)) = Some req ->
  exists p st m, current_process s pid = Some p /\ life p = Running st /\
    import_shared (mapping (host_of s)) (state_mem st) = Some m /\ enter_sleep (began req) (with_mem st m) req.

Local Lemma solo_empty s call pid : only_root_process call s -> pid = root_pid call ->
  pending_sleeps_live (runtime s) -> PTree.get pid (pending_sleeps (runtime s)) = None -> solo_requests s.
Proof.
  intros Only -> Live NoneAt peer req Pending.
  destruct (Live _ _ Pending) as (_ & p & st & Found & _).
  rewrite (Only _ _ Found),NoneAt in Pending. discriminate Pending.
Qed.

Local Lemma solo_actor program ext call s event s' pid :
  only_root_process call s -> production_step program ext s event s' -> event_process event = Some pid ->
  pid = root_pid call.
Proof.
  intros Only Step Actor. destruct (step_running _ _ _ _ _ _ Step Actor) as (p & st & Found & _).
  exact (Only _ _ Found).
Qed.

Lemma solo_requests_step points program call s event s' :
  production_step program (linux points) s event s' -> solo_view s ->
  only_root_process call s -> only_root_process call s' -> pending_sleeps_live (runtime s') ->
  solo_requests s -> solo_requests s'.
Proof.
  intros Step View Only Only' Live Matched. pose proof (fun pid => solo_actor _ _ _ _ _ _ pid Only Step) as Actor.
  destruct Step as [s timed next Timed | s out next out' reply Active Step |
    s s' pid reply p ef args ret cc operands k m Found Running Idle Clock External |
    s pid p st Queued Other Found Parent Running].
  - rewrite (solo_runtime _ _ View) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [w now rs future Later | w now rs kind who after Free Step |
      w now rs who proc st memory req Free Present Running Import Enter |
      w now rs who proc st memory req wake after view Ticket Present Running Import Wake Export];
      assert (Original : w = host_of s) by (unfold host_of; now rewrite <- Runtime); subst w.
    + assert (SameQueue : rs = pending_sleeps (runtime s)) by now rewrite <- Runtime.
      rewrite SameQueue,solo_tick by exact View. exact Matched.
    + exact (solo_empty _ _ _ Only' (Actor _ eq_refl) Live Free).
    + intros pid ticket Pending. change (PTree.get pid (PTree.set who req rs) = Some ticket) in Pending.
      destruct (Live _ _ Pending) as (_ & p & source & Lookup & _).
      assert (pid = who) as Eq by (rewrite (Only' _ _ Lookup); symmetry; exact (Actor _ eq_refl)).
      subst pid. rewrite PTree.gss in Pending. injection Pending as <-.
      assert (SameQueue : rs = pending_sleeps (runtime s)) by now rewrite <- Runtime.
      assert (Time : now = monotonic_now (runtime s)) by now rewrite <- Runtime.
      exists proc,st,memory. unfold current_process. rewrite SameQueue,Time,solo_begin by exact View.
      refine (conj Present (conj Running (conj Import _))). inversion Enter; subst. constructor; assumption.
    + eapply solo_empty; [exact Only'|exact (Actor _ eq_refl)|exact Live|]. cbn. apply PTree.grs.
  - eapply solo_empty; [exact Only'|exact (Actor _ eq_refl)|exact Live|].
    unfold project_output,write_output_bytes. destruct (aliased_paths _); inversion Step; subst; assumption.
  - eapply solo_empty; [exact Only'|exact (Actor _ eq_refl)|exact Live|].
    destruct (linux_external_updates_only_caller _ _ _ _ _ _ External) as (_ & _ & _ & _ & Sleeps & _).
    now rewrite Sleeps.
  - eapply solo_empty; [exact Only'|exact (Actor _ eq_refl)|exact Live|]. cbn. apply PTree.grs.
Qed.

Lemma solo_sleep_waiting s pid p st req :
  solo_view s -> PTree.get pid (pending_sleeps (runtime s)) = Some req ->
  current_process s pid = Some p -> life p = Running st -> solo_requests s -> pending_sleeps_live (runtime s) ->
  kernel_waiting s pid p st.
Proof.
  intros View Pending Found Live Matched TimerLive.
  destruct (Matched _ _ Pending) as (proc & waiting & m & Lookup & Running & Import & Request).
  rewrite Found in Lookup. injection Lookup as <-. rewrite Live in Running. injection Running as <-.
  destruct (TimerLive _ _ Pending) as [Began _].
  exists m. rewrite solo_import by exact View. split; [exact Import|]. right; right. exists req.
  refine (conj Pending (conj Request (conj Began _))).
  exists DeadlineReached, (Returnstate (int_arg 0) (continuation req) m), (mapping (host_of s)).
  split; [constructor; lia|exact (shared_snapshot_round_trip _ _ _ Import)].
Qed.

Local Lemma solo_clock_back points program call s future :
  only_root_process call s -> disk_input s = input_image call -> solo_view s ->
  solo_requests s -> pending_sleeps_live (runtime s) ->
  state_safe program (linux points) call (at_clock s future) -> state_safe program (linux points) call s.
Proof.
  intros Only Image View Matched Live [_ [(p & st & Found & Parent & Running) Safe]].
  eapply ProductionSingleProcessSafety.single_process_state_safe; [exact Only | exact Image | exact Found | exact Parent | exact Running |].
  destruct (PTree.get (root_pid call) (pending_sleeps (runtime s))) as [req|] eqn:Pending.
  - right; right. eapply solo_sleep_waiting; eassumption.
  - destruct (Safe _ _ _ Found Running) as [[_ Returned] | [Enabled | Waiting]].
    + now left.
    + right; left.
      pose proof (solo_idle_at_clock points program (at_clock s future) (root_pid call)
        (monotonic_now (runtime s)) View Pending Enabled) as Replayed.
      change (pid_enabled program (linux points) (root_pid call) (at_clock s (monotonic_now (runtime s)))) in Replayed.
      now rewrite at_current_clock in Replayed.
    + right; right. destruct Waiting as (m & Import & [Wait | [Sem | (req & Ticket & _)]]).
      * exists m. split; [exact Import|now left].
      * exists m. split; [exact Import|now right; left].
      * change (PTree.get (root_pid call) (pending_sleeps (runtime s)) = Some req) in Ticket. congruence.
Qed.

Theorem solo_predecessor points program call s event s' :
  only_root_process call s -> disk_input s = input_image call -> solo_view s ->
  solo_requests s -> pending_sleeps_live (runtime s) ->
  production_step program (linux points) s event s' -> state_safe program (linux points) call s' ->
  state_safe program (linux points) call s.
Proof.
  intros Only Image View Matched Live Step Safe.
  pose proof (proj1 (proj2 Safe)) as Root. pose proof Step as Actual.
  destruct Step as [s timed next Timed | s out next out' reply Active Step |
    s s' pid reply p ef args ret cc operands k m Found Running Idle Clock External |
    s pid p st Queued Child Found Parent Running].
  - rewrite (solo_runtime _ _ View) in Timed.
    remember (runtime s) as rt eqn:Runtime in Timed.
    destruct Timed as [w now rs future Later | w now rs kind pid next Free Step |
      w now rs pid p st memory req Free Found Running Import Enter |
      w now rs pid p st memory req wake after view Ticket Found Running Import Wake Export];
      assert (Original : w = host_of s) by (unfold host_of; now rewrite <- Runtime); subst w.
    + assert (SameQueue : rs = pending_sleeps (runtime s)) by now rewrite <- Runtime.
      rewrite SameQueue, solo_tick in Safe by exact View.
      eapply solo_clock_back; eassumption.
    + destruct Step as (linked & Link & Scheduled).
      inversion Scheduled as [from effects actor p st synced action after view Found Running Import Reduce Export]; subst.
      eapply ProductionSingleProcessSafety.selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
      exists (process (parent_pid p) (errno_cell p) after). split; [|reflexivity]. unfold current_process.
      cbn [host_of runtime project_kernel merge_runtime timed_process_host host_mapping update_life replace_processes processes].
      apply PTree.gss.
    + eapply ProductionSingleProcessSafety.selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
      exists p. split; [exact Found|reflexivity].
    + eapply ProductionSingleProcessSafety.selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
      exists (process (parent_pid p) (errno_cell p) (ProcessCore.Running after)). split; [|reflexivity]. unfold current_process.
      cbn [host_of runtime project_kernel merge_runtime timed_process_host host_mapping update_life replace_processes processes].
      apply PTree.gss.
  - rewrite (solo_runtime _ _ View) in Step.
    remember (runtime s) as rt eqn:Runtime in Step. destruct rt as [w clock r].
    inversion Step as [|w0 t0 sleeps output proc original synchronized result returned bytes shared
      Free Present LiveBefore Import Write Export]; subst.
    assert (Found : current_process s (ProcessWritev.file_owner out) = Some proc).
    { unfold current_process,host_of. now rewrite <- Runtime. }
    eapply ProductionSingleProcessSafety.selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact LiveBefore|exact Root|].
    exists (process (parent_pid proc) (errno_cell proc) (ProcessCore.Running returned)). split; [|reflexivity].
    unfold current_process,project_output,write_output_bytes. destruct (aliased_paths _);
      cbn [host_of runtime merge_runtime timed_process_host host_mapping update_life replace_processes processes];
      apply PTree.gss.
  - destruct (ProductionRuntimeInvariant.linux_external_updates_only_caller _ _ _ _ _ _ External)
      as (caller & after & Lookup & Update & _). rewrite Found in Lookup. injection Lookup as <-.
    eapply ProductionSingleProcessSafety.selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
    exists (process (parent_pid p) (errno_cell p) (ProcessCore.Running after)). split; [|reflexivity].
    unfold current_process. rewrite Update. apply PTree.gss.
  - eapply ProductionSingleProcessSafety.selected_process_safe; [exact Only|exact Image|exact Actual|reflexivity|exact Found|exact Running|exact Root|].
    exists (process (parent_pid p) (errno_cell p) (Zombie sigkill_wait_status)). split; [|reflexivity]. unfold current_process.
    cbn [host_of runtime deliver_sigkill merge_runtime timed_process_host host_mapping update_life replace_processes processes].
    apply PTree.gss.
Qed.

Local Open Scope nat_scope.

Theorem solo_span points program call run lo hi :
  execution program (linux points) call run -> aliased_paths call = false ->
  (forall n, lo <= n <= hi -> only_root_process call (at_state run n)) ->
  solo_view (at_state run lo) -> pending_sleeps (runtime (at_state run lo)) = PTree.empty _ ->
  state_safe program (linux points) call (at_state run hi) ->
  forall n, lo <= n <= hi -> state_safe program (linux points) call (at_state run n).
Proof.
  intros Exec Distinct Only View Empty End.
  pose proof (fun i => execution_reaches_states _ _ _ _ Exec i) as Reach.
  pose proof (fun i => linux_reachable_sleepers_live _ _ _ _ (Reach i)) as Live.
  pose proof (fun i => ProductionDiagnostics.linux_reachable_invocation_and_distinct_input _ _ _ _ (Reach i)) as Launch.
  assert (Frame : forall n, lo <= n <= hi -> solo_view (at_state run n) /\ solo_requests (at_state run n)).
  { intros n [First Last]. induction First as [|i First IH].
    - split; [exact View|]. intros pid req Pending. rewrite Empty,PTree.gempty in Pending. discriminate Pending.
    - destruct (IH ltac:(lia)) as [Before Match]. pose proof (proj2 Exec i) as Step.
      destruct (action_at run i) as [event|].
      + split.
        * eapply solo_view_step; [exact (proj2 Step)| |]; rewrite (proj1 (Launch i)); apply Only; lia.
        * exact (solo_requests_step _ _ _ _ _ _ (proj2 Step) Before (Only i ltac:(lia))
            (Only (S i) ltac:(lia)) (Live (S i)) Match).
      + rewrite (proj1 Step). now split. }
  intros n Range. remember (hi - n) as distance eqn:D. revert n Range D.
  induction distance as [|distance IH]; intros n Range D; [replace n with hi by lia; exact End|].
  specialize (IH (S n) ltac:(lia) ltac:(lia)). destruct (Frame n Range) as [Before Match].
  pose proof (proj2 Exec n) as Step. destruct (action_at run n) as [event|].
  - exact (solo_predecessor _ _ _ _ _ _ (Only n Range) (proj2 (proj2 (Launch n)) Distinct) Before Match
      (Live n) (proj2 Step) IH).
  - now rewrite <- (proj1 Step).
Qed.
