From Coq Require Import Lia List Relation_Operators ZArith.
From SemFlow Require Import ProductionPrivateProgress ProductionCommitSpan ProductionPrivateSteps.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionMutexEntry ProductionProducerDelay ProductionProducerPlan ProductionProducerRequest ProductionProducerScan
  ProductionRoleEntry ProductionRoleHead ProductionSemop ProductionSleepSchedule ProductionTaskLoads ProductionTraceAcquire
  ProductionWorkerBound ProductionWorkerDispatch ProductionWorkerEntry ProductionWorkerRole ProductionWorkerSymbols SysV WorkerClight.
From SemFlow Require ClightLocal ConfigActors ConfigOwned ConfigReadPrefix ConfigTask ConfigTaskRefinement Input IpcMutexEntry
  Observation ProductionComposition ProductionDiagnostics ProductionProgress ProgramLink WorkerActorResources WorkerDelay.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation word := ConfigOwned.size_word.
Local Notation stamp := Observation.stamp.
Local Notation key := ConfigActors.actor_key.

Definition publish_check := Sset _t'8 (Ecast (Ebinop Cop.Oeq (Etempvar _t'9 tint)
  (Eunop Cop.Oneg (Econst_int Int.one tint) tint) tint) tbool).
Definition publish_failure := Sifthenelse (Etempvar _t'8 tint)
  (Sreturn (Some (Eunop Cop.Oneg (Econst_int Int.one tint) tint))) Sskip.
Definition published := Sset _previous (Ecast (Econst_int Int.one tint) tbool).
Definition publish_return k te := Kcall (Some _t'9) produce_code empty_env te
  (Kseq publish_check (Kseq publish_failure (Kseq published (scan_cont k)))).
Definition published_regs te j := advance_regs (PTree.set _previous (Vint Int.one)
  (PTree.set _t'8 (Vint Int.zero) (PTree.set _t'9 (Vint Int.zero) te))) j.

Theorem publish_resume_path ge k te rb cfg i pid j previous :
  0 <= j < 100 -> scan_regs te rb cfg i pid j previous ->
  scan_regs (published_regs te j) rb cfg i pid (j+1) true /\
  control_path ge (Returnstate (Vint Int.zero) (publish_return k te)) (scan_at k (published_regs te j)).
Proof.
  intros Range Regs. split.
  - unfold scan_regs, published_regs, advance_regs in *. repeat split;
      repeat (first [rewrite PTree.gss|rewrite PTree.gso by discriminate]); try reflexivity; tauto.
  - destruct Regs as (_ & _ & _ & _ & _ & Cursor & _).
    unfold publish_return, publish_check, publish_failure, published, scan_cont.
    next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
    next_control ltac:(eapply ClightLocal.step_set with (v := Vint Int.zero); eapply eval_Ecast with (v1 := Vint Int.zero);
      [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
        [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
    next_control ltac:(apply ClightLocal.step_skip_seq).
    next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
      [apply eval_Etempvar, PTree.gss|reflexivity]).
    next_control ltac:(apply ClightLocal.step_skip_seq).
    next_control ltac:(eapply ClightLocal.step_set with (v := Vint Int.one); eapply eval_Ecast with (v1 := Vint Int.one);
      [constructor|reflexivity]).
    next_control ltac:(apply ClightLocal.step_skip_or_continue_loop1; left; reflexivity).
    next_control ltac:(apply ClightLocal.step_set with (v := word (j+1))).
    + eapply eval_Ebinop with (v1 := word j) (v2 := Vint Int.one).
      * apply eval_Etempvar. cbn [set_opttemp]. now rewrite !PTree.gso by discriminate.
      * constructor.
      * change (Some (Vlong (Int64.add (Int64.repr j) Int64.one)) = Some (word (j+1))).
        unfold Int64.add. rewrite Int64.unsigned_repr by rep_lia. reflexivity.
    + next_control ltac:(apply ClightLocal.step_skip_loop2). apply rt1n_refl.
Qed.

(* The shared operation starts at the actual locked count guard and ends at
   the return of ipc_publish. The outer loop owns scheduling of all scans,
   work delays, REQ_PUT lock acquisitions, cursor updates and final returns. *)
Definition put_segment run stop pid parent ep b k rb cfg i actors tasks conf records
    (row : nat -> Observation.Milestone -> Prop) :=
  forall t base j job te previous sid index lock read,
    0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    job = Znth j (Input.tasks records) -> assigned_index (Input.pa_count conf) job = i ->
    scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
    (lock < read < t)%nat -> (t < stop)%nat ->
    batch_event run lock pid sid (IpcMutexEntry.mutex_batch false) Committed -> count_read run read pid b (m_dry base) index ->
    role_snapshot ep b rb cfg actors tasks None base -> TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (logged_guard (put_cont k te) rb Int.zero (actor_at cfg i)
      (Int.repr (Z.pos pid)) (task_pointer cfg j) Int.zero sid b index) (at_state run t) ->
    exists request begin put publish na nb u out after,
      (t <= request < begin)%nat /\ (begin < put < publish)%nat /\ (publish < u < stop)%nat /\
      row request (Observation.RequestPut job) /\ batch_event run begin pid sid (begin_put_batch (Input.task_kind job)) Committed /\
      row put (Observation.Enqueue job na nb) /\ batch_event run publish pid sid (publish_batch (Input.task_kind job) 1) Committed /\
      scan_regs out rb cfg i pid j previous /\ role_snapshot ep b rb cfg actors tasks None after /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k out)) (at_state run u).

Inductive producer_steps run pid (row : nat -> Observation.Milestone -> Prop) (a : ConfigActors.ActorCell) :
    nat -> bool -> list Input.Task -> nat -> list Observation.Point -> Prop :=
| ProducerDone n prev finish : (n <= finish)%nat -> producer_steps run pid row a n prev [] finish []
| ProducerStep n prev job rest finish history lock request begin put publish next sid na nb :
    (n <= lock < request)%nat -> (request < begin < put)%nat -> (put < publish < next)%nat ->
    (prev = true -> WorkerDelay.ns_ms (work_ms a) <= run_time run request - run_time run n) ->
    batch_event run lock pid sid (IpcMutexEntry.mutex_batch false) Committed ->
    row request (Observation.RequestPut job) -> batch_event run begin pid sid (begin_put_batch (Input.task_kind job)) Committed ->
    row put (Observation.Enqueue job na nb) -> batch_event run publish pid sid (publish_batch (Input.task_kind job) 1) Committed ->
    producer_steps run pid row a next true rest finish history ->
    producer_steps run pid row a n prev (job :: rest) finish
      (stamp (key a) (Z.pos pid) (run_time run request) (Observation.RequestPut job) ::
       stamp (key a) (Z.pos pid) (run_time run put) (Observation.Enqueue job na nb) ::
       stamp (key a) (Z.pos pid) (run_time run publish) Observation.PublishPut :: history).

Definition plan_stable run pid born (R : nat -> list Input.Task -> Prop) :=
  forall n t jobs, (born <= n <= t)%nat -> no_commit run pid n t -> R n jobs -> R t jobs.

(* The caller can discharge the whole log request at its real Callstate.
   The guard-level contract remains usable via the adapter below. *)
Definition put_dispatch run born stop pid parent ep b k rb cfg i actors tasks conf records
    (row : nat -> Observation.Milestone -> Prop) (R : nat -> list Input.Task -> Prop) :=
  forall q base j job te previous,
    0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    job = Znth j (Input.tasks records) -> assigned_index (Input.pa_count conf) job = i ->
    scan_regs te rb cfg i pid j previous -> PTree.get _task te = Some (task_pointer cfg j) ->
    (born <= q < stop)%nat -> R q (job :: remaining_plan conf records i (j+1)) ->
    role_snapshot ep b rb cfg actors tasks None base ->
    at_control pid parent ep b (m_dry base) (put_request k te rb cfg i pid j) (at_state run q) ->
    exists sid lock request begin put publish na nb u out after,
      (q < lock < request)%nat /\ (request < begin < put)%nat /\ (put < publish < u)%nat /\ (u < stop)%nat /\
      R u (remaining_plan conf records i (j+1)) /\
      batch_event run lock pid sid (IpcMutexEntry.mutex_batch false) Committed /\
      row request (Observation.RequestPut job) /\ batch_event run begin pid sid (begin_put_batch (Input.task_kind job)) Committed /\
      row put (Observation.Enqueue job na nb) /\ batch_event run publish pid sid (publish_batch (Input.task_kind job) 1) Committed /\
      scan_regs out rb cfg i pid j previous /\ role_snapshot ep b rb cfg actors tasks None after /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (publish_return k out)) (at_state run u).

Theorem guard_put_dispatch points program call run born stop pid parent ep b k rb cfg i actors tasks conf records row :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> put_segment run stop pid parent ep b k rb cfg i actors tasks conf records row ->
  put_dispatch run born stop pid parent ep b k rb cfg i actors tasks conf records row (fun _ _ => True).
Proof.
  intros Linked Exec Healthy End Segment q base j job te prev J Match Job Owner Kept Pointer Q _ Frame Request.
  destruct (bounded_put_request _ _ _ _ q stop _ _ _ _ _ k te _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Frame Request)
    as (sid & lock & read & t & held & index & L & T & Lock & Read & Held & Semid & Guard).
  destruct (Segment t held j job te prev sid index lock read J Match Job Owner Kept Pointer
    ltac:(lia) ltac:(lia) Lock Read Held Semid Guard)
    as (request & begin & put & publish & na & nb & u & reg & fresh & R & P & U & Post).
  exists sid,lock,request,begin,put,publish,na,nb,u,reg,fresh.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. exact (conj I (conj Lock Post)).
Qed.

Theorem deadline_producer_loop points program call run born stop pid parent ep b k rb cfg i ms actors tasks accepted conf records row invariant :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  private_deadline run pid stop -> cfg <> b -> is_call_cont k ->
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  let cont := role_cont k rb cfg i ms pid true in
  plan_stable run pid born invariant -> put_dispatch run born (S stop) pid parent ep b cont rb cfg i actors tasks conf records row invariant ->
  forall n base te start prev, (born <= n <= stop)%nat -> 0 <= start <= Zlength (assignments conf records) ->
  invariant n (remaining_plan conf records i start) ->
  role_snapshot ep b rb cfg actors tasks None base -> scan_regs te rb cfg i pid start prev ->
  at_control pid parent ep b (m_dry base) (scan_at cont te) (at_state run n) ->
  exists finish after history, (n <= finish <= stop)%nat /\ role_snapshot ep b rb cfg actors tasks None after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run finish) /\
    invariant finish [] /\
    producer_steps run pid row (Znth i actors) n prev (remaining_plan conf records i start) finish history.
Proof.
  intros Linked Exec Healthy End Cfg Call Index Count Prefix cont Stable Segment.
  destruct (assignment_bounds _ _ _ _ _ Prefix) as (Size & Valid & Stored).
  pose proof (proj2 (parsed_delays_in_range _ _ _ _ _ _ Prefix Index)) as Delay.
  assert (Clock : forall s t, (s <= t)%nat -> run_time run s <= run_time run t)
    by (intros s t; exact (ProductionProgress.execution_clock_monotone _ _ _ _ _ _ Exec)).
  assert (Length : Zlength tasks = Zlength (assignments conf records)) by
    (apply (f_equal (@Zlength val)) in Stored; now rewrite !Zlength_map in Stored).
  intros n base te start prev. set (owners := assignments conf records) in *.
  remember (Z.to_nat (Zlength owners - start)) as fuel eqn:Fuel. revert start n base te prev Fuel.
  induction fuel as [fuel IH] using lt_wf_ind. intros start n base te prev Fuel Time Range Credit Snapshot Regs At.
  pose proof (role_task_loads _ _ _ _ _ _ _ _ _ Snapshot Stored) as Loads.
  destruct (producer_scan_path program cont rb cfg i pid prev owners start te Linked Size Valid ltac:(lia) Range Regs)
    as (j & out & First & Cursor & Task & Path).
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy (proj2 Time) End
    (task_loads_refresh _ _ _ _ Cfg Loads) Path At) as (s & S & Scan & Scanned).
  pose proof (scan_plan _ _ _ _ _ i start j Prefix ltac:(lia) First) as Plan. fold owners in Plan.
  unfold scan_result in Scanned. destruct First as (J & _ & Hit).
  destruct (Z.ltb j (Zlength owners)) eqn:Test.
  - apply Z.ltb_lt in Test. destruct Plan as (Plan & Match). specialize (Task Test). specialize (Hit Test).
    assert (Owner : assigned_index (Input.pa_count conf) (Znth j (Input.tasks records)) = i).
    { unfold owners, assignments in Hit, Test. rewrite Zlength_map in Test. rewrite Znth_map in Hit by lia. exact Hit. }
    destruct (deadline_matched_request _ _ _ _ s stop _ _ _ _ _ cont _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia)
      End Cfg Index Count Delay Snapshot Cursor Task Scanned) as (q & stack & Q & Quiet & Wait & Frame & Request).
    rewrite Plan in Credit. pose proof (Stable n q _ ltac:(lia)
      (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Scan) Quiet) Credit) as Due.
    destruct (request_keeps_cursor _ _ _ _ _ _ _ (Znth i actors) Cursor Task) as (Kept & Pointer).
    destruct (Segment q stack j _ _ prev ltac:(lia) Match eq_refl Owner Kept Pointer ltac:(lia) Due Frame Request)
      as (sid & lock & request & begin & put & publish & na & nb & u & reg & fresh & L & R & P & U & Tail & Lock & Req & Begin & Put & Publish & Saved & Fresh & Return).
    destruct (publish_resume_path (globalenv program) cont reg rb cfg i pid j prev ltac:(lia) Saved) as (Advanced & Resume).
    destruct (progress_path _ _ _ _ _ _ u _ _ _ _ _ (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) ltac:(cbn; lia) Resume Return)
      as (next & Next & CutN & More & Ready).
    destruct (IH (Z.to_nat (Zlength owners - (j+1))) ltac:(lia) (j+1) next fresh _ true eq_refl ltac:(lia) ltac:(lia)
      (Stable u next _ ltac:(lia) (quiet_private _ _ _ _ More) Tail) Fresh Advanced Ready)
      as (finish & after & history & Finish & After & Done & Final & Steps).
    rewrite Plan. exists finish, after. eexists. split; [lia|]. refine (conj After (conj Done (conj Final _))).
    eapply ProducerStep with (lock := lock) (begin := begin) (next := next) (sid := sid)
      (request := request) (put := put) (publish := publish) (na := na) (nb := nb);
      [lia|lia|lia| |exact Lock|exact Req|exact Begin|exact Put|exact Publish|exact Steps].
    intro TruePrev. specialize (Wait TruePrev). pose proof (Clock n s ltac:(lia)). pose proof (Clock q request ltac:(lia)). lia.
  - rewrite Plan in Credit |- *. destruct (progress_path _ _ _ _ _ _ s _ _ _ _ _ (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End) ltac:(cbn; lia)
      (producer_done_path _ k rb cfg i ms pid out Call) Scanned) as (finish & Finish & CutF & Tail & Done).
    exists finish, base, []. split; [lia|]. refine (conj Snapshot (conj Done (conj _ _))).
    + exact (Stable n finish [] ltac:(lia) (quiet_private _ _ _ _ (span_join _ _ _ _ _ Scan Tail)) Credit).
    + constructor. lia.
Qed.

Theorem dispatched_producer_loop points program call run born stop pid parent ep b k rb cfg i ms actors tasks accepted conf records row invariant :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> cfg <> b -> is_call_cont k ->
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  let cont := role_cont k rb cfg i ms pid true in
  plan_stable run pid born invariant -> put_dispatch run born stop pid parent ep b cont rb cfg i actors tasks conf records row invariant ->
  forall n base te start prev, (born <= n <= stop)%nat -> 0 <= start <= Zlength (assignments conf records) ->
  invariant n (remaining_plan conf records i start) ->
  role_snapshot ep b rb cfg actors tasks None base -> scan_regs te rb cfg i pid start prev ->
  at_control pid parent ep b (m_dry base) (scan_at cont te) (at_state run n) ->
  exists finish after history, (n <= finish < stop)%nat /\ role_snapshot ep b rb cfg actors tasks None after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run finish) /\
    invariant finish [] /\
    producer_steps run pid row (Znth i actors) n prev (remaining_plan conf records i start) finish history.
Proof.
  intros Linked Exec Healthy End Cfg Call Index Count Prefix cont Stable Segment.
  assert (Extend : put_dispatch run born (S stop) pid parent ep b cont rb cfg i actors tasks conf records row invariant).
  { intros q base j job te prev J Match Job Owner Regs Task Time Due Snap At.
    assert (q <> stop) by (intro Eq; subst q; apply End; eapply control_running; exact At).
    destruct (Segment q base j job te prev J Match Job Owner Regs Task ltac:(lia) Due Snap At)
      as (sid & lock & request & begin & put & publish & na & nb & u & reg & fresh & L & R & P & U & Post).
    exists sid,lock,request,begin,put,publish,na,nb,u,reg,fresh.
    split; [exact L|]. split; [exact R|]. split; [exact P|]. split; [lia|exact Post]. }
  intros n base te start prev Time Range Credit Snapshot Regs At.
  destruct (deadline_producer_loop _ _ _ _ born stop pid parent ep b k rb cfg i ms actors tasks accepted conf records row invariant
    Linked Exec Healthy (or_introl End) Cfg Call Index Count Prefix Stable Extend n base te start prev Time Range Credit Snapshot Regs At)
    as (finish & after & history & Finish & Fresh & Done & Post).
  assert (finish <> stop) by (intro Eq; subst finish; apply End; eapply control_running; exact Done).
  exists finish,after,history. split; [lia|exact (conj Fresh (conj Done Post))].
Qed.

Theorem bounded_producer_loop points program call run stop pid parent ep b k rb cfg i ms actors tasks accepted conf records row :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> cfg <> b -> is_call_cont k ->
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  let cont := role_cont k rb cfg i ms pid true in
  put_segment run stop pid parent ep b cont rb cfg i actors tasks conf records row ->
  forall n base te start prev, (n <= stop)%nat -> 0 <= start <= Zlength (assignments conf records) ->
  role_snapshot ep b rb cfg actors tasks None base -> scan_regs te rb cfg i pid start prev ->
  at_control pid parent ep b (m_dry base) (scan_at cont te) (at_state run n) ->
  exists finish after history, (n <= finish < stop)%nat /\ role_snapshot ep b rb cfg actors tasks None after /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run finish) /\
    producer_steps run pid row (Znth i actors) n prev (remaining_plan conf records i start) finish history.
Proof.
  intros Linked Exec Healthy End Cfg Call Index Count Prefix cont Segment.
  intros n base te start prev Time Range Snap Regs At. destruct (dispatched_producer_loop _ _ _ _ 0%nat stop pid parent ep b k rb cfg i ms _ _ _ _ _ row
    (fun _ _ => True) Linked Exec Healthy End Cfg Call Index Count Prefix (fun _ _ _ _ _ _ => I)
    (guard_put_dispatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy End Segment) n base te start prev ltac:(lia) Range I Snap Regs At)
    as (finish & after & history & T & Saved & Done & _ & Steps).
  exists finish,after,history. exact (conj T (conj Saved (conj Done Steps))).
Qed.

Definition producer_end run pid a exit reap :=
  [stamp (key a) (Z.pos pid) (run_time run exit) (Observation.Exit 0);
   stamp (key a) (Z.pos pid) (run_time run reap) (Observation.Reaped 0)].

(* A delay is owed only when there is another owned task, never on exit. *)
Theorem producer_steps_history program ext call run pid row a n prev plan finish history exit reap :
  execution program ext call run -> producer_steps run pid row a n prev plan finish history ->
  (finish <= exit <= reap)%nat -> forall earliest,
  earliest <= run_time run n + (if prev then match plan with [] => 0 | _ => Observation.nanos (work_ms a) end else 0) ->
  Observation.producer_history (key a) (Z.pos pid) (ConfigActors.actor_delay a) earliest plan
    (history ++ producer_end run pid a exit reap).
Proof.
  intros Exec Steps Limit.
  assert (Clock : forall s t, (s <= t)%nat -> run_time run s <= run_time run t)
    by (intros s t; exact (ProductionProgress.execution_clock_monotone _ _ _ _ _ _ Exec)).
  induction Steps as [n prev finish Time|n prev job rest finish history lock request begin put publish next sid na nb
    L R P Delay Lock Req Begin Put Publish Steps IH]; intros earliest Due.
  - apply Observation.ProducerFinishes. pose proof (Clock n exit ltac:(lia)). destruct prev; lia.
  - assert (Ready : earliest <= run_time run request).
    { destruct prev; [specialize (Delay eq_refl); unfold WorkerDelay.ns_ms in Delay; unfold Observation.nanos in Due|
        pose proof (Clock n request ltac:(lia))]; lia. }
    cbn [app]. destruct rest as [|job' tail].
    + inversion Steps; subst. now apply Observation.ProducerPutsLast.
    + apply Observation.ProducerContinues; [exact Ready|]. apply IH; [exact Limit|].
      pose proof (Clock publish next ltac:(lia)). unfold work_ms. lia.
Qed.
