From Coq Require Import Classical_Prop Lia List ZArith.
From SemFlow Require Import ProductionLifetime ProductionHeldResume ProductionMutexSchedule ProductionPermitInterval ProductionSections ProductionWorkerBase.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBalanceScan ProductionBalances ProductionBufferAppend
  ProductionCommitSpan ProductionConsumerBegin ProductionConsumerLoop ProductionConsumerOwner ProductionControl
  ProductionCritical ProductionExecution ProductionGetLabels ProductionHeldClose ProductionHeldEntry ProductionHeldLoop
  ProductionMutexInterval ProductionOwnerInduction ProductionPrivateSteps ProductionPublicImage ProductionPublicScan
  ProductionConsumerStart ProductionHeldConsumer ProductionQueueReplay ProductionRoleEntry ProductionRoleHead
  ProductionRound ProductionSemop ProductionTraceBudget ProductionTraceFields ProductionWorkerBound ProductionWorkerRole SysV.
From SemFlow Require ConfigActors Input ProductionComposition ProductionDiagnostics ProgramLink WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation work a := (Input.work_ms (ConfigActors.actor_delay a)).

(* The earlier acquisitions use the prefix scan. The target itself must
   work for the particular pool and booking supplied by owner_step. *)
Definition target_owner program run b cfg sid conf records tasks start horizon plan target pid :=
  forall na nb live i q paid, free_pool conf tasks (at_state run target) b sid na nb live i ->
    public_at program b cfg tasks run target -> represents conf tasks live q ->
    booked conf records i paid (balances run start plan target) q ->
    owner_result program run b cfg sid conf tasks start horizon plan target pid na nb live i q.

(* Only the prefix strictly before the selected commit is needed to
   classify it. The same search also proves the full owner contract when
   the selected acquire has already been included in the scan. *)
Definition commit_frontier program run b cfg sid conf records tasks start horizon plan target pid prior :=
  (target <= prior <= horizon)%nat /\
  (forall actual batch, batch_event run target pid actual batch Committed -> acquire_batch batch ->
    (target < prior)%nat /\ ~ target_owner program run b cfg sid conf records tasks start horizon plan target pid) /\
  (forall actual batch, batch_event run target pid actual batch Committed -> release_batch batch ->
    ~ holds (host_of (at_state run target)) pid).

Lemma owner_frontier program run b cfg sid conf records tasks start horizon plan target pid ac :
  (target < horizon)%nat -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  ~ target_owner program run b cfg sid conf records tasks start horizon plan target pid ->
  commit_frontier program run b cfg sid conf records tasks start horizon plan target pid (S target).
Proof.
  intros Bound Acquire [Event _] Missing. split; [lia|]. split.
  - intros. split; [lia|exact Missing].
  - intros actual batch [At _] Rel. assert (batch = ac) as -> by congruence. destruct Acquire; inversion Rel.
Qed.

Lemma frontier_acquired {points program call run b cfg sid conf records tasks start horizon plan target pid prior actual batch} :
  execution program (linux points) call run -> public_interval program b cfg tasks run start horizon ->
  (start <= target)%nat -> commit_frontier program run b cfg sid conf records tasks start horizon plan target pid prior ->
  batch_event run target pid actual batch Committed -> acquire_batch batch ->
  (target < prior)%nat /\ ~ target_owner program run b cfg sid conf records tasks start horizon plan target pid /\
  exists stop, (target < stop <= horizon)%nat /\ private_deadline run pid stop /\
    (running_at pid (at_state run stop) -> (stop < horizon)%nat) /\
    forall j, (target < j <= stop)%nat -> running_at pid (at_state run j) ->
      (j < horizon)%nat /\ public_interval program b cfg tasks run target (S j).
Proof.
  intros Exec Interval Time (Range & Test & _) Event Acquire.
  destruct (Test _ _ Event Acquire) as [Earlier Missing]. split; [exact Earlier|]. split; [exact Missing|].
  destruct (deadline_owner _ _ _ _ target horizon pid Exec) as [Quiet|(stop & Bound & End & Strict)].
  { exfalso. apply Missing. intros. now left. }
  exists stop. split; [exact Bound|]. split; [exact End|]. split; [exact Strict|].
  intros j J Running. assert (j < horizon)%nat by (destruct (Nat.eq_dec j stop) as [->|Ne]; [now apply Strict|lia]).
  split; [lia|eapply public_slice; [exact Interval|lia|lia]].
Qed.

Lemma frontier_release {points program call run b cfg sid conf records tasks start horizon plan target pid prior
    first acquire na nb live i rel} :
  execution program (linux points) call run -> public_interval program b cfg tasks run start horizon ->
  commit_frontier program run b cfg sid conf records tasks start horizon plan target pid prior ->
  (start <= first < target)%nat -> batch_event run first pid sid acquire Committed -> acquire_batch acquire ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> permit_interval run (Some pid) (S first) target ->
  batch_event run target pid sid rel Committed -> release_batch rel -> False.
Proof.
  intros Exec Interval (Bound & _ & Test) Time Begin Acquire (Attached & Live & _) Quiet Event Release.
  destruct (critical_prefix _ _ _ _ _ _ _ _ _ _ Exec (proj2 Time) Attached Live Acquire Begin
    ltac:(intros t e B; apply (proj1 Interval); lia) Quiet) as (_ & _ & _ & Held).
  apply (Test _ _ Event Release). apply (holds_iff _ _ _ _ (proj1 Held)). reflexivity.
Qed.

Lemma frontier_earlier {points program call run b cfg sid conf records tasks start horizon plan target pid prior
    first last acquire na nb live i xa xb out index rel} :
  execution program (linux points) call run -> public_interval program b cfg tasks run start horizon ->
  commit_frontier program run b cfg sid conf records tasks start horizon plan target pid prior ->
  (start <= first < target)%nat -> (last <= target)%nat ->
  batch_event run first pid sid acquire Committed -> acquire_batch acquire -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  section run pid b sid conf tasks first last na nb live i xa xb out index ->
  batch_event run last pid sid rel Committed -> release_batch rel -> (last < target)%nat.
Proof.
  intros Exec Interval Query Time Bound Begin Acquire Free (_ & Quiet & _) Release Rel.
  destruct (Nat.lt_trichotomy last target) as [Done|[->|Later]]; [exact Done| |].
  - exfalso. exact (frontier_release Exec Interval Query Time Begin Acquire Free Quiet Release Rel).
  - lia.
Qed.

Definition before_return run pid parent ep b k born target :=
  forall finish dry, (born <= finish <= target)%nat ->
    ~ at_control pid parent ep b dry (Returnstate (Vint Int.zero) k) (at_state run finish).

Theorem frontier_consumer_loop_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target n base regs prior :
  let a := Znth cell actors in let typ := lane a in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (start <= born <= n)%nat -> (n <= target <= horizon)%nat ->
  is_call_cont k ->
  x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  In pid (participants plan) -> get_labels run b sid conf records tasks horizon (taken_at plan) ->
  public_interval program b cfg tasks run start horizon -> commit_frontier program run b cfg sid conf records tasks start horizon plan target pid prior ->
  worker_boundary run pid target ->
  owner_path program run b cfg sid conf records tasks start prior plan ->
  accounted_interval program run b cfg sid conf records tasks start prior (balances run start plan) ->
  before_return run pid parent ep b k born target ->
  consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid n base regs -> balance run start plan pid n = [] ->
  False.
Proof.
  intros a typ Linked Exec Healthy Valid Born Time Caller Apart Private Index Size Range Member Labels
    Interval Query Batch Past Scan Before Head Ready.
  assert (Deadline : private_deadline run pid target) by (right; exact Batch).
  pose proof (proj1 Query) as PriorBound.
  remember (target - n)%nat as fuel. revert n base regs Born Time Head Ready Heqfuel.
  induction fuel as [fuel IH] using lt_wf_ind. intros n base regs Born Time Head Ready Fuel.
  destruct (deadline_consumer_begin _ _ _ _ n target _ _ _ _ base k regs _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) Deadline Apart Head)
    as (first & Order & Event & Pre & Reserve).
  pose proof (eq_trans (balance_private run start plan pid n first ltac:(lia) Pre) Ready) as Credit.
  destruct (Nat.eq_dec first target) as [->|Earlier].
  { destruct (frontier_acquired (target:=target) Exec Interval ltac:(lia) Query Event (AcquireGet typ))
      as (Included & Missing & stop & Bound & End & Strict & Through). apply Missing.
    intros na nb live i q paid Free Public Rep Book.
    destruct (Reserve stop (proj1 Bound) End) as (t & T & Span & jm & te & Reserved).
    exact (deadline_get_owner points program call run conf records tasks b sid pid parent ep target t stop na nb live i jm k te
      rb cfg cell actors x q paid start horizon plan Linked Exec Healthy Valid T (proj2 Bound) End Through Caller Apart Private
      Index Size Range Event Span Reserved Member Credit Labels Free Public
      (public_slice _ _ _ _ _ _ _ target stop Interval ltac:(lia) ltac:(lia)) Rep Book). }
  destruct (Reserve target ltac:(lia) Deadline) as (t & T & Span & jm & te & Reserved).
  pose proof (public_slice _ _ _ _ _ _ _ first target Interval ltac:(lia) ltac:(lia)) as Window.
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) (AcquireGet typ) Event)
    as (_ & _ & na & nb & live & i & Steps & Free & (bytes & common & State) & q & paid & Rep & Book).
  destruct (Z.eq_dec (lane_count (lane_bit typ) na nb) 0) as [Empty|Nonempty].
  { destruct (deadline_held_empty_get points program call run conf tasks b sid pid parent ep first t target na nb live i
      jm k te rb cfg cell a actors x bytes common Linked Exec Healthy ltac:(lia) Deadline Caller Apart Event Span Reserved
      Free State Window Empty) as (last & Later & Unlock & Section & _ & _ & Leave).
    pose proof (frontier_earlier (first:=first) (last:=last) Exec Interval Query ltac:(lia) ltac:(lia) Event (AcquireGet typ) Free Section Unlock ReleaseUnlock) as Prior.
    destruct (Leave target Prior Deadline) as (finish & dry & Limit & Quiet & Returned).
    exact (False_ind _ (Before finish dry ltac:(lia) Returned)). }
  assert (Positive : 0 < lane_count (lane_bit typ) na nb).
  { destruct (proj2 (proj2 Free)) as (raw & old & m & v & Map & Import & _).
    destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as ((((( _ & A & B & _) & _) & _) & _) & _).
    unfold lane_count in *. destruct (lane_bit typ); lia. }
  destruct (deadline_held_consumer_handoff points program call run conf records tasks b sid pid parent ep first t target na nb live i
    jm k te rb cfg cell actors x bytes common q paid _ Linked Exec Healthy Valid ltac:(lia) Deadline Private Index Size Range
    Event Span Reserved Free State Window Rep Book Positive)
    as (job & tail & out & get & release & G & B & _ & _ & Release & Pick & _ & _ & Take &
        _ & _ & _ & Continue).
  pose proof (frontier_earlier (first:=first) (last:=release) Exec Interval Query ltac:(lia) ltac:(lia) Event (AcquireGet typ) Free Take Release (ReleaseGet typ)) as Prior.
  pose proof (picked_balance _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ _ _ _ _ release _ _ Past ltac:(lia) ltac:(lia)
    Event Steps Free (ex_intro _ bytes (ex_intro _ common State)) Rep Book Pick (proj1 (proj2 Take)) Release) as Paid.
  destruct (Continue target Prior Deadline) as (lock & L & _ & Lock & Pause & Work).
  pose proof (eq_trans (balance_quiet run start plan pid (S release) lock ltac:(lia) Pause) Paid) as Funds.
  destruct (Nat.eq_dec lock target) as [->|EarlierLock].
  { destruct (frontier_acquired (target:=target) Exec Interval ltac:(lia) Query Lock AcquireLock)
      as (Included & Missing & stop & Bound & End & Strict & Through). apply Missing.
    intros u v xs j queue used Pool Public Image Ledger.
    destruct (balance_available _ _ _ _ _ _ Member Funds) as (rest & Move).
    destruct (Work stop (proj1 Bound) End u v xs j used rest queue Pool (rebook _ _ _ _ _ _ _ Ledger Move)
      ltac:(intros z e Range'; apply (proj1 Interval); lia))
      as (d & r & last & D & R & _ & _ & Unlock & Section & Transfer & _).
    destruct (Through last ltac:(lia) (action_running _ _ _ _ _ _ _ Exec (proj1 Unlock))) as (Limit & View).
    right. exists last,unlock_batch,u,v,xs,(j+2),queue. split; [lia|].
    refine (conj Member (conj Unlock (conj Section (conj (Transfer View Public) (conj Image _))))).
    rewrite Funds. apply settled_work. }
  destruct (funded_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ lock _ _ _ _ Linked Exec Scan ltac:(lia)
    AcquireLock Lock (balance_available _ _ _ _ _ _ Member Funds))
    as (_ & u & v & xs & j & queue & used & rest & Pool & _ & _ & Ledger).
  destruct (Work target ltac:(lia) Deadline u v xs j used rest queue Pool Ledger ltac:(intros z e Segment; apply (proj1 Interval); lia))
    as (d & r & last & D & R & _ & _ & Unlock & Section & _ & _ & _ & Leave).
  pose proof (frontier_earlier (first:=lock) (last:=last) Exec Interval Query ltac:(lia) ltac:(lia) Lock AcquireLock Pool Section Unlock ReleaseUnlock) as Done.
  destruct (Leave target Done Deadline) as (next & N & Gap & after & env & At).
  apply (IH (target - next)%nat ltac:(lia) next after env ltac:(lia) ltac:(lia) At); [|reflexivity].
  rewrite (balance_private run start plan pid (S last) next ltac:(lia) Gap),
    (balance_commit run start plan pid last _ _ ltac:(lia) Unlock),
    (balance_held run start plan pid lock last _ _ ltac:(lia) AcquireLock Lock (proj1 (proj2 Section))), Funds.
  reflexivity.
Qed.

Theorem deadline_consumer_loop_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target ac n base regs :
  let a := Znth cell actors in let typ := lane a in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (start <= born <= n)%nat -> (n <= target < horizon)%nat ->
  is_call_cont k ->
  x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  In pid (participants plan) -> get_labels run b sid conf records tasks horizon (taken_at plan) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  before_return run pid parent ep b k born target ->
  consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid n base regs -> balance run start plan pid n = [] ->
  target_owner program run b cfg sid conf records tasks start horizon plan target pid.
Proof.
  intros a typ Linked Exec Healthy Valid Born Time Caller Apart Private Index Size Range Member Labels
    Interval Acquire Batch Past Scan Before Head Ready. apply NNPP. intro Missing.
  pose proof (owner_frontier program run b cfg sid conf records tasks start horizon plan target pid ac
    ltac:(lia) Acquire Batch Missing) as Query.
  exact (frontier_consumer_loop_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target n base regs (S target)
    Linked Exec Healthy Valid
    Born ltac:(lia) Caller Apart Private Index Size Range Member Labels Interval
    Query (commit_boundary _ _ _ _ (proj1 Batch)) Past Scan Before Head Ready).
Qed.

Theorem consumer_loop_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target ac stop n base regs :
  let a := Znth cell actors in let typ := lane a in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (start <= born <= n)%nat -> (n <= target < stop)%nat ->
  (stop <= horizon)%nat -> ~ running_at pid (at_state run stop) -> is_call_cont k ->
  x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  In pid (participants plan) -> get_labels run b sid conf records tasks horizon (taken_at plan) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  before_return run pid parent ep b k born target ->
  consumer_at run pid parent ep b k rb cfg cell a x actors tasks sid n base regs -> balance run start plan pid n = [] ->
  target_owner program run b cfg sid conf records tasks start horizon plan target pid.
Proof.
  intros a typ Linked Exec Healthy Valid Born Time Bound End Caller Apart Private Index Size Range Member Labels
    Interval Acquire Batch Past Scan Before Head Ready.
  exact (deadline_consumer_loop_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target ac n base regs Linked Exec Healthy Valid Born ltac:(lia) Caller Apart Private Index Size Range
    Member Labels Interval Acquire Batch Past Scan Before Head Ready).
Qed.

Theorem frontier_consumer_request_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target n base prior :
  let a := Znth cell actors in let cont := role_cont k rb cfg cell (WorkerActorResources.actor_start a) pid false in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (start <= born <= n)%nat -> (n <= target <= horizon)%nat ->
  x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  In pid (participants plan) -> get_labels run b sid conf records tasks horizon (taken_at plan) ->
  public_interval program b cfg tasks run start horizon -> commit_frontier program run b cfg sid conf records tasks start horizon plan target pid prior ->
  worker_boundary run pid target ->
  owner_path program run b cfg sid conf records tasks start prior plan ->
  accounted_interval program run b cfg sid conf records tasks start prior (balances run start plan) ->
  before_return run pid parent ep b cont born target ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg cell a pid x) (at_state run n) ->
  balance run start plan pid n = [FirstGet (ConfigActors.actor_key a)] ->
  False.
Proof.
  intros a cont Linked Exec Healthy Valid Born Time Apart Private Index Size Range Member Labels
    Interval Query Batch Past Scan Before Snapshot At Ready.
  assert (Deadline : private_deadline run pid target) by (right; exact Batch).
  pose proof (proj1 Query) as PriorBound.
  destruct (deadline_held_first_request points program call run n target pid parent ep b base k rb cfg cell x actors tasks conf records
    Linked Exec Healthy Valid ltac:(lia) Deadline Apart Index Size Snapshot At) as (actual & first & B & Pre & Lock & Continue).
  pose proof (eq_trans (balance_private run start plan pid n first ltac:(lia) Pre) Ready) as Credit.
  assert (Covered : (first < prior)%nat).
  { destruct (Nat.eq_dec first target) as [->|Other]; [exact (proj1 (proj1 (proj2 Query) _ _ Lock AcquireLock))|lia]. }
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) AcquireLock Lock)
    as (Eq & _ & na & nb & live & i & _ & Free & _ & q & paid & Rep & Book).
  subst actual.
  destruct (balance_available _ _ _ _ _ _ Member Credit) as (rest & Move).
  destruct (Nat.eq_dec first target) as [->|Earlier].
  { destruct (frontier_acquired (target:=target) Exec Interval ltac:(lia) Query Lock AcquireLock)
      as (Included & Missing & stop & Bound & End & Strict & Through). apply Missing.
    intros u v xs j queue used Pool Public Image Ledger.
    destruct (Continue stop (proj1 Bound) End u v xs j used rest queue Pool (rebook _ _ _ _ _ _ _ Ledger Move)
      ltac:(intros z e Bz; apply (proj1 Interval); lia))
      as (request & last & O & N & _ & Unlock & Section & Transfer & _).
    destruct (Through last ltac:(lia) (action_running _ _ _ _ _ _ _ Exec (proj1 Unlock))) as (Limit & View).
    right. exists last,unlock_batch,u,v,xs,(j+1),queue. split; [lia|].
    refine (conj Member (conj Unlock (conj Section (conj _ (conj Image _))))).
    - exact (Transfer View Public).
    - rewrite Credit. apply settled_initial. }
  destruct (Continue target ltac:(lia) Deadline na nb live i paid rest q Free (rebook _ _ _ _ _ _ _ Book Move)
    ltac:(intros z e Range'; apply (proj1 Interval); lia))
    as (request & last & O & N & _ & Unlock & Section & _ & _ & _ & Leave).
  pose proof (frontier_earlier (first:=first) (last:=last) Exec Interval Query ltac:(lia) ltac:(lia) Lock AcquireLock Free Section Unlock ReleaseUnlock) as Prior.
  destruct (Leave target Prior Deadline) as (next & Later & Gap & after & te & Head).
  refine (frontier_consumer_loop_owner points program call run conf records tasks b sid pid parent ep cont rb cfg cell actors x
    start horizon plan born target next after te prior Linked Exec Healthy Valid ltac:(lia) ltac:(lia) I
    Apart Private Index Size Range Member Labels Interval Query Batch Past Scan Before Head _).
  rewrite (balance_private run start plan pid (S last) next ltac:(lia) Gap),
    (balance_commit run start plan pid last _ _ ltac:(lia) Unlock),
    (balance_held run start plan pid first last _ _ ltac:(lia) AcquireLock Lock (proj1 (proj2 Section))), Credit.
  reflexivity.
Qed.

Theorem deadline_consumer_request_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target ac n base :
  let a := Znth cell actors in let cont := role_cont k rb cfg cell (WorkerActorResources.actor_start a) pid false in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (start <= born <= n)%nat -> (n <= target < horizon)%nat ->
  x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  In pid (participants plan) -> get_labels run b sid conf records tasks horizon (taken_at plan) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  before_return run pid parent ep b cont born target ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg cell a pid x) (at_state run n) ->
  balance run start plan pid n = [FirstGet (ConfigActors.actor_key a)] ->
  target_owner program run b cfg sid conf records tasks start horizon plan target pid.
Proof.
  intros a cont Linked Exec Healthy Valid Born Time Apart Private Index Size Range Member Labels
    Interval Acquire Batch Past Scan Before Snapshot At Ready. apply NNPP. intro Missing.
  pose proof (owner_frontier program run b cfg sid conf records tasks start horizon plan target pid ac
    ltac:(lia) Acquire Batch Missing) as Query.
  exact (frontier_consumer_request_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target n base (S target)
    Linked Exec Healthy Valid
    Born ltac:(lia) Apart Private Index Size Range Member Labels Interval
    Query (commit_boundary _ _ _ _ (proj1 Batch)) Past Scan Before Snapshot At Ready).
Qed.

Theorem consumer_request_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target ac stop n base :
  let a := Znth cell actors in let cont := role_cont k rb cfg cell (WorkerActorResources.actor_start a) pid false in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (start <= born <= n)%nat -> (n <= target < stop)%nat ->
  (stop <= horizon)%nat -> ~ running_at pid (at_state run stop) -> x <> b -> public_pool program b cfg tasks pid x = None ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 -> 0 <= work a <= 3000 ->
  In pid (participants plan) -> get_labels run b sid conf records tasks horizon (taken_at plan) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  owner_path program run b cfg sid conf records tasks start (S target) plan ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  before_return run pid parent ep b cont born target ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg cell a pid x) (at_state run n) ->
  balance run start plan pid n = [FirstGet (ConfigActors.actor_key a)] ->
  target_owner program run b cfg sid conf records tasks start horizon plan target pid.
Proof.
  intros a cont Linked Exec Healthy Valid Born Time Bound End Apart Private Index Size Range Member Labels
    Interval Acquire Batch Past Scan Before Snapshot At Ready.
  exact (deadline_consumer_request_owner points program call run conf records tasks b sid pid parent ep k rb cfg cell actors x
    start horizon plan born target ac n base Linked Exec Healthy Valid Born ltac:(lia) Apart Private Index Size Range
    Member Labels Interval Acquire Batch Past Scan Before Snapshot At Ready).
Qed.
