From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProductionLifetime ProcessCore ProcessMutex ProductionBalanceScan ProductionBalances ProductionCommitSpan
  ProductionConsumerSearch ProductionControl ProductionExecution ProductionHeldEntry ProductionHeldProducer ProductionHeldPut
  ProductionMutexInterval ProductionOwnerInduction ProductionPrivateSteps ProductionProducerHistory ProductionProducerLoop
  ProductionProducerPlan ProductionProducerPublish ProductionProducerRecord ProductionProducerRequest ProductionProducerScan
  ProductionPublicImage ProductionPublicScan ProductionQueueImage ProductionQueueReplay ProductionRoleEntry ProductionRound
  ProductionSemop ProductionTaskLoads ProductionTraceBudget ProductionTraceCall ProductionWorkerBound SysV.
From SemFlow Require ConfigActors ConfigReadPrefix ConfigTask Input ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition search_plan run start plan pid target n jobs :=
  (n <= target)%nat /\ producer_balance run start plan pid n jobs.

Lemma balance_stable run start plan pid born : (start <= born)%nat ->
  plan_stable run pid born (producer_balance run start plan pid).
Proof.
  intros Born n t jobs Time Quiet Credit. unfold producer_balance.
  now rewrite (balance_quiet run start plan pid n t ltac:(lia) Quiet).
Qed.

Lemma search_stable run start plan pid target born sid ac : (start <= born)%nat ->
  batch_event run target pid sid ac Committed -> plan_stable run pid born (search_plan run start plan pid target).
Proof.
  intros Born Event n t jobs Time Quiet (Earlier & Credit). split.
  - exact (quiet_before_commit _ _ _ _ _ _ _ Earlier Quiet Event).
  - unfold producer_balance. now rewrite (balance_quiet run start plan pid n t ltac:(lia) Quiet).
Qed.

(* If neither lock has supplied the target result yet, this entire
   iteration lies before the target, including the return from publish. *)
Theorem frontier_searching_dispatch points program call run born pid parent ep b k rb cfg cell actors tasks conf records
    start horizon plan target sid prior :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> cfg <> b ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  (start <= born)%nat -> (target <= horizon)%nat -> In pid (participants plan) ->
  public_interval program b cfg tasks run start horizon -> commit_frontier program run b cfg sid conf records tasks start horizon plan target pid prior ->
  worker_boundary run pid target ->
  accounted_interval program run b cfg sid conf records tasks start prior (balances run start plan) ->
  put_dispatch run born (S target) pid parent ep b k rb cfg cell actors tasks conf records (producer_row run pid b cfg cell tasks conf)
    (producer_balance run start plan pid).
Proof.
  intros Linked Exec Healthy Valid Cfg Index Size Prefix Born Limit Member Interval Query Event Scan
    n base r job te prev J Match Job Owner Regs Task Time Grant Snap At.
  destruct (assignment_bounds _ _ _ _ _ Prefix) as (TaskLimit & _ & Stored).
  apply (f_equal (@Zlength val)) in Stored. rewrite !Zlength_map in Stored.
  pose proof (assigned_entry_lane _ _ _ _ _ cell r job Prefix ltac:(lia) J Match Owner) as Lane.
  destruct (role_snapshot_frame _ _ _ _ _ _ _ _ true Snap eq_refl) as (actual & P & Frame & Own & _).
  pose proof (conj Snap (proj2 (proj2 Frame base Own))) as Saved.
  assert (Deadline : private_deadline run pid target) by (right; exact Event).
  pose proof (proj1 Query) as PriorBound.
  destruct (deadline_producer_stages points program call run conf records tasks b actual pid parent ep n target base k te rb cfg cell
    actors r job prev Linked Exec Healthy Valid ltac:(lia) Deadline Cfg Index Size J ltac:(lia) Match Owner Lane Regs Task Saved At)
    as (lock & L & Wait & Lock & Continue).
  change (balance run start plan pid n = task_rows job ++ producer_tail conf records cell r) in Grant.
  pose proof (eq_trans (balance_private run start plan pid n lock ltac:(lia) Wait) Grant) as Here.
  assert (Covered : (lock < prior)%nat).
  { destruct (Nat.eq_dec lock target) as [->|Other]; [exact (proj1 (proj1 (proj2 Query) _ _ Lock AcquireLock))|lia]. }
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ lock _ _ _ Linked Exec Scan ltac:(lia) AcquireLock Lock)
    as (Eq & _ & aa & ab & init & index & _ & Free & _ & old & paid & _ & Book). subst actual.
  destruct (balance_available _ _ _ _ _ _ Member Here) as (rest & Move). rewrite <- app_assoc in Move.
  destruct (Nat.eq_dec lock target) as [->|Other].
  { exfalso. destruct (frontier_acquired (target:=target) Exec Interval ltac:(lia) Query Lock AcquireLock)
      as (Included & Missing & stop & Bound & End & Strict & Through). apply Missing. intros u v xs j queue used Pool Public Image Ledger.
    destruct (Continue stop (proj1 Bound) End u v xs j used rest queue Pool (rebook _ _ _ _ _ _ _ Ledger Move)
      ltac:(intros z e Bz; apply (proj1 Interval); lia))
      as (request & last & R & B & _ & Unlock & Section & Transfer & _).
    assert (last < horizon)%nat by (destruct (Nat.eq_dec last stop) as [->|Ne];
      [apply Strict; eapply action_running; [exact Exec|exact (proj1 Unlock)]|lia]).
    right. exists last,unlock_batch,u,v,xs,(j+1),queue. split; [lia|].
    refine (conj Member (conj Unlock (conj Section (conj _ (conj Image _))))).
    - apply Transfer; [eapply public_slice; [exact Interval|lia|lia]|exact Public].
    - rewrite Here. apply settled_request. }
  destruct (Continue target ltac:(lia) Deadline aa ab init index paid rest old Free (rebook _ _ _ _ _ _ _ Book Move)
    ltac:(intros z e T; apply (proj1 Interval); lia)) as (request & last & R & B & (Req & _) & Unlock & Section & _ & Resume).
  pose proof (frontier_earlier (first:=lock) (last:=last) Exec Interval Query ltac:(lia) ltac:(lia) Lock AcquireLock Free Section Unlock ReleaseUnlock) as Prior.
  destruct (Resume target Prior Deadline) as (first & Later & Span & Begin & Write).
  pose proof (requested_balance run start plan pid n lock last first sid job (producer_tail conf records cell r)
    ltac:(lia) ltac:(lia) Grant Wait Lock (proj1 (proj2 Section)) Unlock Span) as AtPut.
  destruct (balance_available _ _ _ _ _ _ Member AtPut) as (pending & Pay).
  cbn [app] in Pay. rewrite <- app_assoc in Pay.
  pose proof (public_slice _ _ _ _ _ _ _ first horizon Interval ltac:(lia) ltac:(lia)) as Window.
  destruct (Nat.eq_dec first target) as [->|Distinct].
  { exfalso. destruct (frontier_acquired (target:=target) Exec Interval ltac:(lia) Query Begin (AcquirePut _))
      as (Included & Missing & stop & Bound & End & Strict & Through). apply Missing. intros u v xs j queue used Pool Public Image Ledger.
    destruct (Write stop horizon Bound End (fun H _ _ => Strict H) u v xs j used pending queue Pool Public Window Image (rebook _ _ _ _ _ _ _ Ledger Pay))
      as (event & publish & na & nb & E & T & LimitP & (Row & _) & Publish & Put & Project & _ & Rep & _).
    right. exists publish,(publish_batch (Input.task_kind job) 1),na,nb,(xs ++ [queued_task conf tasks r job]),(j+1),(enqueue queue job).
    split; [lia|]. refine (conj Member (conj Publish (conj Put (conj Project (conj Rep _))))).
    rewrite AtPut. apply settled_put. split; [exact Begin|]. exists event,cell. exact (conj E Row). }
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) (AcquirePut _) Begin)
    as (_ & _ & xa & xb & live & i & _ & Pool & Public & queue & used & Image & Ledger).
  destruct (Write target horizon ltac:(lia) Deadline
    ltac:(intros _ Quiet Commit; exfalso; exact (frontier_release (first:=first) Exec Interval Query ltac:(lia)
      Begin (AcquirePut _) Pool Quiet Commit (ReleasePublish _ _))) xa xb live i used pending queue Pool Public Window Image
    (rebook _ _ _ _ _ _ _ Ledger Pay)) as (event & publish & na & nb & E & T & LimitP & (Row & _) & Publish & Put & _ & _ & _ & _ & _ & ExitAt).
  pose proof (frontier_earlier (first:=first) (last:=publish) Exec Interval Query ltac:(lia) ltac:(lia) Begin (AcquirePut _) Pool Put Publish (ReleasePublish _ _)) as Done.
  destruct (ExitAt target Done Deadline) as (t & U & Exit & regs & after & Keep & (Next & _) & Return).
  exists sid,lock,request,first,event,publish,(Z.to_nat na),(Z.to_nat nb),t,regs,after.
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split.
  - unfold producer_balance. rewrite (balance_private _ start _ _ (S publish) t ltac:(lia) Exit),
      (balance_commit _ start _ _ publish _ _ ltac:(lia) Publish),
      (balance_held _ start _ _ first publish _ _ ltac:(lia) (AcquirePut _) Begin (proj1 (proj2 Put))), AtPut.
    destruct (Input.task_kind job); reflexivity.
  - exact (conj Lock (conj Req (conj Begin (conj Row (conj Publish (conj Keep (conj Next Return))))))).
Qed.

Theorem deadline_searching_dispatch points program call run born pid parent ep b k rb cfg cell actors tasks conf records
    start horizon plan target sid ac :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> cfg <> b ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  (start <= born)%nat -> (target < horizon)%nat -> In pid (participants plan) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  ~ target_owner program run b cfg sid conf records tasks start horizon plan target pid ->
  put_dispatch run born (S target) pid parent ep b k rb cfg cell actors tasks conf records (producer_row run pid b cfg cell tasks conf)
    (search_plan run start plan pid target).
Proof.
  intros Linked Exec Healthy Valid Cfg Index Size Prefix Born Limit Member Interval Acquire Event Scan Missing.
  intros n base r job te prev J Match Job Owner Regs Task Time (Earlier & Grant) Snap At.
  destruct (frontier_searching_dispatch points program call run born pid parent ep b k rb cfg cell actors tasks conf records
    start horizon plan target sid (S target) Linked Exec Healthy Valid Cfg Index Size Prefix Born ltac:(lia) Member Interval
    (owner_frontier _ _ _ _ _ _ _ _ _ _ _ _ _ _ Limit Acquire Event Missing) (commit_boundary _ _ _ _ (proj1 Event)) Scan
    n base r job te prev J Match Job Owner Regs Task Time Grant Snap At)
    as (id & lock & request & begin & put & publish & na & nb & u & reg & fresh & L & R & P & U & Post & Rest).
  exists id,lock,request,begin,put,publish,na,nb,u,reg,fresh.
  refine (conj L (conj R (conj P (conj U (conj _ Rest))))). split; [lia|exact Post].
Qed.

Theorem searching_dispatch points program call run born stop pid parent ep b k rb cfg cell actors tasks conf records
    start horizon plan target sid ac :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> ~ running_at pid (at_state run stop) -> cfg <> b ->
  0 <= cell < Zlength actors -> Zlength actors <= 32 ->
  ConfigReadPrefix.prefix_matches (Input.lex [] (input_image call)) (ConfigReadPrefix.AfterHeader conf records actors tasks) ->
  (start <= born)%nat -> (target < stop <= horizon)%nat -> In pid (participants plan) ->
  public_interval program b cfg tasks run start horizon -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  accounted_interval program run b cfg sid conf records tasks start (S target) (balances run start plan) ->
  ~ target_owner program run b cfg sid conf records tasks start horizon plan target pid ->
  put_dispatch run born stop pid parent ep b k rb cfg cell actors tasks conf records (producer_row run pid b cfg cell tasks conf)
    (search_plan run start plan pid target).
Proof.
  intros Linked Exec Healthy Valid End Cfg Index Size Prefix Born Limit Member Interval Acquire Event Scan Missing
    n base r job te prev J Match Job Owner Regs Task Time (Earlier & Grant) Snap At.
  destruct (deadline_searching_dispatch points program call run born pid parent ep b k rb cfg cell actors tasks conf records
    start horizon plan target sid ac Linked Exec Healthy Valid Cfg Index Size Prefix Born ltac:(lia) Member Interval Acquire Event
    Scan Missing n base r job te prev J Match Job Owner Regs Task ltac:(lia) (conj Earlier Grant) Snap At)
    as (id & lock & request & begin & put & publish & na & nb & u & reg & fresh & L & R & P & U & Post).
  exists id,lock,request,begin,put,publish,na,nb,u,reg,fresh.
  split; [exact L|]. split; [exact R|]. split; [exact P|]. split; [lia|exact Post].
Qed.
