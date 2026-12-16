From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBalanceScan ProductionBalances ProductionCommitSpan
  ProductionExecution ProductionHeldConsumer ProductionHeldLoop ProductionPrivateSteps ProductionPublicScan
  ProductionSemop ProductionTraceBudget SysV.
From SemFlow Require ConfigActors ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation key := ConfigActors.actor_key.

Definition payment run start plan pid last job :=
  balance run start plan pid (S last) = [DoneRow job; Again job].

(* The opening and the handoff use exactly the same history and queue. *)
Theorem scanned_get points program call run b cfg sid conf records tasks start stop plan born pid actual typ :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  accounted_interval program run b cfg sid conf records tasks start stop (balances run start plan) ->
  owner_path program run b cfg sid conf records tasks start stop plan -> (start <= born)%nat ->
  get_entry_pool program run born stop pid b cfg tasks actual conf records typ (payment run start plan pid).
Proof.
  intros Linked Exec Scan Owners Born first Time Event.
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) (AcquireGet typ) Event)
    as (Eq & Interval & a & d & xs & j & Steps & Free & (bytes & common & State) & q & paid & Rep & Ledger).
  subst actual. exists a,d,xs,j,bytes,common,q,paid,(balances run start plan first).
  refine (conj Free (conj State (conj Interval (conj Rep (conj Ledger _))))).
  intros last job tail Bounds Head Quiet End. unfold payment.
  eapply (picked_balance _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ _ _ _ _ last _ _ Owners);
    [lia|lia|exact Event|exact Steps|exact Free|now exists bytes,common|exact Rep|exact Ledger|exact Head|exact Quiet|exact End].
Qed.

(* Other processes may change the queue during the delay. Only this worker's
   grant at fork and the charge transferred at its own GET are needed. *)
Theorem scanned_consumer points program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records
    start sid plan :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  accounted_interval program run b cfg sid conf records tasks start stop (balances run start plan) ->
  owner_path program run b cfg sid conf records tasks start stop plan -> (start <= forked)%nat ->
  In child (participants plan) -> balance run start plan child (S forked) = [FirstGet (key (Znth cell actors))] ->
  consumer_acquisitions program call run ep b k ve rb cfg reaped actors tasks cell child forked stop conf records.
Proof.
  intros Linked Exec Scan Owners Born Member Initial. split.
  - destruct Scan as (_ & Interval & ((bytes & common & State) & _) & _).
    exists start,bytes,common. exact (conj Born (conj State Interval)).
  - intros te allocated x stack Regs Time Early Step At. split.
    + intros actual first Range Span Event.
      pose proof (quiet_join _ _ _ _ _ Early (quiet_private _ _ _ _ Span)) as Wait.
      pose proof (eq_trans (balance_quiet run start plan child (S forked) first ltac:(lia) Wait) Initial) as Credit.
      destruct (funded_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ Linked Exec Scan ltac:(lia)
        AcquireLock Event (balance_available _ _ _ _ _ _ Member Credit))
        as ((Client & _) & a & d & xs & j & q & paid & rest & Free & _ & _ & Ledger).
      exists a,d,xs,j,paid,rest,q. split; [exact Free|]. split; [exact Ledger|]. intros u e B. apply Client. lia.
    + intro actual. exists (payment run start plan child). split.
      { eapply scanned_get; [exact Linked|exact Exec|exact Scan|exact Owners|exact Born]. }
      intros last job lock After Range Paid Wait Event.
      pose proof (eq_trans (balance_quiet run start plan child (S last) lock ltac:(lia) Wait) Paid) as Credit.
      destruct (funded_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ lock _ _ _ _ Linked Exec Scan ltac:(lia)
        AcquireLock Event (balance_available _ _ _ _ _ _ Member Credit))
        as (_ & a & d & xs & i & q & paid & rest & Free & _ & _ & Ledger).
      exists a,d,xs,i,paid,rest,q. exact (conj Free Ledger).
Qed.
