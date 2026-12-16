From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBalances ProductionControl ProductionExecution
  ProductionHeldProducer ProductionHeldEvent ProductionPrivateSteps ProductionProducerRequest ProductionProducerScan
  ProductionPublicScan ProductionQueueReplay ProductionRound ProductionSemop ProductionTaskLoads ProductionTraceBudget
  SysV WorkerClight.
From SemFlow Require Input ProductionDiagnostics ProductionProducerPlan ProgramLink.

#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Theorem scanned_producer points program call run born stop pid parent ep b k rb cfg cell actors tasks conf records
    start sid plan :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  accounted_interval program run b cfg sid conf records tasks start stop (balances run start plan) ->
  (start <= born)%nat -> In pid (participants plan) ->
  producer_acquisitions program run born stop pid parent ep b k rb cfg cell actors tasks conf records start plan.
Proof.
  intros Linked Exec Scan Born Member n base r job te prev actual J Job Owner Regs Task Time Grant Saved At.
  change (balance run start plan pid n = task_rows job ++ producer_tail conf records cell r) in Grant.
  split.
  - intros lock Range Wait Event.
    pose proof (eq_trans (balance_private run start plan pid n lock ltac:(lia) Wait) Grant) as Here.
    destruct (funded_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ lock _ _ _ _ Linked Exec Scan ltac:(lia)
      AcquireLock Event (balance_available _ _ _ _ _ _ Member Here))
      as ((Client & _) & a & d & xs & j & q & paid & rest & Free & _ & _ & Ledger).
    exists a,d,xs,j,paid,rest,q. split; [exact Free|]. split; [now rewrite <- app_assoc in Ledger|].
    intros u e B. apply Client. lia.
  - intros lock request last first aa ab before index L R B Wait Begin Unlock Section Row Span Event.
    pose proof (requested_balance run start plan pid n lock last first _ _ _ ltac:(lia) ltac:(lia) Grant Wait Begin
      (proj1 (proj2 Section)) Unlock Span) as Here.
    destruct (funded_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ Linked Exec Scan ltac:(lia)
      (AcquirePut _) Event (balance_available _ _ _ _ _ _ Member Here))
      as (Interval & a & d & xs & j & q & paid & rest & Free & (bytes & common & State) & Rep & Ledger).
    exists a,d,xs,j,paid,rest,q,bytes,common. refine (conj Free (conj State (conj Interval (conj Rep _)))).
    cbn [app] in Ledger. now rewrite <- app_assoc in Ledger.
Qed.
