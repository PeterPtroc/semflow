From Coq Require Import Lia List PArith ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionBroadcast ProductionCritical ProductionExecution ProductionFairEvent ProductionHeldEntry
  ProductionPermitInterval ProductionPublicScan ProductionSemop SysV.
From SemFlow Require ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Even a unit broadcast differs from a PUT at acquisition. The balance
   proof retains the actual acquisition for precisely this distinction. *)
Theorem broadcast_parent points program call run b cfg sid conf records tasks start stop ids actors order picked
    first last pid lane count :
  let plan := fork_plan (root_pid call) ids actors records order picked in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  owner_path program run b cfg sid conf records tasks start stop plan ->
  accounted_interval program run b cfg sid conf records tasks start stop (balances run start plan) ->
  start <= first < last -> last < stop -> batch_event run first pid sid lock_batch Committed ->
  permit_interval run (Some pid) (S first) last -> batch_event run last pid sid (publish_batch lane count) Committed ->
  pid = root_pid call.
Proof.
  intros plan Linked Exec Path Scan Time Limit Lock Held Release.
  destruct (accounted_acquisition _ _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ Linked Exec Scan ltac:(lia) AcquireLock Lock)
    as (_ & _ & na & nb & live & i & Steps & Free & Public & q & paid & Rep & Book).
  destruct (Path first pid _ na nb live i q paid ltac:(lia) AcquireLock Lock Steps Free Public Rep Book)
    as [More|(j & rel & xa & xb & out & index & next & _ & _ & End & Section & _ & _ & Rows)].
  - exfalso. exact (proj2 (permit_owner _ _ _ _ last More ltac:(lia)) _ (proj1 Release)).
  - destruct Section as (Lt & Quiet & _).
    pose proof (release_time_unique run pid first last j sid _ _ (proj2 Time) Held Release Lt Quiet End) as ->.
    assert (Eq : rel = publish_batch lane count) by (pose proof (proj1 End); pose proof (proj1 Release); congruence).
    destruct Rows as [| | | | |job rest [Begin Row]|t n keys Root|]; try discriminate Eq.
    + exfalso. pose proof (proj1 Begin) as Act. rewrite (proj1 Lock) in Act. discriminate Act.
    + change (Some (root_pid call) = Some pid) in Root. congruence.
Qed.
