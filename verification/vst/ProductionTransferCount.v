From Coq Require Import Lia List PArith ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionActionSpan ProductionBalances ProductionCommitSpan
  ProductionExecution ProductionPermitInterval ProductionPrivateSteps ProductionSemop SysV.
Import ListNotations.

(* For workers, the releases with additional semaphore operations are
   precisely PUT publication and GET completion. The root is excluded
   when applying this count, since it can also broadcast closure. *)
Definition transfer_cost (batch : list SemOp) := match batch with
  | sem_op Mutex 1 true :: _ :: _ => 1%nat
  | _ => 0%nat end.
Fixpoint transfers run pid t := match t with
  | O => O
  | S j => transfers run pid j + match committed_by run j pid with
    | Some batch => transfer_cost batch | None => 0 end end.

Lemma transfer_commit run pid t sid batch : batch_event run t pid sid batch Committed ->
  transfers run pid (S t) = transfers run pid t + transfer_cost batch.
Proof. intros (Act & _). cbn [transfers]. now rewrite (proj2 (commit_selected _ _ _ _) Act). Qed.

Lemma transfer_quiet run pid t u : t <= u -> no_commit run pid t u -> transfers run pid u = transfers run pid t.
Proof.
  induction 1 as [|u Le IH]; [reflexivity|]. intro Quiet. cbn [transfers].
  destruct (committed_by run u pid) as [batch|] eqn:Step.
  - exfalso. exact (Quiet u batch ltac:(lia) (proj1 (commit_selected _ _ _ _) Step)).
  - rewrite Nat.add_0_r. apply IH. intros j batch Range. apply Quiet. lia.
Qed.

Lemma transfer_private run pid t u : t <= u -> private_span run pid t u -> transfers run pid u = transfers run pid t.
Proof. intros Le Span. exact (transfer_quiet _ _ _ _ Le (quiet_private _ _ _ _ Span)). Qed.

Lemma transfer_held run pid first last sid ac rel : first < last -> acquire_batch ac ->
  batch_event run first pid sid ac Committed -> permit_interval run (Some pid) (S first) last ->
  batch_event run last pid sid rel Committed ->
  transfers run pid (S last) = transfers run pid first + transfer_cost rel.
Proof.
  intros Lt Acquire Begin Held End. rewrite (transfer_commit _ _ _ _ _ End).
  assert (Quiet : no_commit run pid (S first) last).
  { intros j batch J Act. destruct (Held j pid _ J Act) as (p & Eq & Ne). congruence. }
  rewrite (transfer_quiet _ _ _ _ Lt Quiet), (transfer_commit _ _ _ _ _ Begin).
  assert (transfer_cost ac = 0) as -> by (destruct Acquire; try destruct t; reflexivity).
  now rewrite Nat.add_0_r.
Qed.
