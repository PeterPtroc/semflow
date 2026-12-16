From Coq Require Import Lia List PArith ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAllocation ProductionBalances ProductionBalanceScan
  ProductionSections ProductionCommitSpan ProductionCritical ProductionExecution ProductionHeldEntry
  ProductionOwnerInduction ProductionPermitInterval ProductionPublicImage ProductionPublicScan ProductionQueueReplay
  ProductionRound ProductionSemop ProductionTraceBudget ProductionTraceReserve SysV.
From SemFlow Require Input.
Import ListNotations.

Definition parent_step program call run b cfg sid conf records tasks start last plan :=
  let pid := root_pid call in forall first ac na nb live i q used,
    (start <= first < last)%nat -> acquire_batch ac -> batch_event run first pid sid ac Committed ->
    history run b sid conf tasks start first na nb live i -> free_pool conf tasks (at_state run first) b sid na nb live i ->
    public_at program b cfg tasks run first -> represents conf tasks live q ->
    booked conf records i used (balances run start plan first) q ->
    owner_path program run b cfg sid conf records tasks start (S first) plan ->
    accounted_interval program run b cfg sid conf records tasks start (S first) (balances run start plan) ->
    owner_result program run b cfg sid conf tasks start last plan first pid na nb live i q.

Section Parent.
Context (program : Clight.program) (run : ConcreteRun) (pid : positive) (b cfg : Values.block)
  (sid : Integers.Int.int) (conf : Input.Configuration) (records : list Input.InputRecord) (tasks : list ConfigTask.TaskEntry).

(* The parent spends exactly one credit on a report and none on a
   close. No private step or wait in the gaps can count as a release. *)
Inductive parent_chain : nat -> nat -> list Input.ActorKey -> Prop :=
| parent_gap n u : n <= u -> no_commit run pid n u -> parent_chain n u []
| parent_join n t u left right : parent_chain n t left -> parent_chain t u right ->
    parent_chain n u (left ++ right)
| parent_report first last a : first < last -> batch_event run first pid sid lock_batch Committed ->
    permit_interval run (Some pid) (S first) last -> batch_event run last pid sid unlock_batch Committed ->
    (forall na nb live i used pending, free_pool conf tasks (at_state run first) b sid na nb live i ->
      reserve conf records i used (Report a :: pending) ->
      section run pid b sid conf tasks first last na nb live i na nb live (i+1)%Z /\
      public_transfer program b cfg tasks run first (S last)) -> parent_chain first (S last) [a]
| parent_close first last lane count : first < last -> batch_event run first pid sid lock_batch Committed ->
    permit_interval run (Some pid) (S first) last -> batch_event run last pid sid (publish_batch lane count) Committed ->
    (forall na nb live i, free_pool conf tasks (at_state run first) b sid na nb live i ->
      section run pid b sid conf tasks first last na nb live i na nb live i /\
      public_transfer program b cfg tasks run first (S last)) -> parent_chain first (S last) [].

Lemma parent_bounds n u keys : parent_chain n u keys -> n <= u.
Proof. induction 1; lia. Qed.

Theorem parent_balance start plan n u keys : parent_chain n u keys -> start <= n ->
  forall rest, balance run start plan pid n = map Report (keys ++ rest) ->
    balance run start plan pid u = map Report rest.
Proof.
  induction 1 as [n u Le Gap|n t u l r L IH R IR|first last a Time Lock Quiet Release Body|
    first last lane count Time Lock Quiet Release Body]; intros Born rest Before.
  - rewrite (balance_quiet run start plan pid n u ltac:(lia) Gap). exact Before.
  - apply IR; [pose proof (parent_bounds _ _ _ L); lia|]. apply IH; [exact Born|now rewrite app_assoc].
  - rewrite (balance_commit run start plan pid last sid _ ltac:(lia) Release),
      (balance_held run start plan pid first last sid _ ltac:(lia) AcquireLock Lock Quiet), Before. reflexivity.
  - rewrite (balance_commit run start plan pid last sid _ ltac:(lia) Release),
      (balance_held run start plan pid first last sid _ ltac:(lia) AcquireLock Lock Quiet), Before. destruct rest; reflexivity.
Qed.

Local Lemma parent_only_lock first last target ac rel : first <= target < S last ->
  permit_interval run (Some pid) (S first) last -> batch_event run last pid sid rel Committed ->
  release_batch rel -> acquire_batch ac -> batch_event run target pid sid ac Committed -> target = first.
Proof.
  intros Time Quiet Release Rel Acquire Event. destruct (Nat.eq_dec target first) as [Eq|Ne]; [exact Eq|].
  destruct (Nat.eq_dec target last) as [->|Other].
  - assert (ac = rel) by (pose proof (proj1 Event); pose proof (proj1 Release); congruence).
    subst rel. destruct Acquire; inversion Rel.
  - exfalso. exact (proj2 (permit_owner _ _ _ _ target Quiet ltac:(lia)) ac (proj1 Event)).
Qed.

Theorem parent_target start horizon plan n u keys : parent_chain n u keys -> start <= n ->
  hd_error (participants plan) = Some pid -> In pid (participants plan) -> public_interval program b cfg tasks run start horizon ->
  forall rest, balance run start plan pid n = map Report (keys ++ rest) ->
  forall target ac na nb live i q paid, n <= target < u -> target < horizon -> acquire_batch ac -> batch_event run target pid sid ac Committed ->
  free_pool conf tasks (at_state run target) b sid na nb live i -> public_at program b cfg tasks run target ->
  represents conf tasks live q -> booked conf records i paid (balances run start plan target) q ->
  owner_result program run b cfg sid conf tasks start horizon plan target pid na nb live i q.
Proof.
  induction 1 as [n u Le Gap|n t u l r L IH R IR|first last a Time Lock Quiet Release Body|
    first last lane count Time Lock Quiet Release Body]; intros Born Root Member Interval rest Credit target ac na nb
    live i q paid Range End Acquire Event Free Public Image Book.
  - exfalso. exact (Gap target ac Range (proj1 Event)).
  - pose proof (parent_bounds _ _ _ L). pose proof (parent_bounds _ _ _ R). rewrite <- app_assoc in Credit.
    destruct (Nat.lt_ge_cases target t).
    + exact (IH Born Root Member Interval (r ++ rest) Credit target ac na nb live i q paid ltac:(lia) End
        Acquire Event Free Public Image Book).
    + exact (IR ltac:(lia) Root Member Interval rest (parent_balance start plan _ _ _ L Born _ Credit)
        target ac na nb live i q paid ltac:(lia) End Acquire Event Free Public Image Book).
  - pose proof (parent_only_lock _ _ _ _ _ Range Quiet Release ReleaseUnlock Acquire Event) as Eq. subst target.
    destruct (Nat.lt_ge_cases last horizon); [|left; intros j p op B; apply Quiet; lia].
    destruct (balance_available _ _ _ _ _ _ Member Credit) as (extra & Move).
    pose proof (rebook _ _ _ _ _ _ _ Book Move) as Reserved. unfold booked in Reserved.
    destruct (Body na nb live i paid ((map Report rest ++ extra) ++ due q) Free Reserved) as (Section & Transfer).
    right. exists last,unlock_batch,na,nb,live,(i+1)%Z,q. split; [lia|].
    refine (conj Member (conj Release (conj Section (conj _ (conj Image _))))).
    + apply Transfer; [eapply public_slice; [exact Interval|lia|lia]|exact Public].
    + rewrite Credit. apply settled_report.
  - pose proof (parent_only_lock _ _ _ _ _ Range Quiet Release (ReleasePublish _ _) Acquire Event) as Eq. subst target.
    destruct (Nat.lt_ge_cases last horizon); [|left; intros j p op B; apply Quiet; lia].
    destruct (Body na nb live i Free) as (Section & Transfer).
    right. exists last,(publish_batch lane count),na,nb,live,i,q. split; [lia|].
    refine (conj Member (conj Release (conj Section (conj _ (conj Image _))))).
    + apply Transfer; [eapply public_slice; [exact Interval|lia|lia]|exact Public].
    + rewrite Credit. exact (settled_close _ _ _ _ _ _ _ _ _ Root).
Qed.
End Parent.

Theorem parent_owners program call run b cfg sid conf records tasks start last ids actors order picked :
  let plan := fork_plan (root_pid call) ids actors records order picked in
  parent_chain program run (root_pid call) b cfg sid conf records tasks start last (map (worker_key ids actors) order) ->
  public_interval program b cfg tasks run start last ->
  parent_step program call run b cfg sid conf records tasks start last plan /\
  balance run start plan (root_pid call) last = [].
Proof.
  intros plan Chain Interval.
  assert (Credit : balance run start plan (root_pid call) start = map Report (map (worker_key ids actors) order ++ [])).
  { rewrite balance_start, app_nil_r. unfold plan, fork_plan. cbn [grant]. destruct Pos.eq_dec; congruence. }
  split.
  - intros target ac na nb live i q paid Range Acquire Event _ Free Public Rep Book _ _.
    exact (parent_target _ _ _ _ _ _ _ _ _ start last plan _ _ _ Chain (Nat.le_refl _)
      eq_refl (or_introl eq_refl) Interval [] Credit target ac na nb live i q paid Range (proj2 Range) Acquire Event Free Public Rep Book).
  - exact (parent_balance _ _ _ _ _ _ _ _ _ start plan _ _ _ Chain (Nat.le_refl _) [] Credit).
Qed.
