From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBalanceScan ProductionBalances ProductionCommitSpan
  ProductionCritical ProductionExecution ProductionHeldEntry ProductionPermitInterval ProductionPublicImage
  ProductionPublicScan ProductionQueueReplay ProductionRound ProductionSections ProductionSemop SysV.

Definition owner_result program run b cfg sid conf tasks start stop plan first pid na nb live i q :=
  permit_interval run (Some pid) (S first) stop \/
  exists last rel xa xb out index next,
    last < stop /\ In pid (participants plan) /\ batch_event run last pid sid rel Committed /\
    section run pid b sid conf tasks first last na nb live i xa xb out index /\
    public_at program b cfg tasks run (S last) /\ represents conf tasks out next /\
    settled_rows (hd_error (participants plan) = Some pid)
    (put_witness run pid b cfg sid tasks conf first last xa xb)
    (get_witness run pid b cfg tasks conf first last xa xb) (taken_at plan last) q i rel (balance run start plan pid first) next index.

(* The current acquire can already be observed by the scan through S first.
   No release or nontrivial permit interval for this acquire is assumed. *)
Definition owner_step program run b cfg sid conf records tasks start stop plan :=
  forall first pid ac na nb live i q used,
    start <= first < stop -> acquire_batch ac -> batch_event run first pid sid ac Committed ->
    history run b sid conf tasks start first na nb live i -> free_pool conf tasks (at_state run first) b sid na nb live i ->
    public_at program b cfg tasks run first -> represents conf tasks live q ->
    booked conf records i used (balances run start plan first) q ->
    owner_path program run b cfg sid conf records tasks start (S first) plan ->
    accounted_interval program run b cfg sid conf records tasks start (S first) (balances run start plan) ->
    owner_result program run b cfg sid conf tasks start stop plan first pid na nb live i q.

Lemma owner_result_prefix program run b cfg sid conf tasks start stop plan first pid na nb live i q t :
  owner_result program run b cfg sid conf tasks start stop plan first pid na nb live i q -> t <= stop ->
  owner_result program run b cfg sid conf tasks start t plan first pid na nb live i q.
Proof.
  intros [Quiet|(last & rel & xa & xb & out & index & next & Lt & Member & Event & Section & Rest)] Bound.
  - left. intros j p op B. apply Quiet. lia.
  - destruct (Nat.lt_ge_cases last t) as [Earlier|Later].
    + right. exists last,rel,xa,xb,out,index,next. exact (conj Earlier (conj Member (conj Event (conj Section Rest)))).
    + left. intros j p op B. apply (proj1 (proj2 Section)). lia.
Qed.

Theorem owner_induction program run b cfg sid conf records tasks start stop plan :
  (forall t, start <= t <= stop -> owner_path program run b cfg sid conf records tasks start t plan ->
    accounted_interval program run b cfg sid conf records tasks start t (balances run start plan)) ->
  owner_step program run b cfg sid conf records tasks start stop plan ->
  owner_path program run b cfg sid conf records tasks start stop plan.
Proof.
  intros Scan Step first. induction first as [first IH] using lt_wf_ind.
  intros pid ac na nb live i q used Range Acquire Event Steps Free Public Rep Book.
  assert (Past : owner_path program run b cfg sid conf records tasks start (S first) plan).
  { intros j p batch a d xs index queue paid Time Lock Begin Path Pool State Image Ledger.
    destruct (Nat.eq_dec j first) as [->|Earlier].
    - left. intros k who op B. lia.
    - exact (owner_result_prefix program run b cfg sid conf tasks start stop plan j p a d xs index queue (S first)
        (IH j ltac:(lia) p batch a d xs index queue paid ltac:(lia) Lock Begin Path Pool State Image Ledger) ltac:(lia)). }
  exact (Step first pid ac na nb live i q used Range Acquire Event Steps Free Public Rep Book Past
    (Scan (S first) ltac:(lia) Past)).
Qed.

(* Locate a designated successful wait in one worker's own execution.
   Other processes may take arbitrarily many steps in either gap. *)
Lemma quiet_before_commit run pid n u first sid batch : n <= first -> no_commit run pid n u ->
  batch_event run first pid sid batch Committed -> u <= first.
Proof.
  intros Start Quiet Event. destruct (Nat.lt_ge_cases first u); [|lia].
  exfalso. exact (Quiet first batch ltac:(lia) (proj1 Event)).
Qed.

Lemma earlier_section run pid b sid conf tasks lock last na nb live i xa xb out index first batch rel :
  lock < first -> batch_event run first pid sid batch Committed -> acquire_batch batch ->
  section run pid b sid conf tasks lock last na nb live i xa xb out index ->
  batch_event run last pid sid rel Committed -> release_batch rel -> last < first.
Proof.
  intros Lt Event Acquire (_ & Quiet & _) Release Rel.
  destruct (Nat.lt_trichotomy last first) as [Done|[->|Later]]; [exact Done| |].
  - assert (batch = rel) by (pose proof (proj1 Event); pose proof (proj1 Release); congruence). subst rel.
    destruct Acquire; inversion Rel.
  - exfalso. exact (proj2 (permit_owner _ _ _ _ first Quiet ltac:(lia)) batch (proj1 Event)).
Qed.
