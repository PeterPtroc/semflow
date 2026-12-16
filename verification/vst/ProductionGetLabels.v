From Coq Require Import Classical_Prop Lia List ZArith.
From SemFlow Require Import ProcessCore ProductionBalances ProductionBalanceScan ProductionCritical
  ProductionExecution ProductionPermitInterval ProductionQueueIdentity ProductionQueueReplay ProductionSemop SysV.
From SemFlow Require ConfigOwned ConfigTask Input Observation Protocol.

(* This relation is independent of the allocation. In particular its
   existential booking does not refer to the function we are building. *)
Definition taken run b sid conf records tasks last job :=
  exists first pid typ na nb live i q paid pending tail,
    first < last /\ batch_event run first pid sid (begin_get_batch typ) Committed /\
    permit_interval run (Some pid) (S first) last /\ batch_event run last pid sid (finish_get_batch typ) Committed /\
    free_pool conf tasks (at_state run first) b sid na nb live i /\ represents conf tasks live q /\
    booked conf records i paid pending q /\ Observation.pick typ q = job :: tail.

Theorem taken_unique bytes run b sid conf records tasks last x y :
  Input.valid_input bytes conf records -> NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  taken run b sid conf records tasks last x -> taken run b sid conf records tasks last y -> x = y.
Proof.
  intros Valid Unique (first & pid & typ & na & nb & live & i & q & paid & pending & tail & Lt & Begin & Quiet &
    End & Free & Rep & Book & Head) (other & who & lane & xa & xb & out & index & r & used & rest & more & Le &
    Start & Held & Release & Pool & Image & Reserve & Pick).
  assert (pid = who /\ finish_get_batch typ = finish_get_batch lane)
    by (pose proof (proj1 End); pose proof (proj1 Release); split; congruence).
  destruct H as [-> Eq]. assert (typ = lane) by (destruct typ,lane; first [reflexivity|discriminate Eq]). subst lane.
  destruct (Nat.lt_trichotomy first other) as [Earlier|[->|Later]].
  - exfalso. exact (proj2 (permit_owner _ _ _ _ other Quiet ltac:(lia)) _ (proj1 Start)).
  - destruct (free_live_unique _ _ _ _ _ _ _ _ _ _ _ _ _ Free Pool) as (_ & _ & ->).
    exact (represented_head_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Unique Rep Image Book Reserve Head Pick).
  - exfalso. exact (proj2 (permit_owner _ _ _ _ first Held ltac:(lia)) _ (proj1 Begin)).
Qed.

Definition get_labels run b sid conf records tasks stop (picked : nat -> Input.Task) :=
  forall last job, last < stop -> taken run b sid conf records tasks last job -> picked last = job.

(* Only finitely many releases precede stop. At an unrelated time the
   function is never used to pay a GET. No choice principle is needed. *)
Theorem finite_get_labels bytes run b sid conf records tasks stop :
  Input.valid_input bytes conf records -> NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  exists picked, get_labels run b sid conf records tasks stop picked.
Proof.
  intros Valid Unique. induction stop as [|stop [prior IH]].
  - exists (fun _ => Input.task 0 Protocol.A 0 0). intros j x T. lia.
  - destruct (classic (exists job, taken run b sid conf records tasks stop job)) as [(job & Witness)|Absent].
    + exists (fun t => if Nat.eq_dec t stop then job else prior t).
      intros t x T Take. destruct (Nat.eq_dec t stop) as [->|Ne].
      * exact (taken_unique _ _ _ _ _ _ _ _ _ _ Valid Unique Witness Take).
      * exact (IH t x ltac:(lia) Take).
    + exists prior. intros t x T Take. destruct (Nat.eq_dec t stop) as [->|Ne].
      * exfalso. apply Absent. now exists x.
      * exact (IH t x ltac:(lia) Take).
Qed.

Lemma label_settlement parent put get run b sid conf records tasks stop plan first pid typ na nb live i q paid pending
    last job tail :
  get_labels run b sid conf records tasks stop (taken_at plan) -> first < last < stop ->
  batch_event run first pid sid (begin_get_batch typ) Committed -> permit_interval run (Some pid) (S first) last ->
  batch_event run last pid sid (finish_get_batch typ) Committed -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  represents conf tasks live q -> booked conf records i paid pending q -> Observation.pick typ q = job :: tail ->
  get job -> settled_rows parent put get (taken_at plan last) q i (finish_get_batch typ) nil (Observation.replace typ q tail) (i+1)%Z.
Proof.
  intros Labels [Lt Limit] Begin Quiet End Free Rep Book Head Witness.
  assert (Take : taken run b sid conf records tasks last job).
  { exists first,pid,typ,na,nb,live,i,q,paid,pending,tail.
    exact (conj Lt (conj Begin (conj Quiet (conj End (conj Free (conj Rep (conj Book Head))))))). }
  rewrite (Labels last job Limit Take). now apply settled_get.
Qed.
