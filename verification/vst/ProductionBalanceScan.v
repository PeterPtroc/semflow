From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionBalanceSection ProductionBalances
  ProductionCritical ProductionExecution ProductionHeldEntry ProductionMutexInterval ProductionPermitInterval
  ProductionPublicImage ProductionPublicScan ProductionQueueReplay ProductionRound ProductionSections
  ProductionSectionScan ProductionSemop ProductionTraceBudget SysV.
From SemFlow Require Input Observation ProductionDiagnostics ProductionProducerRecord ProductionConsumerRecord.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Keep the actual publication within each queue-changing section. *)
Definition put_witness run pid b cfg sid tasks conf first last xa xb job :=
  batch_event run first pid sid (begin_put_batch (Input.task_kind job)) Committed /\
  exists event cell, first < event < last /\ ProductionProducerRecord.producer_row run pid b cfg cell tasks conf event
    (Observation.Enqueue job (Z.to_nat xa) (Z.to_nat xb)).
Definition get_witness run pid b cfg tasks conf first last xa xb job :=
  exists event cell a, first < event < last /\ ProductionConsumerRecord.consumer_row run pid b cfg cell a tasks conf event
    (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb)).

(* The owner pays only for its own writes. A successful GET borrows the
   actual head of its lane, even when the two lanes are interleaved. *)
Inductive settled_rows (parent : Prop) (put get : Input.Task -> Prop) (picked : Input.Task) (q : Observation.Queues) (i : Z) :
    list SemOp -> list Charge -> Observation.Queues -> Z -> Prop :=
| settled_request job rest : settled_rows parent put get picked q i unlock_batch (Asked job :: rest) q (i+1)%Z
| settled_initial a : settled_rows parent put get picked q i unlock_batch [FirstGet a] q (i+1)%Z
| settled_report a rest : settled_rows parent put get picked q i unlock_batch (Report a :: rest) q (i+1)%Z
| settled_work job : settled_rows parent put get picked q i unlock_batch [DoneRow job; Again job] q (i+2)%Z
| settled_empty : settled_rows parent put get picked q i unlock_batch [] q i
| settled_put job rest : put job -> settled_rows parent put get picked q i (publish_batch (Input.task_kind job) 1)
    (PutRow job :: queued_rows job ++ rest) (enqueue q job) (i+1)%Z
| settled_close t n actors : parent -> settled_rows parent put get picked q i (publish_batch t n) (map Report actors) q i
| settled_get t tail : Observation.pick t q = picked :: tail -> get picked ->
    settled_rows parent put get picked q i (finish_get_batch t) [] (Observation.replace t q tail) (i+1)%Z.

Lemma settled_booking parent put get bytes conf records picked q i rel old next index used rest :
  Input.valid_input bytes conf records -> settled_rows parent put get picked q i rel old next index ->
  booked conf records i used (old ++ rest) q ->
  exists paid, booked conf records index paid (settle picked rel old ++ rest) next.
Proof.
  intros Valid Rows Before. destruct Rows as [job tail|a|a tail|job| |job tail Put|t n actors Root|t tail Head Get].
  - exists (Asked job :: used). exact (proj2 (book_row _ _ _ _ _ (Asked job) (tail ++ rest) _ Valid Before)).
  - exists (FirstGet a :: used). exact (proj2 (book_row _ _ _ _ _ (FirstGet a) rest _ Valid Before)).
  - exists (Report a :: used). exact (proj2 (book_row _ _ _ _ _ (Report a) (tail ++ rest) _ Valid Before)).
  - exists (Again job :: DoneRow job :: used). exact (proj2 (proj2 (proj2 (book_work _ _ _ _ _ job rest _ Valid Before)))).
  - now exists used.
  - exists (PutRow job :: used). exact (proj2 (book_put _ _ _ _ _ job (tail ++ rest) _ Valid Before)).
  - exists used. destruct actors; exact Before.
  - exists (Got picked :: used). exact (proj2 (book_get _ _ _ _ _ rest _ _ _ _ Valid Before Head)).
Qed.

(* A source path can run ahead of the scan. Until its release it rules
   out both an earlier exit and any other release by this PID. *)
Definition owner_path program run b cfg sid conf records tasks start stop plan :=
  forall first pid ac na nb live i q used,
    start <= first < stop -> acquire_batch ac -> batch_event run first pid sid ac Committed ->
    history run b sid conf tasks start first na nb live i -> free_pool conf tasks (at_state run first) b sid na nb live i ->
    public_at program b cfg tasks run first -> represents conf tasks live q ->
    booked conf records i used (balances run start plan first) q ->
    permit_interval run (Some pid) (S first) stop \/
    exists last rel xa xb out index next,
      last < stop /\ In pid (participants plan) /\ batch_event run last pid sid rel Committed /\
      section run pid b sid conf tasks first last na nb live i xa xb out index /\
      public_at program b cfg tasks run (S last) /\ represents conf tasks out next /\
      settled_rows (hd_error (participants plan) = Some pid)
      (put_witness run pid b cfg sid tasks conf first last xa xb)
      (get_witness run pid b cfg tasks conf first last xa xb) (taken_at plan last) q i rel (balance run start plan pid first) next index.

Lemma permit_owner run pid start stop t : permit_interval run (Some pid) start stop -> start <= t < stop ->
  (forall code, action_at run t <> Some (KernelEvent (ProcessAction pid (Exited code)))) /\
  forall batch, action_at run t <> Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))).
Proof.
  intros Quiet Range. split; intros x Act.
  - exact (Quiet _ _ _ Range Act eq_refl).
  - destruct (Quiet _ _ _ Range Act) as (p & Eq & Ne). congruence.
Qed.

Theorem balanced_owners points program call run b cfg sid conf records tasks start stop plan :
  execution program (linux points) call run -> Input.valid_input (input_image call) conf records ->
  client_interval program b run start stop -> NoDup (participants plan) ->
  owner_path program run b cfg sid conf records tasks start stop plan ->
  owner_preserves run b sid conf tasks start stop (accounted_pool program b cfg tasks run conf records (balances run start plan)).
Proof.
  intros Exec Valid Client Unique Path t first pid ac na nb live i Limit Open Free (Public & q & used & Rep & Ledger).
  destruct Open as (Steps & Lt & Acquire & Event & Quiet).
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
  assert (Pending : permit_interval run (Some pid) (S first) (S t) ->
    (forall code, action_at run t <> Some (KernelEvent (ProcessAction pid (Exited code)))) /\
    forall rel, batch_event run t pid sid rel Committed -> release_batch rel ->
      exists xa xb out index, section run pid b sid conf tasks first t na nb live i xa xb out index /\
        accounted_pool program b cfg tasks run conf records (balances run start plan) (S t) xa xb out index).
  { intro More. destruct (permit_owner _ _ _ _ t More ltac:(lia)) as (Alive & No).
    split; [exact Alive|]. intros rel (Act & _) _. exfalso. exact (No rel Act). }
  destruct (Path first pid ac na nb live i q used ltac:(lia) Acquire Event Steps Free Public Rep Ledger)
    as [More|(last & rel & xa & xb & out & index & next & End & Member & Release & Section & Project & Image & Rows)].
  - apply Pending. intros j p op B. apply More. lia.
  - destruct (Nat.lt_trichotomy t last) as [Earlier|[->|Later]].
    + apply Pending. intros j p op B. apply (proj1 (proj2 Section)). lia.
    + split; [intros code Exit; pose proof (proj1 Release); congruence|]. intros _ _ _.
      exists xa,xb,out,index. refine (conj Section (conj Project _)).
      assert (Inside : client_interval program b run (S first) last) by (intros j e B; apply Client; lia).
      destruct (section_balances points program call run b sid conf tasks start last first pid ac na nb live i plan rel
        Exec Inside (conj Steps (conj Lt (conj Acquire (conj Event Quiet)))) Free Release Unique Member)
        as (rest & Before & After).
      destruct (settled_booking _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Rows (rebook _ _ _ _ _ _ _ Ledger Before)) as (paid & Done).
      exists next,paid. exact (conj Image (rebook _ _ _ _ _ _ _ Done (Permutation_sym After))).
    + exfalso. pose proof (proj1 Section). exact (proj2 (permit_owner _ _ _ _ last Quiet ltac:(lia)) rel (proj1 Release)).
Qed.

(* The section selected by the executing consumer and the one selected by
   the global scan have the same first commit after acquisition. *)
Theorem picked_balance program run b cfg sid conf records tasks start stop plan first pid typ na nb live i q used
    last job tail :
  owner_path program run b cfg sid conf records tasks start stop plan ->
  start <= first < last -> last < stop -> batch_event run first pid sid (begin_get_batch typ) Committed ->
  history run b sid conf tasks start first na nb live i -> free_pool conf tasks (at_state run first) b sid na nb live i ->
  public_at program b cfg tasks run first -> represents conf tasks live q ->
  booked conf records i used (balances run start plan first) q -> Observation.pick typ q = job :: tail ->
  permit_interval run (Some pid) (S first) last -> batch_event run last pid sid (finish_get_batch typ) Committed ->
  balance run start plan pid (S last) = [DoneRow job; Again job].
Proof.
  intros Path Time Limit Begin Steps Free State Rep Book Head Quiet End.
  destruct (Path first pid _ na nb live i q used ltac:(lia) (AcquireGet typ) Begin Steps Free State Rep Book)
    as [More|(j & rel & xa & xb & out & index & next & _ & _ & Release & Section & _ & _ & Rows)].
  - exfalso. exact (proj2 (permit_owner _ _ _ _ last More ltac:(lia)) _ (proj1 End)).
  - destruct Section as (Earlier & Held & _). destruct (Nat.lt_trichotomy j last) as [Lt|[->|Gt]].
    + exfalso. exact (proj2 (permit_owner _ _ _ _ j Quiet ltac:(lia)) _ (proj1 Release)).
    + assert (Eq : rel = finish_get_batch typ) by (pose proof (proj1 End); pose proof (proj1 Release); congruence).
      rewrite (balance_commit run start plan pid last _ _ ltac:(lia) Release),
        (balance_held _ _ _ _ _ _ _ _ Time (AcquireGet typ) Begin Quiet).
      destruct Rows as [| | | | | | |t rest Pick Get]; try discriminate Eq.
      assert (Same : t = typ) by (destruct t,typ; first [reflexivity|discriminate Eq]).
      subst t. rewrite Head in Pick. injection Pick as <- _. reflexivity.
    + exfalso. exact (proj2 (permit_owner _ _ _ _ last Held ltac:(lia)) _ (proj1 End)).
Qed.
