From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ProductionBufferAppend ProductionBufferRemove ProductionConsumerLog
  ProductionGetReturn ProductionQueueImage ProductionTraceFields ProductionTraceBudget ProductionTraceReserve.
From SemFlow Require Buffer BufferLists BufferPut ConfigTask ConfigTaskRefinement Input Observation Protocol TraceRecordProof.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation pick := Observation.pick.
Local Notation replace := Observation.replace.
Local Notation side job := (lane_bit (Input.task_kind job)).

(* The lists in the observation are ordered by lane, while the actual
   packed buffer interleaves them. Keep the ID of each concrete slot. *)
Definition represents conf tasks live q := forall t,
  Forall2 (task_origin conf tasks) (Buffer.lane_items (lane_bit t) live) (pick t q).

Lemma represents_empty conf tasks : represents conf tasks [] (Observation.queues [] []).
Proof. intros []; constructor. Qed.

Lemma represented_snapshot conf tasks live q na nb : represents conf tasks live q ->
  Buffer.buffer_ok (Input.capacity conf) na nb live ->
  Observation.snapshot_ok (Input.capacity conf) q (Z.to_nat na) (Z.to_nat nb).
Proof.
  intros Images ((_ & A & B & Total) & Na & Nb & _).
  pose proof (Forall2_Zlength (Images Protocol.A)) as Xa.
  pose proof (Forall2_Zlength (Images Protocol.B)) as Xb.
  cbn [lane_bit pick] in Xa, Xb. unfold Buffer.occupancy in Na, Nb.
  rewrite Xa, Zlength_correct in Na. rewrite Xb, Zlength_correct in Nb.
  unfold Observation.snapshot_ok. repeat split; lia.
Qed.

Definition queued_rows job := [Got job; DoneRow job; Again job].
Definition due q := flat_map queued_rows (Observation.qa q ++ Observation.qb q).
Definition booked conf rs index used pending q := reserve conf rs index used (pending ++ due q).

Theorem initial_booking bytes conf rs : Input.valid_input bytes conf rs ->
  booked conf rs 0 [] (plan_rows (Input.plans_for conf Protocol.A rs) ++
    plan_rows (Input.plans_for conf Protocol.B rs) ++ lifetime conf) (Observation.queues [] []).
Proof. intro Valid. unfold booked. change (due (Observation.queues [] [])) with (@nil Charge). rewrite app_nil_r. now apply (initial_reserve bytes). Qed.

Lemma book_row bytes conf rs index used token pending q : Input.valid_input bytes conf rs ->
  booked conf rs index used (token :: pending) q ->
  0 <= index < TraceRecordProof.trace_cap /\ booked conf rs (index+1) (token :: used) pending q.
Proof. intros Valid Before. exact (spend _ _ _ _ _ _ _ Valid Before). Qed.

Lemma book_work bytes conf rs index used job pending q : Input.valid_input bytes conf rs ->
  booked conf rs index used (DoneRow job :: Again job :: pending) q ->
  0 <= index /\ index+1 < TraceRecordProof.trace_cap /\
  booked conf rs (index+1) (DoneRow job :: used) (Again job :: pending) q /\
  booked conf rs (index+2) (Again job :: DoneRow job :: used) pending q.
Proof. intros Valid Before. exact (spend_pair _ _ _ _ _ _ _ Valid Before). Qed.

Definition enqueue q job := replace (Input.task_kind job) q (pick (Input.task_kind job) q ++ [job]).

Local Lemma due_put q job : Permutation (queued_rows job ++ due q) (due (enqueue q job)).
Proof.
  change (queued_rows job ++ due q) with (flat_map queued_rows (job :: Observation.qa q ++ Observation.qb q)).
  unfold due, enqueue. apply Permutation_flat_map. destruct (Input.task_kind job); cbn [pick replace Observation.qa Observation.qb].
  - rewrite <- app_assoc. apply Permutation_middle.
  - rewrite app_assoc. apply Permutation_cons_append.
Qed.

Local Lemma due_get t q job tail : pick t q = job :: tail ->
  Permutation (due q) (queued_rows job ++ due (replace t q tail)).
Proof.
  change (queued_rows job ++ due (replace t q tail)) with
    (flat_map queued_rows (job :: Observation.qa (replace t q tail) ++ Observation.qb (replace t q tail))).
  intro Head. unfold due. apply Permutation_flat_map. destruct t; cbn [pick replace Observation.qa Observation.qb] in *;
    rewrite Head; [reflexivity|symmetry; apply Permutation_middle].
Qed.

Theorem book_put bytes conf rs index used job pending q : Input.valid_input bytes conf rs ->
  booked conf rs index used (PutRow job :: queued_rows job ++ pending) q ->
  0 <= index < TraceRecordProof.trace_cap /\ booked conf rs (index+1) (PutRow job :: used) pending (enqueue q job).
Proof.
  intros Valid Before. destruct (book_row _ _ _ _ _ _ _ _ Valid Before) as (Room & Next). split; [exact Room|].
  eapply regroup; [exact Next|]. rewrite <- app_assoc. eapply Permutation_trans; [apply Permutation_app_swap_app|].
  apply Permutation_app_head. apply due_put.
Qed.

Theorem reserve_get conf rs index used pending q t job tail :
  booked conf rs index used pending q -> pick t q = job :: tail ->
  booked conf rs index used (Got job :: DoneRow job :: Again job :: pending) (replace t q tail).
Proof.
  intros Before Head. eapply regroup; [exact Before|].
  eapply Permutation_trans; [apply Permutation_app_head; exact (due_get _ _ _ _ Head)|].
  exact (Permutation_app_swap_app pending (queued_rows job) (due (replace t q tail))).
Qed.

Theorem book_get bytes conf rs index used pending q t job tail : Input.valid_input bytes conf rs ->
  booked conf rs index used pending q -> pick t q = job :: tail ->
  0 <= index < TraceRecordProof.trace_cap /\
  booked conf rs (index+1) (Got job :: used) (DoneRow job :: Again job :: pending) (replace t q tail).
Proof.
  intros Valid Before Head. eapply book_row; [exact Valid|exact (reserve_get _ _ _ _ _ _ _ _ _ Before Head)].
Qed.

Theorem represented_put conf tasks live q r job na nb :
  let out := live ++ [queued_task conf tasks r job] in
  let xa := bumped na (side job) false in let xb := bumped nb (side job) true in
  represents conf tasks live q -> Buffer.buffer_ok (Input.capacity conf) na nb live ->
  0 <= r < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  na + nb < Input.capacity conf -> lane_count (side job) na nb < Input.capacity conf - 1 ->
  represents conf tasks out (enqueue q job) /\ forall past time actor pid,
    Observation.observation_step conf past q (Observation.stamp actor pid time
      (Observation.Enqueue job (Z.to_nat xa) (Z.to_nat xb))) (enqueue q job).
Proof.
  intros out xa xb Images Ok Range Match Room Lane.
  assert (Origin : task_origin conf tasks (queued_task conf tasks r job) job)
    by (exists r; exact (conj Range (conj Match eq_refl))).
  assert (Next : represents conf tasks out (enqueue q job)).
  { intros t. unfold out, enqueue. rewrite BufferPut.lane_items_append.
    change (Buffer.item_b (queued_task conf tasks r job)) with (side job).
    specialize (Images t). destruct t, (Input.task_kind job); cbn [lane_bit Bool.eqb pick replace] in *;
      try solve [rewrite app_nil_r; exact Images]. all: apply Forall2_app; [exact Images|constructor; [exact Origin|constructor]]. }
  split; [exact Next|]. intros. split; [reflexivity|]. eapply represented_snapshot; [exact Next|].
  exact (BufferPut.ok_append _ _ _ _ (queued_task conf tasks r job) Ok I Room Lane).
Qed.

Theorem represented_get conf tasks live q ge b n k x synced written after na nb t i :
  let lane := lane_bit t in let out := remove_Znth i live in
  let xa := reduced na lane false in let xb := reduced nb lane true in
  represents conf tasks live q ->
  get_effect ge b n k x synced written after (Input.capacity conf) na nb live lane i ->
  exists job tail, pick t q = job :: tail /\ Input.task_kind job = t /\
    task_origin conf tasks (Znth i live) job /\ represents conf tasks out (replace t q tail) /\
    forall past time actor pid, Observation.observation_step conf past q (Observation.stamp actor pid time
      (Observation.Dequeue job (Z.to_nat xa) (Z.to_nat xb))) (replace t q tail).
Proof.
  intros lane out xa xb Images (First & _ & Ok & _).
  destruct (BufferLists.get_lane_projection _ _ _ First) as (Head & Other).
  pose proof (Images t) as Taken. fold lane in Taken. rewrite Head in Taken.
  destruct (pick t q) as [|job tail] eqn:Pick; [inversion Taken|].
  inversion Taken as [|? ? ? ? Origin Rest]; subst.
  assert (Kind : Input.task_kind job = t).
  { destruct Origin as (r & _ & _ & E). destruct First as (_ & Bit & _). rewrite E in Bit.
    cbn [Buffer.item_b] in Bit. unfold lane in Bit. destruct (Input.task_kind job), t; first [reflexivity|discriminate Bit]. }
  assert (Next : represents conf tasks out (replace t q tail)).
  { intros s. specialize (Images s). unfold lane, out in *. destruct s, t; cbn [pick replace lane_bit negb] in *;
      first [exact Rest|rewrite <- Other; exact Images]. }
  exists job, tail. refine (conj eq_refl (conj Kind (conj Origin (conj Next _)))).
  intros. cbn [Observation.observation_step Observation.stamp Observation.event]. rewrite Kind.
  exists tail. split; [exact Pick|]. split; [reflexivity|]. exact (represented_snapshot _ _ _ _ _ _ Next Ok).
Qed.
