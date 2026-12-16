From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Memory Values.
From SemFlow Require Import ProcessCore ProductionAdmission ProductionBufferScan ProductionConsumerLog
  ProductionCritical ProductionQueueImage ProductionQueuePool ProductionQueueReplay ProductionTaskImage
  ProductionTraceBudget ProductionTraceFields.
From SemFlow Require Buffer BufferPut ConfigOwned ConfigTask ConfigTaskRefinement Input Observation SharedInit.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.

Local Lemma slot_unique m b pos x y : item_image m b pos x -> item_image m b pos y -> x = y.
Proof.
  destruct x as [a t v p], y as [a' t' v' p'].
  intros (id & Id & Pointer & Kind & Value & Owner) (id' & Id' & Pointer' & Kind' & Value' & Owner').
  cbn [Buffer.item_id Buffer.item_b Buffer.item_value Buffer.item_owner] in *.
  rewrite Int.repr_signed in Value, Value'. rewrite Int64.repr_unsigned in Owner, Owner'.
  assert (t = t') by (destruct t,t'; try reflexivity; rewrite Kind in Kind'; discriminate Kind').
  congruence.
Qed.

(* The semaphore quotas determine both counts. All imports of this backing
   agree on the occupied slots, regardless of unrelated private bytes. *)
Theorem free_live_unique conf tasks s b sid na nb live i xa xb out index :
  free_pool conf tasks s b sid na nb live i -> free_pool conf tasks s b sid xa xb out index ->
  na = xa /\ nb = xb /\ live = out.
Proof.
  intros ((_ & (bytes & Map & Size) & _) & _ & v & raw & m & sem & M & Load & Q & _ & Sem & _ & Qa & Qb & _)
    (_ & _ & w & raw' & m' & sem' & M' & _ & Q' & _ & Sem2 & _ & Qa' & Qb' & _).
  assert (sem' = sem) by congruence. subst sem'.
  assert (v = bytes) by congruence. assert (w = bytes) by congruence. subst v w.
  assert (na = xa) by lia. assert (nb = xb) by lia. subst xa xb.
  split; [reflexivity|]. split; [reflexivity|].
  assert (Len : 784 <= Z.of_nat (length bytes)) by (rewrite Size; compute; congruence).
  destruct (read_queue_view _ _ _ _ _ _ _ _ _ _ Q Load Len) as (Ok & _ & Slots & _).
  destruct (read_queue_view _ _ _ _ _ _ _ _ _ _ Q' Load Len) as (Ok' & _ & Slots' & _).
  pose proof (BufferPut.counts_sum _ _ _ _ Ok). pose proof (BufferPut.counts_sum _ _ _ _ Ok').
  apply Znth_eq_ext; [lia|]. intros r Bound. exact (slot_unique _ _ _ _ _ (Slots r Bound) (Slots' r ltac:(lia))).
Qed.

Local Lemma key_unique {A B} (f : A -> B) xs x y :
  NoDup (map f xs) -> In x xs -> In y xs -> f x = f y -> x = y.
Proof.
  induction xs as [|a xs IH]; [intros _ []|]. intros N X Y E. inversion N as [|? ? Fresh Rest]; subst.
  destruct X as [<-|X], Y as [->|Y]; [reflexivity| | |now apply IH].
  - exfalso. apply Fresh. rewrite E. now apply in_map.
  - exfalso. apply Fresh. rewrite <- E. now apply in_map.
Qed.

Lemma origin_id_unique conf tasks j x y :
  NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  task_origin conf tasks j x -> task_origin conf tasks j y -> Input.task_id x = Input.task_id y.
Proof.
  intros Unique (r & R & (_ & (u & U & Pu & Ku) & _) & X) (s & S & (_ & (v & V & Pv & Kv) & _) & Y).
  rewrite X in Y. unfold ConfigOwned.id_pointer in Y. injection Y as Id _ _ _.
  unfold ConfigTask.known_allocations in Unique. rewrite map_map in Unique.
  pose proof (key_unique _ _ _ _ Unique (Znth_In _ _ R) (Znth_In _ _ S) Id) as Same.
  apply (proj1 (ConfigTaskRefinement.canonical_bytes_detects_duplicate _ _ _ _ U Pu V Pv)). congruence.
Qed.

Lemma booked_member conf rs i used pending q t job : booked conf rs i used pending q ->
  In job (Observation.pick t q) -> In job (Input.tasks rs).
Proof.
  intros (_ & Perm) Member.
  assert (H : In (Got job) (credits conf rs)).
  { eapply Permutation_in; [exact Perm|]. apply in_or_app. right. apply in_or_app. right.
    apply in_flat_map. exists job. split; [apply in_or_app; destruct t; auto|now left]. }
  unfold credits in H. apply in_app_or in H as [Rows|Actors].
  - apply in_flat_map in Rows as (x & X & Row). cbn [task_rows In] in Row. intuition congruence.
  - rewrite !in_app_iff in Actors. destruct Actors as [H|[H|H]]; apply in_map_iff in H as (a & E & _); discriminate E.
Qed.

Theorem represented_head_unique bytes conf rs tasks live q q' t x xs y ys i used pending index paid rest :
  Input.valid_input bytes conf rs -> NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)) ->
  represents conf tasks live q -> represents conf tasks live q' ->
  booked conf rs i used pending q -> booked conf rs index paid rest q' ->
  Observation.pick t q = x :: xs -> Observation.pick t q' = y :: ys -> x = y.
Proof.
  intros Valid Unique Rep Rep' Book Book' X Y.
  destruct (Input.valid_input_bounds _ _ _ Valid) as (_ & _ & _ & _ & _ & _ & Ids).
  eapply (key_unique _ _ _ _ Ids); [eapply (booked_member _ _ _ _ _ _ t _ Book); rewrite X; now left|
    eapply (booked_member _ _ _ _ _ _ t _ Book'); rewrite Y; now left|].
  specialize (Rep t). specialize (Rep' t). rewrite X in Rep. rewrite Y in Rep'.
  destruct (Buffer.lane_items _ live) as [|j tail]; [inversion Rep|].
  inversion Rep; inversion Rep'. eapply origin_id_unique; eassumption.
Qed.
