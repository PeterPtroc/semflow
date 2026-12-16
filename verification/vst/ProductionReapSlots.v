From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From SemFlow Require Import MainReapTable ProductionSpawn.

Local Open Scope Z_scope.

(* The original fork order is immutable. A hole in the private table means
   that the corresponding child has already been consumed by waitpid. *)
Definition tracks_forks (ids : list positive) slots :=
  Zlength slots = Zlength ids /\ NoDup (outstanding slots) /\
  Forall (fun x => Z.pos x <= Int.max_signed) (outstanding slots) /\
  forall i child, 0 <= i < Zlength slots -> Znth i slots = Some child ->
    nth_error ids (Z.to_nat i) = Some child.

Lemma initial_slots ids : NoDup ids -> Forall (fun x => Z.pos x <= Int.max_signed) ids ->
  tracks_forks ids (map Some ids).
Proof.
  intros Unique Bound. unfold tracks_forks. rewrite Zlength_map, (proj2 (spawn_fills_pid_table ids)).
  refine (conj eq_refl (conj Unique (conj Bound _))). intros i child Range Entry.
  rewrite Zlength_correct in Range.
  destruct (nth_error ids (Z.to_nat i)) as [x|] eqn:At.
  - assert (Lookup : nth_error (map Some ids) (Z.to_nat i) = Some (Some x)) by (now rewrite nth_error_map, At).
    unfold Znth in Entry. rewrite if_false in Entry by lia.
    rewrite (@List.nth_error_nth _ _ _ _ _ Lookup) in Entry. exact Entry.
  - apply nth_error_None in At. lia.
Qed.

Local Lemma remove_one ids child : NoDup ids -> In child ids ->
  NoDup (remove Pos.eq_dec child ids) /\ Zlength ids = 1 + Zlength (remove Pos.eq_dec child ids).
Proof.
  induction 1 as [|x xs Fresh Unique IH]; [contradiction|]. intro Member. cbn [remove].
  destruct (Pos.eq_dec child x) as [->|Other].
  - rewrite notin_remove by exact Fresh. split; [exact Unique|rewrite Zlength_cons; lia].
  - destruct Member as [Same|InTail]; [congruence|]. destruct (IH InTail) as [Rest Size].
    split; [constructor; [|exact Rest]|rewrite !Zlength_cons; lia].
    intro Inside. apply Fresh. exact (proj1 (in_remove _ _ _ _ Inside)).
Qed.

Theorem cleared_slots ids slots i child : tracks_forks ids slots ->
  0 <= i < Zlength slots -> Znth i slots = Some child ->
  let next := upd_Znth i slots None in
  tracks_forks ids next /\ Zlength (outstanding next) = Zlength (outstanding slots) - 1 /\
  ~ In child (outstanding next).
Proof.
  intros (Length & Unique & Bounds & At) Range Entry next.
  assert (Member : In child (outstanding slots)) by (apply outstanding_iff; rewrite <- Entry; now apply Znth_In).
  destruct (remove_one _ _ Unique Member) as (Rest & Size).
  pose proof (proj2 (clear_pid_cell slots i child Range Entry Unique)) as Removed. fold next in Removed.
  unfold tracks_forks. rewrite Removed. split; [|split; [lia|apply remove_In]].
  unfold next. rewrite upd_Znth_Zlength by lia. refine (conj Length (conj Rest (conj _ _))).
  - rewrite Forall_forall in *. intros x Inside. apply Bounds. exact (proj1 (in_remove _ _ _ _ Inside)).
  - intros z x Bound Cell. destruct (Z.eq_dec z i) as [->|Away].
    + rewrite Znth_upd_Znth_same in Cell by lia. discriminate Cell.
    + rewrite Znth_upd_Znth_diff in Cell by lia. exact (At z x Bound Cell).
Qed.

Theorem slot_launch launch start ids finish slots i child :
  launch_history launch start ids finish -> tracks_forks ids slots ->
  0 <= i < Zlength slots -> Znth i slots = Some child ->
  exists forked, (start <= forked < finish)%nat /\ launch i child forked.
Proof.
  intros History (_ & _ & _ & At) Bound Entry.
  pose proof (proj2 (launch_history_index _ _ _ _ History) _ _ (At i child Bound Entry)) as Found.
  now rewrite Z2Nat.id in Found by lia.
Qed.
