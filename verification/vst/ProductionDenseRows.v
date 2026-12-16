From Coq Require Import Lia List Sorting.Permutation ZArith.
From SemFlow Require Import ProductionChangeOrder ProductionCollectLoop ProductionCritical ProductionEmitter ProductionExecution
  ProductionFairCollection ProductionMutexInterval ProductionObservedTimeline ProductionPublicScan ProductionRowCount
  ProductionRowReceipt ProductionSections ProductionStoredRow ProductionTimeline.
From SemFlow Require Input Observation ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

Definition consecutive (stored : Z -> Observation.Point -> Prop) start events :=
  forall n e, nth_error events n = Some e -> stored (start + Z.of_nat n) e.

Section Dense.
Context (f : Samples) (last : nat) (count : Z) (at_slot : nat -> Z -> Prop) (stored : Z -> Observation.Point -> Prop).
Hypothesis One : forall t, (length (f t) <= 1)%nat.
Hypothesis ExistsRow : forall t e, In e (f t) -> logged e = true -> exists r, at_slot t r.
Hypothesis Slot : forall t e r, In e (f t) -> logged e = true -> at_slot t r -> r < count /\ stored r e.
Hypothesis Order : forall t u e x r s, (t < u)%nat -> In e (f t) -> In x (f u) -> logged e = true -> logged x = true ->
  at_slot t r -> at_slot u s -> r < s.

(* The free capacity at each cut bounds the number of remaining rows.
   Equality forces the first visible event to use the first free slot. *)
Lemma row_capacity first low : (first <= last)%nat -> low <= count ->
  (forall t e r, (first <= t)%nat -> In e (f t) -> logged e = true -> at_slot t r -> low <= r) ->
  let rows := visible_rows (interval f first last) in
  low + Z.of_nat (length rows) <= count /\ (count <= low + Z.of_nat (length rows) -> consecutive stored low rows).
Proof.
  remember (last-first)%nat as len. revert first low Heqlen.
  induction len as [|len IH]; intros first low Size Bound Limit Min; cbn zeta.
  - unfold interval, visible_rows. rewrite <- Size. cbn [seq flat_map filter length]. split; [lia|].
    intros _ [|n] e Eq; discriminate Eq.
  - rewrite interval_step by lia. unfold visible_rows. rewrite filter_app.
    assert (Skip : filter logged (f first) = nil ->
      low + Z.of_nat (length (filter logged (f first) ++ filter logged (interval f (S first) last))) <= count /\
      (count <= low + Z.of_nat (length (filter logged (f first) ++ filter logged (interval f (S first) last))) ->
      consecutive stored low (filter logged (f first) ++ filter logged (interval f (S first) last)))).
    { intros ->. exact (IH (S first) low ltac:(lia) ltac:(lia) Limit ltac:(intros t e r T; apply Min; lia)). }
    destruct (f first) as [|e es] eqn:Here; [apply Skip; reflexivity|].
    assert (Member : In e (f first)) by (rewrite Here; now left).
    pose proof (single_point f first e One Member) as Single. rewrite Here in Single. injection Single as ->.
    destruct (logged e) eqn:Visible; [|apply Skip; cbn [filter]; now rewrite Visible].
    cbn [filter]. rewrite Visible. cbn [app length].
    destruct (ExistsRow first e Member Visible) as (r & At).
    destruct (Slot first e r Member Visible At) as (Fit & Saved). pose proof (Min _ _ _ (Nat.le_refl _) Member Visible At).
    destruct (IH (S first) (r+1) ltac:(lia) ltac:(lia) ltac:(lia)) as (Cap & Dense).
    { intros u x s U There V Next. pose proof (Order first u e x r s ltac:(lia) Member There Visible V At Next). lia. }
    unfold visible_rows in Cap,Dense. split; [lia|]. intros Full [|n] x Eq.
    + injection Eq as <-. replace (low + Z.of_nat 0) with r by lia. exact Saved.
    + replace (low + Z.of_nat (S n)) with (r+1 + Z.of_nat n) by lia. exact (Dense ltac:(lia) n x Eq).
Qed.
End Dense.

Definition row_table program conf b cfg actors tasks ids view count events :=
  count = Z.of_nat (length (visible_rows events)) /\
  consecutive (stored_row program conf b cfg actors tasks ids view) 0 (visible_rows events).

Theorem collected_rows points program call run conf records c start finish n sid actors tasks ids last na nb live count f stock :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> Input.valid_input (input_image call) conf records ->
  launched program call run conf records c start finish n sid actors tasks ids ->
  observed_timeline program call run conf records c start actors tasks ids last f ->
  free_pool conf tasks (at_state run start) (shared_addr c) sid 0 0 nil 0 ->
  client_interval program (shared_addr c) run start last ->
  history run (shared_addr c) sid conf tasks start last na nb live count ->
  accounted_pool program (shared_addr c) (config_addr c) tasks run conf records stock last na nb live count ->
  Observation.normal_timeline conf records (interval f start last) ->
  row_table program conf (shared_addr c) (config_addr c) actors tasks ids
    (ProcessCore.mapping (host_of (at_state run last))) count (interval f start last).
Proof.
  intros Linked Exec Valid Launch Observed Initial Client Steps (_ & q & used & _ & (Size & _) & Perm) Normal.
  pose proof (normal_row_count _ _ _ _ Valid Normal) as Len. apply Permutation_length in Perm. rewrite app_length in Perm.
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Times.
  destruct (row_capacity f last count (fun t => receipt run (shared_addr c) t last)
    (stored_row program conf (shared_addr c) (config_addr c) actors tasks ids (ProcessCore.mapping (host_of (at_state run last))))
    (one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed)
    (stored_exists points program call run conf records c start sid actors tasks ids last na nb live count f
      Linked Exec Observed Initial Client Steps)
    ltac:(intros t e r Here Visible Row; destruct (observed_slot points program call run conf records c start finish n sid
      actors tasks ids last na nb live count f Linked Exec Launch Observed Initial Client Steps t e r Here Visible Row)
        as (Bound & Stored & _); exact (conj Bound Stored))
    (stored_order points program call run conf records c start finish n sid actors tasks ids last na nb live count f
      Linked Exec Launch Observed Initial Client Steps) start 0 Times ltac:(lia)
    ltac:(intros t e r T Here Visible Row; exact (proj1 (proj1 Row)))) as (Cap & Full).
  split; [lia|apply Full; lia].
Qed.
