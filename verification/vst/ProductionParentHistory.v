From SemFlow Require Import ProductionRootActions ProductionRootSpan.
From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From SemFlow Require Import ProcessCore ProductionActionSpan ProductionAllocation ProductionBalances
  ProductionCollectLoop ProductionCollectResume ProductionExecution ProductionParentOwners ProductionPublicImage
  ProductionReapSlots ProductionSpawn.
From SemFlow Require ConfigActors ConfigTask Input.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.

Lemma reaped_actor ids actors slots i child :
  Zlength ids = Zlength actors -> NoDup ids -> tracks_forks ids slots ->
  0 <= i < Zlength slots -> Znth i slots = Some child ->
  worker_key ids actors child = ConfigActors.actor_key (Znth i actors).
Proof.
  intros Size Distinct (_ & _ & _ & Lookup) Range Entry. specialize (Lookup i child Range Entry).
  rewrite !Zlength_correct in Size. pose proof (worker_keys ids actors Distinct ltac:(lia)) as Keys.
  pose proof (f_equal (fun xs => nth_error xs (Z.to_nat i)) Keys) as E. cbn beta in E.
  rewrite !nth_error_map, Lookup in E. destruct (nth_error actors (Z.to_nat i)) as [a|] eqn:Cell; [|discriminate E].
  unfold Znth. rewrite if_false by lia. erewrite List.nth_error_nth by exact Cell. now injection E.
Qed.

Section Collection.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (c : Collector)
  (sid : Integers.Int.int) (conf : Input.Configuration) (records : list Input.InputRecord) (tasks : list ConfigTask.TaskEntry)
  (ids : list positive) (actors : list ConfigActors.ActorCell) (launch : Z -> positive -> nat -> Prop) (start finish : nat)
  (payload : list (option positive) -> mpred) (reported : Z -> positive -> nat -> nat -> Prop)
  (closed : bool -> nat -> nat -> Prop) (replay : Z -> positive -> nat -> nat -> Prop).
Let chain := parent_chain program run (root_pid call) (shared_addr c) (config_addr c) sid conf records tasks.
Let effect := fun table i child forked j t v =>
  call_history call run actors reported closed table i child forked j t v /\ replay i child forked j.

(* The parent implementation need only describe the two call bodies.
   The actual collection derivation supplies all intervening intervals. *)
Definition parent_calls :=
  (forall i child t u, 0 <= i < Zlength actors -> reported i child t u ->
    chain t u [ConfigActors.actor_key (Znth i actors)]) /\
  (forall bit r w, closed bit r w -> chain r w []).

Theorem collection_chain slots n order final last :
  Zlength ids = Zlength actors -> NoDup ids -> parent_calls ->
  collection call run c launch start finish payload effect slots n order final last -> tracks_forks ids slots ->
  chain n last (map (worker_key ids actors) order).
Proof.
  intros Size Distinct [Report Close] Trace.
  induction Trace as [slots n Empty Head|slots n j u t v i child forked rest final last Range Entry Time Launch Events
    Gap Site Later Effect Tail IH]; intro Tracked.
  - apply parent_gap; [lia|intros j batch Time; lia].
  - destruct (cleared_slots _ _ _ _ Tracked Range Entry) as (Kept & _).
    destruct Effect as [(s & Window & Row & Branch) _].
    pose proof (proj1 Tracked) as Len. specialize (Report i child t s ltac:(lia) Row).
    assert (Suffix : chain s v []).
    { destruct Branch as [[_ Quiet]|[_ (r & w & Bounds & Until & Before & Closed & After)]].
      - apply parent_gap; [lia|exact (deadline_local_quiet _ _ _ _ Quiet)].
      - eapply parent_join with (left := []) (right := []) (t := r); [apply parent_gap; [lia|exact (deadline_local_quiet _ _ _ _ Before)]|].
        eapply parent_join with (left := []) (right := []) (t := w); [exact (Close _ _ _ Closed)|].
        apply parent_gap; [lia|exact (deadline_local_quiet _ _ _ _ After)]. }
    destruct Events as (A & B & _). cbn [map]. rewrite (reaped_actor _ _ _ _ _ Size Distinct Tracked Range Entry).
    eapply parent_join with (left := []) (right := _ :: _) (t := t); [apply parent_gap; [lia|exact (proj1 Gap)]|].
    eapply parent_join with (left := [_]) (right := map (worker_key ids actors) rest) (t := s); [exact Report|].
    exact (parent_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ Suffix (IH Kept)).
Qed.

Theorem collection_owners n order final last picked :
  let plan := fork_plan (root_pid call) ids actors records order picked in
  Zlength ids = Zlength actors -> launch_history launch start ids finish -> (finish <= n)%nat ->
  no_commit run (root_pid call) start n -> tracks_forks ids (map Some ids) -> parent_calls ->
  collection call run c launch start finish payload effect (map Some ids) n order final last ->
  public_interval program (shared_addr c) (config_addr c) tasks run start last ->
  parent_step program call run (shared_addr c) (config_addr c) sid conf records tasks start last plan /\
  balance run start plan (root_pid call) last = [].
Proof.
  intros plan Size History Later Quiet Tracks Calls Trace Interval.
  pose proof (proj1 (launch_history_index _ _ _ _ History)) as Distinct.
  pose proof (collection_chain _ _ _ _ _ Size Distinct Calls Trace Tracks) as Loop.
  assert (Time : (start <= finish)%nat) by (clear -History; induction History; lia).
  apply parent_owners; [|exact Interval].
  eapply parent_join with (left := []) (right := map (worker_key ids actors) order) (t := n);
    [apply parent_gap; [lia|exact Quiet]|exact Loop].
Qed.
End Collection.
