From Coq Require Import Lia List PArith Sorting.Permutation ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionBalances ProductionCritical
  ProductionExecution ProductionMutexInterval ProductionPermitInterval ProductionSections ProductionSectionScan
  ProductionSemop ProductionTraceBudget SysV.
From SemFlow Require ProductionDiagnostics.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Peers can be scheduled, including interrupted waits, throughout a
   section. A successful wait would require a free mutex at that time. *)
Lemma held_excludes_commit points program call run b sid conf tasks start last first pid ac na nb live i :
  execution program (linux points) call run -> client_interval program b run (S first) last ->
  opened run b sid conf tasks start last first pid ac na nb live i ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  forall j peer batch, S first <= j < last ->
    action_at run j <> Some (KernelEvent (ProcessAction peer (SemopEnded batch Committed))).
Proof.
  intros Exec Client (_ & Lt & Acquire & Event & Quiet) (Attached & Live & _) j peer batch Range Act.
  assert (Prefix : client_interval program b run (S first) j) by (intros k e R; apply Client; lia).
  assert (Held : permit_interval run (Some pid) (S first) j) by (intros k p op R; apply Quiet; lia).
  assert (One : client_interval program b run j (S j)) by (intros k e R; apply Client; lia).
  destruct (critical_prefix _ _ _ _ first j _ _ _ _ Exec ltac:(lia) Attached Live Acquire Event Prefix Held)
    as (_ & _ & Here & Locked).
  destruct (observed_commit _ _ _ _ _ _ _ _ _ _ Exec Here Locked One Act) as (_ & [(Eq & _)|(Eq & _)]);
    [discriminate Eq|].
  destruct (Quiet _ _ _ Range Act) as (who & E & Ne). congruence.
Qed.

Theorem section_balances points program call run b sid conf tasks start last first pid ac na nb live i plan rel :
  execution program (linux points) call run -> client_interval program b run (S first) last ->
  opened run b sid conf tasks start last first pid ac na nb live i ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> batch_event run last pid sid rel Committed ->
  NoDup (participants plan) -> In pid (participants plan) ->
  exists rest, Permutation (balances run start plan first) (balance run start plan pid first ++ rest) /\
    Permutation (balances run start plan (S last))
      (settle (taken_at plan last) rel (balance run start plan pid first) ++ rest).
Proof.
  intros Exec Client Open Free Release Unique Member.
  pose proof (held_excludes_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Client Open Free) as Inside.
  destruct Open as (Steps & Lt & Acquire & Event & Quiet).
  pose proof (proj1 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)) as Lo.
  destruct (in_split _ _ Member) as (l & r & Eq). rewrite Eq in Unique.
  pose proof (NoDup_remove_2 _ _ _ Unique) as Apart.
  assert (Same : flat_map (fun p => balance run start plan p (S last)) (l ++ r) =
                 flat_map (fun p => balance run start plan p first) (l ++ r)).
  { rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros p InRest.
    apply balance_quiet; [lia|]. intros j batch Range Act.
    destruct (Nat.eq_dec first j) as [<-|NotFirst]; [pose proof (proj1 Event); congruence|].
    destruct (Nat.eq_dec last j) as [<-|NotLast]; [pose proof (proj1 Release); congruence|].
    exact (Inside j p batch ltac:(lia) Act). }
  exists (flat_map (fun p => balance run start plan p first) (l ++ r)). unfold balances. rewrite Eq.
  assert (Move : Permutation (l ++ pid :: r) (pid :: l ++ r)) by (symmetry; apply Permutation_middle).
  split; eapply Permutation_trans; [apply Permutation_flat_map; exact Move| |apply Permutation_flat_map; exact Move|];
    cbn [flat_map]; [reflexivity|].
  rewrite Same, (balance_commit run start plan pid last sid rel ltac:(lia) Release),
    (balance_held run start plan pid first last sid ac ltac:(lia) Acquire Event Quiet). reflexivity.
Qed.
