From Coq Require Import Lia List Sorting.Permutation ZArith.
From VST.zlist Require Import sublist.
From compcert Require Import Integers.
From SemFlow Require Import ProductionDecodeNames ProductionDecodeRow ProductionDecodeTasks ProductionProducerPlan
  ProductionResultWord ProductionTaskLoads ProductionWorkerDispatch.
From SemFlow Require ConfigActors ConfigOwned ConfigReadPrefix ConfigTask ConfigTaskRefinement Input Observation ProductionPublicRows.
#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.

Definition known_job jobs e := match Observation.event e with
  | Observation.RequestPut j | Observation.Enqueue j _ _ | Observation.Dequeue j _ _ | Observation.Result j _ => In j jobs
  | _ => True end.

Local Lemma producer_jobs a p d t jobs history : Observation.producer_history a p d t jobs history ->
  forall all, incl jobs all -> Forall (known_job all) history.
Proof.
  induction 1; intros all Sub; repeat first [apply Forall_cons | apply Forall_nil | exact I |
    solve [apply Sub; now left] | solve [apply IHproducer_history; intros x InTail; apply Sub; now right]].
Qed.

Local Lemma consumer_jobs a p d t history all : Observation.consumer_history a p d t history ->
  (forall e, In e history -> forall j v, Observation.event e = Observation.Result j v -> In j all) ->
  Forall (known_job all) history.
Proof.
  induction 1; intro Sub.
  - repeat first [apply Forall_cons | apply Forall_nil | exact I].
  - assert (Here : In j all).
    { eapply Sub; [right; right; right; left; reflexivity|reflexivity]. }
    repeat first [apply Forall_cons | exact Here | exact I].
    apply IHconsumer_history. intros e InTail. apply Sub. right; right; right; now right.
Qed.

Lemma normal_jobs conf rs events e : Observation.normal_timeline conf rs events -> In e events -> known_job (Input.tasks rs) e.
Proof.
  intros (_ & _ & Perm & Known & pid & Actors & _) Here.
  destruct (proj2 (Actors (Observation.who e) (Known _ Here))) as (t & history & Eq & Life).
  assert (Member : In e (Observation.stamp (Observation.who e) (pid (Observation.who e)) t Observation.Spawn :: history)).
  { rewrite <- Eq. apply filter_In. split; [exact Here|apply String.eqb_refl]. }
  destruct Member as [Same|Member]; [rewrite <- Same; exact I|].
  apply Forall_forall with (l := history) (x := e); [|exact Member].
  destruct (Input.role (Observation.who e)).
  - eapply producer_jobs; [exact Life|]. intros x Sub. apply filter_In in Sub. exact (proj1 Sub).
  - eapply consumer_jobs; [exact Life|]. intros x Tail j v At. eapply Permutation_in; [exact Perm|].
    eapply result_member; [|exact At].
    apply (proj1 (filter_In (fun x => Input.actor_key_eqb (Observation.who x) (Observation.who e)) x events)).
    rewrite Eq. now right.
Qed.

Section Config.
Context (accepted : list String.string) (conf : Input.Configuration) (rs : list Input.InputRecord)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (m : Memory.Mem.mem) (cfg : Values.block).
Hypothesis Prefix : ConfigReadPrefix.prefix_matches accepted (ConfigReadPrefix.AfterHeader conf rs actors tasks).
Hypothesis Reads : config_reads m cfg actors tasks conf.
Hypothesis Unique : NoDup (map ConfigOwned.id_block (ConfigTask.known_allocations tasks)).

Lemma configured_actor i : 0 <= i < Zlength actors -> read_actor m (actor_at cfg i) = ConfigActors.actor_key (Znth i actors).
Proof.
  intro Range. destruct Prefix as (Tokens & Listed & _ & Order & _).
  destruct (ConfigReadPrefix.configuration_bounds _ _ _ Tokens) as [Bounds _].
  destruct (ConfigReadPrefix.ordered_actors_fit _ _ Bounds Listed Order) as [_ Valid].
  apply actor_read; [exact (Forall_Znth _ _ i Range Valid)|exact (proj1 Reads i Range)].
Qed.

Theorem configured_job cell j job : 0 <= j < Zlength tasks -> In job (Input.tasks rs) ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
  read_task m (actor_at cfg cell) (ProductionPublicRows.task_text tasks j) = job.
Proof.
  intros Index Member Match. destruct (assigned_actor _ _ _ _ _ _ Prefix Member) as (Fit & Name).
  pose proof Prefix as (Tokens & Listed & _ & Order & Table & _).
  destruct (ConfigReadPrefix.configuration_bounds _ _ _ Tokens) as [Bounds _].
  destruct (ConfigReadPrefix.ordered_actors_fit _ _ Bounds Listed Order) as [[_ Len] _].
  eapply task_read; [exact Reads|exact Unique| |exact Index|exact Match|lia| |].
  - rewrite (Forall2_Zlength Table), Zlength_correct. destruct Tokens. lia.
  - rewrite (configured_actor _ Fit), Name. reflexivity.
  - destruct Tokens. match goal with D : Input.data_records _ _ _ |- _ =>
      pose proof (Input.configured_task_results _ _ _ D) as All end.
    rewrite Forall_forall in All. specialize (All _ Member). unfold Input.process_task in All.
    change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
Qed.
End Config.
