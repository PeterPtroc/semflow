From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProcessSleep ProductionCollectLoop ProductionCollectStart ProductionConsumerRecord ProductionExecution
  ProductionFairCollection ProductionHeldRow ProductionObservedTimeline ProductionRecordImage ProductionSpawn ProductionTimeline
  ProductionWorkerLog.
From SemFlow Require Observation.
Local Open Scope nat_scope.

(* The PID of an observation is determined by the selected process action.
   The parent is selected for two kinds of observation. Fork returns the PID
   directly, while REAP publishes it in the shared slot. *)
Definition emits call run b t child :=
  match action_at run t with
  | Some (KernelEvent (ProcessAction pid (Forked p))) => child = p
  | Some (KernelEvent (ProcessAction pid CStep)) =>
      if Pos.eq_dec pid (root_pid call) then
        exists i actor id ev result kind na nb, published_image (host_of (at_state run (S t))) b i actor id
          (Int.repr (Z.pos child)) ev result kind na nb
      else child = pid
  | Some (KernelEvent (ProcessAction pid _)) => child = pid
  | _ => False
  end.

Lemma emitter_unique call run b t p q : (Z.pos p <= Int.max_signed)%Z -> (Z.pos q <= Int.max_signed)%Z ->
  emits call run b t p -> emits call run b t q -> p = q.
Proof.
  intros P Q. unfold emits. destruct (action_at run t) as [action|]; [|contradiction].
  destruct action as [event| | |]; try contradiction. destruct event as [|pid op| |]; try contradiction.
  destruct op; try (intros -> ->; reflexivity). destruct (Pos.eq_dec pid (root_pid call)); [|intros -> ->; reflexivity].
  intros (i & a & d & ev & r & k & x & y & First) (j & a' & d' & e' & r' & k' & x' & y' & Second).
  destruct (published_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ First Second) as (_ & _ & _ & Eq & _).
  apply (f_equal Int.signed) in Eq. rewrite !Int.signed_repr in Eq by rep_lia. now injection Eq.
Qed.

Lemma worker_step call run b t child : child <> root_pid call ->
  action_at run t = Some (KernelEvent (ProcessAction child CStep)) -> emits call run b t child.
Proof. intros Ne Act. unfold emits. rewrite Act. destruct (Pos.eq_dec _ _); [contradiction|reflexivity]. Qed.

Lemma occurrence_emits program call run c actors tasks conf i child start records t op : child <> root_pid call ->
  occurrence program call run c actors tasks conf i child start records t op -> emits call run (shared_addr c) t child.
Proof.
  intros Ne Ev. destruct Ev as [t Launch|t op [Put _]|t op [Get _]|t sid job Commit|t sid Commit|t Exit Empty|t j jm index na nb Time Wait Row].
  - unfold emits. rewrite (proj1 Launch). reflexivity.
  - destruct Put as (j & job & put & index & jm & na & nb & _ & _ & _ & _ & _ & _ & _ & Pub & _).
    apply worker_step; [exact Ne|exact (proj1 Pub)].
  - apply worker_step; [exact Ne|]. destruct Get as (index & jm & na & nb & [(_ & Slot)|(j & job & x & _ & _ & _ & [(_ & Slot)|(_ & Slot)])]);
      destruct Slot as (prog & dash & _ & _ & _ & _ & _ & Pub & _); exact (proj1 Pub).
  - unfold emits. rewrite (proj1 Commit). reflexivity.
  - unfold emits. rewrite (proj1 Commit). reflexivity.
  - unfold emits. rewrite (proj1 Exit). reflexivity.
  - destruct Row as [(dash & _ & _ & _ & (Space & Pub & Write & _) & Own) _].
    unfold emits. rewrite (proj1 Pub). destruct (Pos.eq_dec _ _); [|contradiction].
    do 8 eexists. eapply publication_image; [exact Space| | |exact Pub|exact Write|exact Own]; discriminate.
Qed.

Theorem one_observation program call run conf records c start finish n sid actors tasks ids last f :
  launched program call run conf records c start finish n sid actors tasks ids ->
  observed_timeline program call run conf records c start actors tasks ids last f ->
  forall t, length (f t) <= 1.
Proof.
  intros [_ _ _ _ _ _ _ _ _ _ History _ _ _] (Source & Different & _) t.
  destruct (launch_history_index _ _ _ _ History) as (_ & Launch).
  assert (Origin : forall item, In item (f t) -> exists p,
    Observation.who item = ProductionAllocation.worker_key ids actors p /\ (Z.pos p <= Int.max_signed)%Z /\
    emits call run (shared_addr c) t p).
  { intros item Member. destruct (Source _ _ Member) as (_ & _ & p & _ & Who & _ & i & _ & At & Ev).
    destruct (Launch _ _ At) as (j & _ & _ & Ne & Bound & _).
    exists p. split; [exact Who|]. split; [exact Bound|]. eapply occurrence_emits; [exact Ne|exact Ev]. }
  specialize (Different t). destruct (f t) as [|a [|b rest]]; [simpl; lia|simpl; lia|].
  destruct (Origin a ltac:(now left)) as (p & A & P & First).
  destruct (Origin b ltac:(right; now left)) as (q & B & Q & Second).
  pose proof (emitter_unique _ _ _ _ _ _ P Q First Second) as Eq. subst q.
  inversion Different as [|? ? NotIn _]. exfalso. apply NotIn. left. now rewrite A, B.
Qed.
