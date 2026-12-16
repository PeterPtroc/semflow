From Coq Require Import Lia List PArith String ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionAllocation ProductionCast ProductionChangeOrder
  ProductionCollectLoop ProductionCollectStart ProductionDecodeInterval ProductionDecodeJobs ProductionDecodeNames
  ProductionDecodeRow ProductionDecodeTasks ProductionEmitter ProductionExecution ProductionFairCollection
  ProductionLifeSamples ProductionLifetime ProductionLoggedRow ProductionObservedTimeline ProductionPublicImage
  ProductionResults ProductionResultWord ProductionRowCount ProductionSleepSchedule ProductionWorkerDispatch ProductionSpawn ProductionTimeline ProductionWorkerLog.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Definition decode_action w who now after :=
  match PTree.get who (processes w) with
  | Some p => match life p with
    | Running st => decode_row (read_actor (state_mem st)) (read_task (state_mem st)) now after
    | _ => [] end
  | None => [] end.

Lemma logged_action program call run c actors tasks conf i child start records t op :
  occurrence program call run c actors tasks conf i child start records t op -> (0 <= log_code op)%Z ->
  exists who, (who = root_pid call \/ who = child) /\ action_at run t = Some (KernelEvent (ProcessAction who CStep)).
Proof.
  destruct 1 as [t Launch|t op [Put _]|t op [Get _]|t sid job Commit|t sid Commit|t Exit Empty|t j jm index na nb Time Wait Row];
    cbn [log_code]; intro Pos; try lia.
  - destruct Put as (j & job & put & index & jm & na & nb & _ & _ & _ & _ & _ & _ & _ & Pub & _).
    exists child. split; [now right|exact (proj1 Pub)].
  - exists child. split; [now right|].
    destruct Get as (index & jm & na & nb & [(_ & Slot)|(j & job & x & _ & _ & _ & [(_ & Slot)|(_ & Slot)])]);
      destruct Slot as (prog & dash & _ & _ & _ & _ & _ & Pub & _); exact (proj1 Pub).
  - destruct Row as [(dash & _ & _ & _ & (Space & Pub & Write & _) & Own) _].
    exists (root_pid call). split; [now left|exact (proj1 Pub)].
Qed.

Section Collection.
Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point) (program : Clight.program)
  (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration) (records : list Input.InputRecord)
  (c : Collector) (start finish n : nat) (sid : int) (actors : list ConfigActors.ActorCell)
  (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat) (f : Samples).
Let actor := worker_key ids actors.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Valid : ProductionComposition.valid_invocation call conf records.
Hypothesis Healthy : ProductionComposition.fault_free run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Public : public_interval program (shared_addr c) (config_addr c) tasks run start last.
Hypothesis Observed : observed_timeline program call run conf records c start actors tasks ids last f.
Hypothesis Normal : Observation.normal_timeline conf records (interval f start last).

Lemma birth_before t e child : In e (f t) -> In child ids -> Observation.who e = actor child ->
  Observation.event e <> Observation.Spawn -> exists j, start <= j < t /\
    action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))).
Proof.
  intros Here Member Who Later. pose proof (proj1 (proj1 Observed t e Here)) as Time.
  pose proof (assigned_actors _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Table. fold actor in Table.
  assert (Exists : Input.actor_exists conf (actor child)) by (apply roster_spec; rewrite <- Table; now apply in_map).
  assert (Unique : NoDup (map (fun p => Input.actor_name (actor p)) ids)) by
    (rewrite <- map_map, Table; exact (roster_names _ _ _ Valid)).
  pose proof (single_point f t e (one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed) Here) as Single.
  destruct Observed as (Source & _ & _ & _ & All & _).
  pose proof (proj2 (All _ Exists)) as Life. fold actor in Life. rewrite (ProductionLifeSamples.self_cast ids actor child Unique Member) in Life.
  destruct Life as (tm & rest & Order & _).
  rewrite (interval_split f start t last ltac:(lia)), (interval_step f t last ltac:(lia)), Single, filter_app in Order.
  assert (Early : In (Observation.stamp (actor child) (Z.pos child) tm Observation.Spawn) (interval f start t)).
  {
    enough (H : In (Observation.stamp (actor child) (Z.pos child) tm Observation.Spawn)
      (filter (fun x => Input.actor_key_eqb (Observation.who x) (actor child)) (interval f start t)))
      by exact (proj1 (proj1 (filter_In _ _ _) H)).
    destruct (filter _ (interval f start t)) as [|a l]; cbn [app] in Order.
    - cbn [filter] in Order. rewrite Who in Order. unfold Input.actor_key_eqb in Order.
      rewrite String.eqb_refl in Order. injection Order as Same _. exfalso. apply Later. rewrite Same. reflexivity.
    - injection Order as Same _. now left. }
  apply interval_members in Early as (j & Range & Mark).
  destruct (Source j _ Mark) as (_ & _ & p & _ & _ & P & i & _ & _ & Occ).
  cbn [Observation.stamp Observation.pid] in P. injection P as <-.
  exists j. split; [exact Range|exact (ProductionLifeSamples.occurrence_life _ _ _ _ _ _ _ _ _ _ _ _ _ Occ)].
Qed.

Theorem logged_sample t e : In e (f t) -> logged e = true -> exists who,
  action_at run t = Some (KernelEvent (ProcessAction who CStep)) /\
  decode_action (host_of (at_state run t)) who (run_time run t) (host_of (at_state run (S t))) = [e].
Proof.
  intros Here Visible. destruct (proj1 Observed t e Here) as (Time & Clock & child & InIds & Who & PID & cell & Range & At & Ev).
  assert (Pos : (0 <= log_code (Observation.event e))%Z) by
    (unfold logged, Observation.csv_fields in Visible; destruct (Observation.event e); try discriminate Visible; cbn [log_code]; lia).
  destruct (logged_action _ _ _ _ _ _ _ _ _ _ _ _ _ Ev Pos) as (who & Either & Act).
  destruct (birth_before t e child Here InIds Who ltac:(intro Eq; rewrite Eq in Pos; cbn [log_code] in Pos; lia)) as (j & Before & Fork).
  destruct (action_running _ _ _ _ _ _ _ Exec Act) as (p & st & Found & Live).
  pose proof (interval_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Public j child t who Before
    ltac:(lia) Fork Either p st Found Live) as Reads.
  pose proof (interval_backing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Launch Public (S t) ltac:(lia)) as Back.
  pose proof (parsed _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Prefix.
  pose proof (unique_text _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Unique.
  destruct (occurrence_image _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Ev Pos) as (_ & i & id & x & y & Fields & Image).
  destruct (proj2 (launch_history_index _ _ _ _ (all_forks _ _ _ _ _ _ _ _ _ _ _ _ _ Launch)) _ _ At) as (_ & _ & _ & _ & Fit & _).
  assert (Member : In e (interval f start last)) by (apply interval_members; exists t; auto).
  pose proof (normal_result_word _ _ _ _ _ Valid Normal Member) as Value.
  assert (Job : matches_job (Observation.event e) (read_task (state_mem st) (actor_at (config_addr c) cell) id)).
  { pose proof (normal_jobs _ _ _ _ Normal Member) as Known. pose proof (proj1 Fields) as Text.
    unfold known_job in Known. destruct (Observation.event e); try exact I;
      destruct Text as (k & Index & Match & ->); exact (configured_job _ _ _ _ _ _ _ Prefix Reads Unique cell k _ Index Known Match). }
  exists who. split; [exact Act|]. unfold decode_action. unfold current_process in Found. rewrite Found, Live.
  rewrite (published_decode _ _ _ _ _ _ _ _ _ _ _ _ (read_actor (state_mem st)) (read_task (state_mem st)) _ _ Back Fit Fields Value Job Image).
  rewrite (configured_actor _ _ _ _ _ _ _ Prefix Reads cell Range),
    <- (assigned_cell _ _ _ _ _ _ _ _ _ _ _ _ _ Launch cell child Range At), <- Who, <- Clock, <- PID.
  destruct e. reflexivity.
Qed.
End Collection.
