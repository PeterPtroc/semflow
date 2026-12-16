From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionActorLaunch ProductionActorStack ProductionAllocation
  ProductionCollectLoop ProductionCollectStart ProductionDecodeInterval ProductionDecodeJobs ProductionDecodeNames
  ProductionExecution ProductionFairCollection ProductionFamily ProductionLifetime ProductionPublicImage
  ProductionSpawn ProductionWorkerDispatch ProductionWorkerLog.
From SemFlow Require MainClight MainForkEntry ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics ProgramLink.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope nat_scope.

Definition read_worker st := match stack_at st with
  | ChildFrame te => match PTree.get MainClight._config te, PTree.get MainClight._i te with
    | Some (Vptr cfg _), Some (Vlong i) => Some (read_actor (state_mem st) (actor_at cfg (Int64.unsigned i)))
    | _, _ => None end
  | _ => None end.
Definition worker_sample w pid now op := match PTree.get pid (processes w) with
  | Some p => match life p with
    | Running st => match read_worker st with
      | Some key => [Observation.stamp key (Z.pos pid) now op] | None => [] end
    | _ => [] end
  | None => [] end.
Definition is_worker w pid := match PTree.get pid (processes w) with
  | Some p => match parent_pid p with Some parent => negb (Pos.eqb pid parent) | None => false end
  | None => false end.

Section Collection.
Context (points : TimedHost -> TimedEvent -> TimedHost -> list Observation.Point) (program : Clight.program)
  (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration) (records : list Input.InputRecord)
  (c : Collector) (start finish n : nat) (sid : int) (actors : list ConfigActors.ActorCell)
  (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat).
Let actor := worker_key ids actors.
Let cfg := config_addr c.
Let b := shared_addr c.
Let world t := host_of (at_state run t).
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Healthy : ProductionComposition.fault_free run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Public : public_interval program b cfg tasks run start last.
Let Client := proj1 Public.
Let Window := actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Client.

Local Lemma tail : caller_at (Kseq MainForkEntry.reap_tail (caller c)) = MainOnly.
Proof. destruct (main_frame _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as (le & regs & fd & E & _). rewrite E. reflexivity. Qed.

Local Lemma worker_read cell child j t p st : nth_error ids cell = Some child -> start <= j < t -> t <= last ->
  action_at run j = Some (KernelEvent (ProcessAction (root_pid call) (Forked child))) ->
  current_process (at_state run t) child = Some p -> life p = Running st -> has_worker cfg (Z.of_nat cell) (stack_at st) ->
  forall now op, worker_sample (world t) child now op = [Observation.stamp (actor child) (Z.pos child) now op].
Proof.
  intros At Time End Fork Here Live Frame now op.
  pose proof (interval_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Public j child t child Time End Fork
    (or_intror eq_refl) p st Here Live) as Reads.
  pose proof (table_size _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Size.
  pose proof (actor_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) as Bounds.
  assert (Range : (0 <= Z.of_nat cell < Zlength actors)%Z).
  { rewrite <- Size, Zlength_correct. assert (cell < length ids) by (apply nth_error_Some; congruence). lia. }
  pose proof (configured_actor _ _ _ _ _ _ _ (parsed _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) Reads _ Range) as Key.
  pose proof (assigned_cell _ _ _ _ _ _ _ _ _ _ _ _ _ Launch _ child Range ltac:(now rewrite Nat2Z.id)) as Who.
  unfold worker_sample, world. unfold current_process in Here. rewrite Here,Live. unfold read_worker.
  destruct (stack_at st) as [| |te]; try contradiction. destruct Frame as [Config Index]. rewrite Config,Index.
  unfold MainForkEntry.counter. rewrite Int64.unsigned_repr by rep_lia. fold cfg in Key. rewrite Key, <- Who. reflexivity.
Qed.

Theorem born_sample t parent child : start <= t < last ->
  action_at run t = Some (KernelEvent (ProcessAction parent (Forked child))) ->
  forall now op, worker_sample (world (S t)) child now op = [Observation.stamp (actor child) (Z.pos child) now op].
Proof.
  intros Time Act. destruct (actual_birth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Launch Public t parent child Time Act)
    as (-> & _ & cell & At & _ & _ & _ & te & jm & (_ & Config & _ & Index) & _ & _ & (old & bytes & m & Here & _) & _).
  eapply (worker_read cell child t (S t)); [exact At|lia|lia|exact Act|exact Here|reflexivity|].
  cbn [stack_at MainForkEntry.fork_cont caller_at]. change (has_worker cfg (Z.of_nat cell)
    (match caller_at (Kseq MainForkEntry.reap_tail (caller c)) with NoCall => MainOnly | MainOnly => ChildFrame te | x => x end)).
  rewrite tail. exact (conj Config Index).
Qed.

Lemma member_nonroot child : In child ids -> child <> root_pid call.
Proof.
  intro Member. destruct (In_nth_error _ _ Member) as (cell & At).
  destruct (proj2 (launch_history_index _ _ _ _ (all_forks _ _ _ _ _ _ _ _ _ _ _ _ _ Launch)) _ _ At) as (j & _ & _ & Ne & _).
  exact Ne.
Qed.

Lemma worker_flag t pid op : start <= t < last -> action_at run t = Some (KernelEvent (ProcessAction pid op)) ->
  (is_worker (world t) pid = true <-> pid <> root_pid call).
Proof.
  intros Time Act. destruct (action_running _ _ _ _ _ _ _ Exec Act) as (p & st & Here & Live).
  pose proof (deadline_family _ _ _ _ _ _ _ _ _ _ Exec (initial_pool _ _ _ _ _ _ _ _ _ _ _ _ _ Launch) Client
    ltac:(intros j u v R F; exact (proj1 (Window j u v ltac:(lia) F))) t ltac:(lia) pid p Here) as Family.
  unfold is_worker,world. unfold current_process in Here. rewrite Here. destruct Family as [->|[-> ->]].
  - rewrite negb_true_iff, Pos.eqb_neq. reflexivity.
  - split; congruence.
Qed.

Theorem active_sample t child action : start <= t < last -> action <> CStep -> child <> root_pid call ->
  action_at run t = Some (KernelEvent (ProcessAction child action)) -> In child ids /\
  forall now op, worker_sample (world t) child now op = [Observation.stamp (actor child) (Z.pos child) now op].
Proof.
  intros Time Other Ne Act. pose proof (action_running _ _ _ _ _ _ _ Exec Act) as Live.
  destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ t child Exec Launch (proj1 Time)
    ltac:(intros z ev Z; apply Client; lia) ltac:(intros z p q Z; apply Window; lia) Live)
    as [(Eq & _)|(k & birth & At & Early & Less & Fork & Alive)]; [contradiction|].
  destruct (launched_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ child birth t action Linked Exec Healthy Fork tail
    ltac:(intros j e B; apply Client; lia) Less Alive Other Act) as (p & st & Here & RunningNow & Frame).
  split; [eapply nth_error_In; exact At|]. eapply (worker_read k child birth t); [exact At|lia|lia|exact (proj1 Fork)|exact Here|exact RunningNow|exact Frame].
Qed.
End Collection.
