From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers.
From SemFlow Require Import ProcessCore ProductionAllocation ProductionChangeOrder ProductionCollectLoop ProductionCollectStart
  ProductionCritical ProductionEmitter ProductionExecution ProductionFairCollection ProductionFiled ProductionLoggedRow
  ProductionLogOrder ProductionMutexInterval ProductionObservedTimeline ProductionRecordImage ProductionRowCount ProductionRowCut
  ProductionRowPreservation ProductionRowReceipt ProductionSections ProductionSlotOrder ProductionSpawn ProductionTimeline
  ProductionWorkerDispatch TraceRecordProof.
From SemFlow Require Buffer ConfigActors ConfigTask Input Observation ProductionDiagnostics ProgramLink.
#[local] Existing Instance ConfigActors.actor_cell_default.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

Definition stored_row program conf b cfg actors tasks ids view r e :=
  exists child cell id x y,
    let op := Observation.event e in let a := Znth cell actors in
    0 <= cell < Zlength actors /\ nth_error ids (Z.to_nat cell) = Some child /\
    Observation.who e = worker_key ids actors child /\ Observation.pid e = Z.pos child /\ Z.pos child <= Int.max_signed /\
    encoded program conf tasks a op id x y /\
    shared_row view b r (actor_at cfg cell) id (Int.repr (Z.pos child)) (log_code op) (log_value op) (log_kind a op) x y.

Local Lemma code_phase op next : 0 <= log_code op -> log_code op = log_code next -> phase op = phase next.
Proof. destruct op,next; cbn [log_code phase]; intros; try reflexivity; lia. Qed.

Lemma stored_identity program conf b cfg actors tasks ids s sid a d live i r e f :
  free_pool conf tasks s b sid a d live i ->
  stored_row program conf b cfg actors tasks ids (mapping (host_of s)) r e ->
  stored_row program conf b cfg actors tasks ids (mapping (host_of s)) r f ->
  Observation.who e = Observation.who f /\ phase (Observation.event e) = phase (Observation.event f).
Proof.
  intros (_ & _ & bytes & raw & m & sem & Map & Import & _)
    (p & c & id & x & y & _ & _ & W & _ & P & (_ & _ & _ & A & _) & Read)
    (q & k & ref & u & v & _ & _ & V & _ & Q & (_ & _ & _ & B & _) & Other).
  destruct (Read _ _ _ Map Import) as (_ & _ & PID & Code & _).
  destruct (Other _ _ _ Map Import) as (_ & _ & PID' & Code' & _).
  assert (Int.repr (Z.pos p) = Int.repr (Z.pos q)) as Eq by congruence.
  apply (f_equal Int.signed) in Eq. rewrite !Int.signed_repr in Eq by rep_lia.
  assert (Int.repr (log_code (Observation.event e)) = Int.repr (log_code (Observation.event f))) as Same
    by (unfold vint in Code,Code'; congruence).
  apply (f_equal Int.signed) in Same. rewrite !Int.signed_repr in Same by rep_lia.
  split; [congruence|apply code_phase; [lia|exact Same]].
Qed.

Section Collection.
Context (points : ProcessSleep.TimedHost -> ProcessSleep.TimedEvent -> ProcessSleep.TimedHost -> list Observation.Point) (program : Clight.program) (call : Invocation) (run : ConcreteRun) (conf : Input.Configuration)
  (records : list Input.InputRecord) (c : Collector) (start finish n : nat) (sid : int)
  (actors : list ConfigActors.ActorCell) (tasks : list ConfigTask.TaskEntry) (ids : list positive) (last : nat)
  (na nb : Z) (live : list Buffer.item) (count : Z) (f : Samples).
Let b := shared_addr c.
Let cfg := config_addr c.
Hypothesis Linked : ProgramLink.linked = Some program.
Hypothesis Exec : execution program (linux points) call run.
Hypothesis Launch : launched program call run conf records c start finish n sid actors tasks ids.
Hypothesis Observed : observed_timeline program call run conf records c start actors tasks ids last f.
Hypothesis Initial : free_pool conf tasks (at_state run start) b sid 0 0 nil 0.
Hypothesis Client : client_interval program b run start last.
Hypothesis Steps : history run b sid conf tasks start last na nb live count.
Let stored := stored_row program conf b cfg actors tasks ids (mapping (host_of (at_state run last))).

Lemma observed_slot t e r : In e (f t) -> logged e = true -> receipt run b t last r ->
  r < count /\ stored r e /\ exists child,
    Observation.who e = worker_key ids actors child /\
    filed run (log_owner call child (Observation.event e)) b conf tasks start t (Observation.event e) /\
    segment_row run b sid conf tasks start last (log_owner call child (Observation.event e)) t (Observation.event e) r.
Proof.
  intros Here Visible Row. destruct (proj1 Observed t e Here) as (Time & _ & child & _ & Who & PID & cell & Range & At & Ev).
  assert (Pos : 0 <= log_code (Observation.event e)) by
    (unfold logged, Observation.csv_fields in Visible; destruct (Observation.event e); try discriminate Visible; cbn [log_code]; lia).
  destruct (occurrence_image _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Ev Pos) as (File & i & id & x & y & Fields & Image).
  destruct (filed_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Client (proj2 Time) File)
    as (s & Bound & Written & Segment).
  pose proof (receipt_unique _ _ _ _ _ _ _ Written Row) as ->.
  destruct (receipt_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ Row Image) as (Eq & Saved).
  destruct (proj2 (launch_history_index _ _ _ _ (all_forks _ _ _ _ _ _ _ _ _ _ _ _ _ Launch)) _ _ At) as (j & _ & _ & _ & Fit & _).
  split; [exact Bound|]. split.
  - exists child,cell,id,x,y. exact (conj Range (conj At (conj Who (conj PID (conj Fit (conj Fields Saved)))))).
  - exists child. exact (conj Who (conj File Segment)).
Qed.

Theorem stored_order t u e x r s : (t < u)%nat -> In e (f t) -> In x (f u) -> logged e = true -> logged x = true ->
  receipt run b t last r -> receipt run b u last s -> r < s.
Proof.
  intros Lt Here There A B Row Next.
  destruct (observed_slot _ _ _ Here A Row) as (_ & E & p & Who & File & Left).
  destruct (observed_slot _ _ _ There B Next) as (_ & X & q & Other & _ & Right).
  destruct (compare_slots _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Client _ _ _ _ _ _ _ _ Lt File Row Left Right)
    as [Done|(Quiet & Cases)]; [exact Done|]. exfalso.
  assert (Bad : Observation.who e = Observation.who x /\ (phase (Observation.event x) <= phase (Observation.event e))%nat).
  { destruct Cases as [Eq|(Same & Request & job & v & Result)].
    - subst s. pose proof (sections_free _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Client) as Free.
      destruct (stored_identity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Free E X) as (Key & Phase). split; [exact Key|lia].
    - rewrite Request,Result in Same |- *. change (p=q) in Same. split; [congruence|cbn [phase]; lia]. }
  assert (Ordinary : ~ handoff (Observation.event e)).
  { unfold logged, Observation.csv_fields in A. destruct (Observation.event e); try discriminate A; exact (fun h => h). }
  destruct (phase_commit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Observed (one_observation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Launch Observed)
    Lt Here There (proj1 Bad) Ordinary (proj2 Bad)) as (j & pid & batch & J & Commit). exact (Quiet j pid batch J Commit).
Qed.

Lemma stored_exists t e : In e (f t) -> logged e = true -> exists r, receipt run b t last r.
Proof.
  intros Here Visible. destruct (proj1 Observed t e Here) as (Time & _ & child & _ & _ & _ & cell & _ & _ & Ev).
  assert (Pos : 0 <= log_code (Observation.event e)) by
    (unfold logged, Observation.csv_fields in Visible; destruct (Observation.event e); try discriminate Visible; cbn [log_code]; lia).
  pose proof (proj1 (occurrence_image _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Ev Pos)) as File.
  destruct (filed_cut _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Steps Client (proj2 Time) File)
    as (s & _ & Written & _). now exists s.
Qed.
End Collection.
