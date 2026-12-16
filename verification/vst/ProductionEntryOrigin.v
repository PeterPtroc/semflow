From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionCritical ProductionCriticalImage
  ProductionExecution ProductionInitialPool ProductionLockedPool ProductionMutexInterval ProductionMutexPool
  ProductionMutexSchedule ProductionPermitInterval ProductionPoolPath ProductionPoolRuns ProductionQueuePool
  ProductionRound ProductionSections ProductionSectionScan ProductionSemop ProductionTimedFrame ProductionTraceAcquire SysV.
From SemFlow Require Input ProductionDiagnostics ProgramLink SharedInit TraceAtomic TraceRecordProof.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation cap := TraceRecordProof.trace_cap.

Definition entry_view run t b conf tasks op := exists bytes na nb live raw m,
  mapping (host run t) = backing b bytes /\ queue_view conf tasks b bytes (Input.capacity conf) na nb live /\
  import_shared (backing b bytes) raw = Some m /\ admitted_access op m b (Input.capacity conf) na nb.

(* The observed guard index is a machine integer. Recover its mathematical
   value from the actual load, even if the writer used a different import. *)
Lemma read_index run j pid b base r bytes raw m index :
  count_read run j pid b base r -> mapping (host run j) = backing b bytes ->
  import_shared (backing b bytes) raw = Some m -> 792 <= Z.of_nat (length bytes) ->
  Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint index) -> 0 <= index <= cap -> r = index.
Proof.
  intros (_ & Range & other & fresh & _ & Import & Load & View & _) Map Direct Size Read Bound.
  rewrite Map in View. injection View as <-.
  change (Mem.load Mint32 fresh b 788 = Some (TraceRecordProof.vint r)) in Load.
  assert (Same : Mem.load Mint32 fresh b 788 = Some (TraceRecordProof.vint index)).
  { eapply peer_load; [exact Direct|exact Import|lia|cbn [size_chunk]; lia|exact Read]. }
  unfold TraceRecordProof.vint in *. rewrite Load in Same. injection Same as Eq.
  change (Int.unsigned (Int.repr r) = Int.unsigned (Int.repr index)) in Eq.
  rewrite !Int.unsigned_repr in Eq; [exact Eq| |exact Range].
  unfold TraceRecordProof.trace_cap in Bound. change (0 <= index <= 4294967295). lia.
Qed.

(* At a trace guard the caller may already have modified the queue or
   logged DONE. The prefix ends at the actual atomic read of trace_count. *)
Definition log_prefix run first t pid b conf tasks acquire na nb live i r :=
  exists j base bytes raw m release after xa xb out index next src final,
    (first < j < t)%nat /\ count_read run j pid b base r /\
    mapping (host run first) = backing b bytes /\ import_shared (backing b bytes) raw = Some m /\
    queue_edit conf tasks b m na nb live acquire release after xa xb out /\ row_suffix b after i final index /\
    mapping (host run j) = backing b next /\ import_shared (backing b next) src = Some final /\
    mapping (host run t) = mapping (host run j) /\ index < cap.

Lemma log_entry_view run first t pid b sid conf tasks acquire na nb live i r :
  free_pool conf tasks (at_state run first) b sid na nb live i -> 0 <= i ->
  attached_backing (at_state run t) b SharedInit.shared_size ->
  batch_event run first pid sid acquire Committed -> log_prefix run first t pid b conf tasks acquire na nb live i r ->
  entry_view run t b conf tasks (LogAt r).
Proof.
  intros Free Lo Attached Begin (j & base & bytes & raw & m & release & after & xa & xb & out & index & next & src & final &
    Time & Read & Map & Import & Edit & Rows & View & Direct & Same & Space).
  destruct (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free Map Import) as (Image & Size & v & Values & Range & Balance).
  destruct (counted_edit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Balance Range
    (proj2 (committed_values _ _ _ _ _ _ Values Begin)) Edit) as (Middle & _).
  destruct (counted_suffix _ _ _ _ _ _ _ _ _ _ Rows Middle) as ((Queue & Count) & _ & Le).
  assert (Full : 792 <= Z.of_nat (length next)).
  { destruct Attached as (_ & (actual & At & Len) & _). rewrite Same, View in At. injection At as <-.
    change (Z.of_nat (length next) = 18328) in Len. lia. }
  pose proof (read_index _ _ _ _ _ _ _ _ _ _ Read View Direct Full Count ltac:(lia)) as ->.
  exists next, xa, xb, out, src, final. split; [now rewrite Same|]. split; [exists src, final; now split|].
  split; [exact Direct|]. split; [lia|exact Count].
Qed.

Definition access_origin run start t pid b sid conf tasks op := exists first acquire,
  (start <= first < t)%nat /\ acquire_batch acquire /\ batch_event run first pid sid acquire Committed /\
  permit_interval run (Some pid) (S first) t /\
  match op with
  | LogAt r => forall na nb live i, history run b sid conf tasks start first na nb live i ->
      free_pool conf tasks (at_state run first) b sid na nb live i ->
      log_prefix run first t pid b conf tasks acquire na nb live i r
  | _ => acquire = admission_batch op /\ mapping (host run t) = mapping (host run first)
  end.

Lemma buffer_entry_view run first t pid b sid conf tasks na nb live i op :
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  batch_event run first pid sid (admission_batch op) Committed -> mapping (host run t) = mapping (host run first) ->
  (forall r, op <> LogAt r) -> entry_view run t b conf tasks op.
Proof.
  intros (_ & (Mutex & _) & View) Event Same Other.
  destruct (free_view_access _ _ _ _ _ _ _ _ _ _ _ _ _ View Mutex Event
    (fun r Eq => False_rect _ (Other r Eq))) as (bytes & raw & m & Map & Queue & Import & Access).
  exists bytes, na, nb, live, raw, m. now rewrite Same.
Qed.

Theorem origin_access points program call run start stop t pid b sid conf records tasks op :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  owner_steps run b sid conf tasks start stop -> (t <= stop)%nat -> access_origin run start t pid b sid conf tasks op ->
  (start <= t)%nat /\ holds (host run t) pid /\ entry_view run t b conf tasks op.
Proof.
  intros Linked Exec Initial Client Owners Limit (first & acquire & Time & Acq & Begin & Quiet & Local).
  destruct (acquired_history _ _ _ _ _ _ _ _ _ _ _ first _ _ Linked Exec Initial Client Owners ltac:(lia) Acq Begin)
    as (na & nb & live & i & Steps).
  assert (Open : opened run b sid conf tasks start t first pid acquire na nb live i)
    by exact (conj Steps (conj (proj2 Time) (conj Acq (conj Begin Quiet)))).
  assert (Prefix : client_interval program b run start t) by (intros j e R; apply Client; lia).
  destruct (opened_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Open)
    as (Free & Attached & Held).
  split; [lia|]. split; [apply (holds_iff _ _ _ _ (proj1 Held)); reflexivity|].
  destruct op as [r|side|a].
  - eapply log_entry_view; [exact Free|exact (proj1 (proj2 (sections_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Steps)))|
      exact Attached|exact Begin|exact (Local _ _ _ _ Steps Free)].
  - destruct Local as (-> & Same). eapply buffer_entry_view; [exact Free|exact Begin|exact Same|intros r Eq; discriminate Eq].
  - destruct Local as (-> & Same). eapply buffer_entry_view; [exact Free|exact Begin|exact Same|intros r Eq; discriminate Eq].
Qed.

Definition entry_origins run start stop pid parent ep b sid cfg conf tasks := forall t c op archived,
  (t < stop)%nat -> worker_entry conf tasks b cfg c op ->
  current_process (at_state run t) pid = Some (process parent ep (Running (c archived))) ->
  access_origin run start t pid b sid conf tasks op.

Theorem origin_worker_contract points program call run start stop pid ep b sid cfg conf records tasks :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  owner_steps run b sid conf tasks start stop ->
  entry_origins run start stop pid (Some (root_pid call)) ep b sid cfg conf tasks ->
  worker_contract program call run start ep b cfg conf tasks pid stop.
Proof.
  intros Linked Exec Initial Client Owners Origins. split; [exact Client|]. intros t c op archived Time Entry At.
  destruct (origin_access _ _ _ _ _ _ t _ _ _ _ _ _ _ Linked Exec Initial Client Owners ltac:(lia)
    (Origins _ _ _ _ Time Entry At)) as (Le & Held & bytes & na & nb & live & raw & m & Map & Queue & Import & Access).
  split; [exact Le|]. split; [exact Held|]. exists bytes, (Input.capacity conf), na, nb, live.
  split; [exact Map|]. split; [exact Queue|]. exists raw, m. now split.
Qed.
