From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProductionConsumerFrame ProductionConsumerRecord ProductionConsumerTask
  ProductionControl ProductionExecution ProductionRoleEntry ProductionTaskLoads ProductionTraceAcquire
  ProductionTraceCall ProductionTraceFields ProductionTraceGuard ProductionWorkerBound ProductionWorkerDispatch TraceRecordProof.
From SemFlow Require Buffer ConfigActors ConfigOwned ConfigTask ConfigTaskRefinement Input Observation
  ProductionComposition ProductionDiagnostics ProgramLink TraceCall TraceLockedEntry.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).

Inductive work_log := Taken | Completed | Again.
Definition work_event op : Z := match op with Taken => 3 | Completed => 4 | Again => 2 end.
Definition work_result op job := match op with Completed => Int.repr (Input.process_task job) | _ => Int.zero end.
Definition work_task op x j := match op with Again => None | _ => Some (logged_item x j) end.
Definition work_row op job na nb := match op with
  | Taken => Observation.Dequeue job (Z.to_nat na) (Z.to_nat nb)
  | Completed => Observation.Result job (Input.process_task job)
  | Again => Observation.RequestGet end.
Definition work_call k rb cfg i pid task ev result := Callstate (Ctypes.Internal TraceCall.trace_locked_fn)
  [ptr rb; vint ev; actor_at cfg i; pid_result pid; task; Vint result] k.

Definition task_origin conf tasks j job := exists r, 0 <= r < Zlength tasks /\
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job /\
  j = Buffer.mk_item (ConfigOwned.id_pointer (ConfigTask.entry_location (Znth r tasks)))
    (lane_bit (Input.task_kind job)) (Int.repr (Input.task_value job))
    (Int64.repr (assigned_index (Input.pa_count conf) job)).

Definition work_guard_invariant run stop pid parent ep b rb cfg i actors tasks x sid :=
  forall read t base index k task ev result, (read < t < stop)%nat -> 2 <= ev <= 4 -> is_call_cont k ->
    count_read run read pid b (m_dry base) index -> role_snapshot ep b rb cfg actors tasks (Some x) base ->
    TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_guard k (ptr rb)
      (vint ev) (actor_at cfg i) (pid_result pid) task (Vint result) b index) (at_state run t) ->
    current_trace_pool run t stop pid b (m_dry base) index.

Local Lemma work_fields ep b rb cfg i actors tasks x sid P j op :
  consumer_frame ep b rb cfg i actors tasks x sid P ->
  exists F, holding x j P = consumer_fields cfg i (Znth i actors) (work_task op x j) F.
Proof.
  intro Frame. destruct op; [exact (holding_fields _ _ _ _ _ _ _ _ _ _ j Frame)..|].
  destruct Frame as (_ & _ & (A & ->) & _). exists (local_task x j * A)%logic.
  unfold holding, consumer_fields. cbn [work_task task_fields]. apply VST.msl.seplog.pred_ext; cancel.
Qed.

(* GET and DONE read the same private task. REQ_GET uses a null task
   argument but still keeps the complete local object as a frame. *)
Theorem bounded_work_log points program call run n stop pid parent ep b base k rb cfg i actors tasks x sid P j job conf op :
  let a := Znth i actors in let task := work_task op x j in let ev := work_event op in let result := work_result op job in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n < stop)%nat -> ~ running_at pid (at_state run stop) -> is_call_cont k -> x <> b ->
  work_guard_invariant run stop pid parent ep b rb cfg i actors tasks x sid ->
  task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_frame ep b rb cfg i actors tasks x sid P ->
  Mem.valid_block (m_dry base) b -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (work_call k rb cfg i pid (task_param task) ev result) (at_state run n) ->
  exists event u after na nb, (n < event < u)%nat /\ (u < stop)%nat /\
    consumer_row run pid b cfg i a tasks conf event (work_row op job na nb) /\
    Mem.valid_block (m_dry after) b /\ (holding x j P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run u).
Proof.
  intros a task ev result Linked Exec Healthy Time End Caller Apart Guard (r & R & Match & Item) Lane Frame Live Own At.
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & Loads).
  assert (Readable : refresh_guard b (m_dry base) (TraceLockedEntry.shared_load rb b)).
  { eapply private_frame_guard; [exact Private|exact Own|]. intros jm F. exact (proj1 (Loads jm F)). }
  pose proof (TraceLockedEntry.trace_locked_acquire_path program k rb (vint ev) (actor_at cfg i) (pid_result pid)
    (task_param task) (Vint result) b Linked) as Path.
  destruct (bounded_guarded_path _ _ _ _ n stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Readable Path At)
    as (w & W & Acquire).
  destruct (bounded_trace_acquire _ _ _ _ w stop pid parent ep b _ k rb _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Acquire)
    as (read & t & index & Order & Limit & Read & Check).
  destruct (holding_snapshot _ _ _ _ _ _ _ _ _ _ j base Frame Live Own) as (Snapshot & Sid).
  assert (Event : 2 <= ev <= 4) by (unfold ev; destruct op; cbn [work_event]; lia).
  pose proof (Guard read t base index k _ ev result ltac:(lia) Event Caller Read Snapshot Sid Check) as Pool.
  destruct (work_fields _ _ _ _ _ _ _ _ _ _ j op Frame) as (F & Fields).
  assert (Id : match task with Some y => isptr (id_ptr y) | None => True end) by (unfold task; rewrite Item; destruct op; exact I).
  rewrite Fields in Private, Own.
  destruct (bounded_consumer_record _ _ _ _ read t stop pid parent ep b base k rb cfg i a index task ev result F
    Linked Exec Healthy Limit End Caller Id ltac:(lia) Read Pool Private Own Check)
    as (event & u & after & na & nb & Times & U & Published & Valid & Kept & Return).
  exists event, u, after, na, nb. split; [lia|]. refine (conj U (conj _ (conj Valid (conj _ Return)))); [|now rewrite Fields].
  exists index, after, na, nb. unfold task in Published. rewrite Item in Published. destruct op.
  - right. exists r, job, x. exact (conj R (conj Match (conj Lane (or_introl (conj eq_refl Published))))).
  - right. exists r, job, x. exact (conj R (conj Match (conj Lane (or_intror (conj eq_refl Published))))).
  - left. exact (conj eq_refl Published).
Qed.
