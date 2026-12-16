From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProductionControl ProductionExecution ProductionParent ProductionRoleEntry
  ProductionTraceAcquire ProductionTraceFields ProductionTraceGuard ProductionTraceRecord ProductionTraceRelease
  ProductionWorkerBound ProductionWorkerDispatch TraceRecordProof TraceRecordWrite.
From SemFlow Require ConfigActors ConfigOwned ConfigTask ConfigTaskRefinement Input Observation ProductionComposition
  ProductionDiagnostics ProgramLink TraceCall TraceClight TraceLockedEntry WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).

Definition consumer_fields cfg i a task F := (task_fields task * (trace_actor cfg i (lane a) * F))%logic.
Local Transparent mpred Nveric Sveric.
Theorem request_fields ep b rb cfg actors tasks x jm sid i :
  role_snapshot ep b rb cfg actors tasks (Some x) jm -> x <> b -> TraceCall.semid_load rb sid (m_dry jm) ->
  0 <= i < Zlength actors -> Zlength actors <= 32 ->
  exists F, let P := consumer_fields cfg i (Znth i actors) None F in
    private_to b P /\ (P * TT)%logic (m_phi jm) /\
    forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) ->
      role_snapshot ep b rb cfg actors tasks (Some x) after /\ TraceCall.semid_load rb sid (m_dry after).
Proof.
  intros Snap Slot Sid Index Size.
  destruct (role_array_frame _ _ _ _ _ _ _ _ _ false Snap (conj eq_refl Slot) Sid) as (R & Arrays).
  destruct (ProductionTraceFields.actor_trace_fields cfg _ i Index Size) as (A & Actor).
  set (T := ConfigTask.task_table tasks (ptr cfg)) in *.
  exists (A * (T * R))%logic. cbn zeta in Arrays |- *. rewrite Actor in Arrays.
  assert (Order : consumer_fields cfg i (Znth i actors) None (A * (T * R))%logic =
      ((trace_actor cfg i (lane (Znth i actors)) * A) * (T * R))%logic).
  { unfold consumer_fields. cbn [task_fields]. apply VST.msl.seplog.pred_ext; cancel. }
  rewrite Order.
  exact Arrays.
Qed.

Definition consumer_slot run pid b cfg i a event index final task ev result na nb :=
  exists program dash, ProgramLink.linked = Some program /\
    Genv.find_symbol (globalenv program) (TraceCall.trace_rename TraceClight.___stringlit_1) = Some dash /\
    0 <= index < trace_cap /\ 0 <= na <= 32 /\ 0 <= nb <= 32 /\ trace_publication run event pid b index final /\
    row_write run event pid b index (actor_at cfg i) (record_id task (ptr dash)) final /\
    (trace_count (ptr b) (index+1) * (record_slot (ptr b) index (actor_at cfg i) (record_id task (ptr dash))
      (Int.repr (Z.pos pid)) ev result (kind_byte ev (record_kind task (lane_bit (lane a)))) na nb * TT))%logic (m_phi final).

Definition consumer_row run pid b cfg i a tasks conf event op :=
  exists index final na nb,
    let slot := consumer_slot run pid b cfg i a event index final in
    (op = Observation.RequestGet /\ slot None 2 Int.zero na nb) \/
    (exists j job x, let task := Some (logged_task (ptr x) (ConfigOwned.id_pointer (ConfigTask.entry_location (Znth j tasks)))
      (lane_bit (Input.task_kind job))) in
      0 <= j < Zlength tasks /\ ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job /\
      lane a = Input.task_kind job /\
      ((op = Observation.Dequeue job (Z.to_nat na) (Z.to_nat nb) /\ slot task 3 Int.zero na nb) \/
       (op = Observation.Result job (Input.process_task job) /\ slot task 4 (Int.repr (Input.process_task job)) na nb))).

(* One guard-to-return rule for REQ_GET, GET and DONE. Callers choose the
   frame around the actor and task fields, retaining the local task on DONE. *)
Theorem bounded_consumer_record points program call run read t stop pid parent ep b base k rb cfg i a index task ev result F :
  let P := consumer_fields cfg i a task F in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t < stop)%nat -> ~ running_at pid (at_state run stop) -> is_call_cont k ->
  (match task with Some x => isptr (id_ptr x) | None => True end) -> 0 <= ev <= 5 ->
  count_read run read pid b (m_dry base) index -> current_trace_pool run t stop pid b (m_dry base) index ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_guard k (ptr rb)
    (vint ev) (actor_at cfg i) (pid_result pid) (task_param task) (Vint result) b index) (at_state run t) ->
  exists event u after na nb, (t < event < u)%nat /\ (u < stop)%nat /\
    consumer_slot run pid b cfg i a event index after task ev result na nb /\
    Mem.valid_block (m_dry after) b /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run u).
Proof.
  intros P Linked Exec Healthy Time End Caller Id Event Read Pool Private Own At.
  destruct (current_acquired_trace_pool _ _ _ _ _ _ _ _ Pool Private Own)
    as (Stable & Space & bytes & ready & na & nb & Na & Nb & Size & Map & Import & Fields).
  pose proof linked_dash as Dash. rewrite Linked in Dash. destruct Dash as (dash & Symbol).
  set (typ := lane_bit (lane a)).
  assert (Inputs : (trace_count (ptr b) index * (uncommitted (ptr b) index *
    trace_record_inputs (actor_at cfg i) typ b task na nb (F * TT)))%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact Fields]. unfold P, consumer_fields, trace_record_inputs,
      TraceRecordWrite.occupancy_inputs, trace_actor, typ. cancel. }
  destruct (bounded_trace_record _ _ _ _ t stop pid parent ep (m_dry base) k (ptr rb) cfg (actor_ofs i) b index dash task
    (Int.repr (Z.pos pid)) ev result typ na nb ready bytes (F * TT)%logic Linked Exec Healthy ltac:(lia) End Stable
    Symbol Id Space Event Na Nb Size Map Import Inputs At)
    as (event & u & after & Bounds & U & Published & Effect & Mapping & _ & _ & Written & _ & Returned).
  exists event, u, after, na, nb. refine (conj Bounds (conj U (conj _ (conj (published_block_valid _ _ _ _ _ _ Published) (conj _ _))))).
  - exists program, dash. refine (conj Linked (conj Symbol (conj Space (conj Na (conj Nb (conj Published (conj _ _))))))).
    { destruct Mapping as (next & Mapped). exists t, (m_dry base), bytes, (m_dry ready), next.
      refine (conj (proj1 Bounds) (conj Map (conj Import (conj _ (conj Size (conj Effect Mapped)))))).
      intro inj. eapply ProductionRunningPool.control_member; [exact At|intro; reflexivity|exact Map|exact Import]. }
    eapply WritevMemory.use_derives; [|exact Written]. unfold actor_at, typ. cancel;
      apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Written].
    unfold P, consumer_fields, trace_record_inputs, TraceRecordWrite.occupancy_inputs, trace_actor, typ, actor_at. cancel;
      apply (@VST.msl.log_normalize.TT_right mpred Nveric _).
  - assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
    now rewrite Call in Returned.
Qed.
