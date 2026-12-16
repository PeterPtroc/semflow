From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProductionControl ProductionExecution ProductionProducerSegment ProductionRoleEntry
  ProductionSemop ProductionTaskLoads ProductionTraceAcquire ProductionTraceFields ProductionTraceGuard ProductionTraceRecord
  ProductionTraceRelease ProductionWorkerBound ProductionWorkerDispatch SysV TraceRecordProof TraceRecordWrite.
From SemFlow Require ConfigActors ConfigOwned ConfigTask ConfigTaskRefinement Input Observation ProductionComposition
  ProductionDiagnostics ProgramLink TraceCall TraceLockedEntry WritevMemory.

#[local] Existing Instance TraceRecordProof.CompSpecs.
#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).

Definition put_code (put : bool) : Z := if put then 1 else 0.
Definition put_milestone (put : bool) job na nb := if put then Observation.Enqueue job (Z.to_nat na) (Z.to_nat nb)
  else Observation.RequestPut job.
Definition producer_guard k rb cfg i pid j b index put := TraceLockedEntry.at_trace_count_guard k (ptr rb)
  (vint (put_code put)) (actor_at cfg i) (pid_result pid) (task_pointer cfg j) (Vint Int.zero) b index.

(* This witness keeps the record that was actually published. In particular
   the physical ID is the allocation of the matched configuration entry. *)
Definition producer_row run pid b cfg i tasks conf event op :=
  exists j job put index final na nb,
    let t := trace_job cfg j (Znth j tasks) (Input.task_kind job) in
    let code := put_code put in
    0 <= j < Zlength tasks /\ ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job /\
    assigned_index (Input.pa_count conf) job = i /\ op = put_milestone put job na nb /\
    0 <= index < trace_cap /\ 0 <= na <= 32 /\ 0 <= nb <= 32 /\ trace_publication run event pid b index final /\
    row_write run event pid b index (actor_at cfg i) (id_ptr t) final /\
    (trace_count (ptr b) (index+1) * (record_slot (ptr b) index (actor_at cfg i) (id_ptr t)
      (Int.repr (Z.pos pid)) code Int.zero (kind_byte code (b_task t)) na nb * TT))%logic (m_phi final).

Definition producer_guard_invariant run stop pid parent ep b rb cfg i actors tasks conf records :=
  forall t base j job k sid index lock read put,
    0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    job = Znth j (Input.tasks records) -> assigned_index (Input.pa_count conf) job = i ->
    lane (Znth i actors) = Input.task_kind job -> is_call_cont k ->
    (lock < read < t)%nat -> (t < stop)%nat ->
    batch_event run lock pid sid (if put : bool then begin_put_batch (Input.task_kind job) else lock_batch) Committed ->
    count_read run read pid b (m_dry base) index -> role_snapshot ep b rb cfg actors tasks None base ->
    TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (producer_guard k rb cfg i pid j b index put) (at_state run t) ->
    current_trace_pool run t stop pid b (m_dry base) index.

Theorem bounded_producer_record points program call run stop pid parent ep b rb cfg i actors tasks conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> 0 <= i < Zlength actors -> Zlength actors <= 32 -> Zlength tasks <= 100 ->
  producer_guard_invariant run stop pid parent ep b rb cfg i actors tasks conf records ->
  producer_record run stop pid parent ep b rb cfg i actors tasks conf records (producer_row run pid b cfg i tasks conf).
Proof.
  intros Linked Exec Healthy End I Actors Tasks Guard t base j job k sid index lock read put
    J Match Job Owner Lane Caller Times Limit Lock Read Snapshot Load At.
  assert (AtGuard : at_control pid parent ep b (m_dry base) (producer_guard k rb cfg i pid j b index put) (at_state run t))
    by (destruct put; exact At).
  pose proof (Guard t base j job k sid index lock read put J Match Job Owner Lane Caller Times Limit Lock Read Snapshot Load AtGuard) as Pool.
  destruct (role_trace_frame _ _ _ _ _ _ _ _ _ true _ _ _ _ Snapshot eq_refl Load I Actors J Tasks Match Lane)
    as (F & Private & Own & Back).
  destruct (current_acquired_trace_pool _ _ _ _ _ _ _ _ Pool Private Own)
    as (Stable & Space & bytes & ready & na & nb & Na & Nb & Size & Map & Import & Fields).
  pose proof linked_dash as Dash. rewrite Linked in Dash. destruct Dash as (dash & Symbol).
  set (task := trace_job cfg j (Znth j tasks) (Input.task_kind job)) in *.
  set (typ := lane_bit (Input.task_kind job)) in *.
  set (code := put_code put) in *.
  assert (Event : 0 <= code <= 5) by (unfold code, put_code; destruct put; lia).
  assert (Inputs : (trace_count (ptr b) index * (uncommitted (ptr b) index *
    trace_record_inputs (actor_at cfg i) typ b (Some task) na nb (F * TT)))%logic (m_phi ready)).
  { eapply WritevMemory.use_derives; [|exact Fields]. unfold trace_record_inputs, TraceRecordWrite.occupancy_inputs,
      trace_actor, typ. cancel. }
  destruct (bounded_trace_record _ _ _ _ t stop pid parent ep (m_dry base) k (ptr rb) cfg (actor_ofs i) b index dash (Some task)
    (Int.repr (Z.pos pid)) code Int.zero typ na nb ready bytes (F * TT)%logic Linked Exec Healthy ltac:(lia) End Stable
    Symbol ltac:(exact Logic.I) Space Event Na Nb Size Map Import Inputs AtGuard)
    as (event & u & after & Bounds & U & Published & Effect & Mapping & _ & _ & Written & _ & Returned).
  assert (Kept : ((task_fields (Some task) * (trace_actor cfg i (Input.task_kind job) * F)) * TT)%logic (m_phi after)).
  { assert (Room : (TT * TT)%logic = (TT : mpred)) by apply (@VST.msl.log_normalize.TT_sepcon_TT mpred Nveric Sveric _).
    rewrite <- Room. eapply WritevMemory.use_derives; [|exact Written].
    unfold trace_record_inputs, TraceRecordWrite.occupancy_inputs, trace_actor, typ, actor_at. cancel;
      apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  destruct (Back after (published_block_valid _ _ _ _ _ _ Published) Kept) as (Restored & Sid).
  assert (Row : producer_row run pid b cfg i tasks conf event (put_milestone put job na nb)).
  { exists j, job, put, index, after, na, nb. cbn zeta. refine (conj J (conj Match (conj Owner (conj eq_refl
      (conj Space (conj Na (conj Nb (conj Published (conj _ _))))))))).
    { destruct Mapping as (next & Mapped). exists t, (m_dry base), bytes, (m_dry ready), next.
      refine (conj (proj1 Bounds) (conj Map (conj Import (conj _ (conj Size (conj Effect Mapped)))))).
      intro inj. eapply ProductionRunningPool.control_member; [exact AtGuard|intro; reflexivity|exact Map|exact Import]. }
    eapply WritevMemory.use_derives; [|exact Written]. cbn [record_id record_kind]. fold task code.
    unfold actor_at. cancel; apply (@VST.msl.log_normalize.TT_right mpred Nveric _). }
  assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity).
  rewrite Call in Returned. exists event, u, after. split; [lia|]. refine (conj U (conj _ (conj Restored (conj Sid Returned)))).
  destruct put; [exists (Z.to_nat na), (Z.to_nat nb)|]; exact Row.
Qed.
