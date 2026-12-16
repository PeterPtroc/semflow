From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import BufferCheckExecution ProcessCore ProductionBufferAppend ProductionBufferPut
  ProductionControl ProductionExecution ProductionLockedView ProductionProducerBuffer ProductionProducerSegment
  ProductionPutSource ProductionRoleEntry ProductionSemop ProductionSharedPath ProductionTaskLoads
  ProductionTraceFields ProductionWorkerBound SysV.
From SemFlow Require Buffer ConfigActors ConfigTask ConfigTaskRefinement Input ProductionComposition
  ProductionDiagnostics ProductionReaderTaskSearch ProgramLink TraceCall.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance ProductionProducerPlan.job_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* The entry snapshot and the final control use the same private memory.
   The effect on the mapping is witnessed by the actual sequence of stores. *)
Theorem deadline_put_return points program call run t stop pid parent ep b rb cfg actors tasks base j pa job
    k te bytes synced cap na nb :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t <= stop)%nat -> private_deadline run pid stop -> protected_view run pid t stop -> cfg <> b ->
  role_snapshot ep b rb cfg actors tasks None base -> 0 <= j < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches pa (Znth j tasks) job ->
  at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg j) (at_state run t) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes ->
  import_shared (backing b bytes) (m_dry base) = Some synced -> 784 <= Z.of_nat (length bytes) ->
  Buffer.legal_counts cap na nb -> buffer_words synced b cap na nb -> na+nb < cap ->
  let lane := lane_bit (Input.task_kind job) in
  lane_count lane na nb < cap-1 ->
  exists u next after, (t < u <= stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    visible_mapping (at_state run u) (Some pid) = backing b next /\
    import_shared (backing b next) (m_dry base) = Some after /\
    appended synced b na nb (id_of (Znth j tasks)) lane (Input.task_value job) (assigned_index pa job) after /\
    at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Stable Cfg Snapshot J Tasks Match At Map Import Size Counts Words Room lane Lane.
  destruct (synced_put_source _ _ _ _ _ _ _ _ _ _ _ _ Snapshot Import J Tasks Match)
    as (Image & digit & Range & Load).
  assert (Perm : Mem.range_perm synced b 0 784 Cur Writable).
  { change (Mem.storebytes (m_dry base) b 0 bytes = Some synced) in Import.
    intros z Inside. eapply Mem.perm_storebytes_1; [exact Import|].
    apply (Mem.storebytes_range_perm _ _ _ _ _ Import). lia. }
  set (id := id_of (Znth j tasks)) in *.
  destruct (append_exists synced b cap na nb id lane (Input.task_value job) (assigned_index pa job) Counts Room Perm)
    as (after & Stores).
  pose proof (mapped_buffer_put program (buffer_cont k te) synced b (Z.of_nat (length bytes)) cfg (task_pos j)
    id lane (Input.task_value job) (assigned_index pa job) digit cap na nb after Linked I Cfg
    ltac:(unfold task_pos; lia) ltac:(unfold task_pos; rep_lia) Size Counts Words Room Lane Image Load Range Stores) as Path.
  assert (Pointer : task_pointer cfg j = Vptr cfg (Ptrofs.repr (task_pos j))).
  { unfold task_pointer, ProductionReaderTaskSearch.task_search_offset. now rewrite Ptrofs.add_zero_l. }
  destruct (deadline_mapped_call points program call run t stop pid parent ep b (m_dry base) (buffer_entry k te b cfg j)
    bytes synced (Returnstate Vundef (buffer_cont k te)) after
    (ProductionTaskCopy.copy_values id) Linked Exec Healthy ltac:(lia) End Stable At Map Import
    ltac:(intro; now split) ltac:(intro; now split) ltac:(intros m Eq; discriminate Eq)
    ltac:(unfold buffer_entry; rewrite Pointer; exact Path)) as (u & next & U & Local & Len & Visible & Refresh & Return).
  exists u, next, after. exact (conj U (conj Local (conj Len (conj Visible (conj Refresh (conj Stores Return)))))).
Qed.

Theorem bounded_put_return points program call run t stop pid parent ep b rb cfg actors tasks base j pa job
    k te bytes synced cap na nb :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t < stop)%nat -> ~ running_at pid (at_state run stop) -> protected_view run pid t stop -> cfg <> b ->
  role_snapshot ep b rb cfg actors tasks None base -> 0 <= j < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches pa (Znth j tasks) job ->
  at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg j) (at_state run t) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes ->
  import_shared (backing b bytes) (m_dry base) = Some synced -> 784 <= Z.of_nat (length bytes) ->
  Buffer.legal_counts cap na nb -> buffer_words synced b cap na nb -> na+nb < cap ->
  let lane := lane_bit (Input.task_kind job) in
  lane_count lane na nb < cap-1 ->
  exists u next after, (t < u < stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    visible_mapping (at_state run u) (Some pid) = backing b next /\
    import_shared (backing b next) (m_dry base) = Some after /\
    appended synced b na nb (id_of (Znth j tasks)) lane (Input.task_value job) (assigned_index pa job) after /\
    at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Stable Cfg Snapshot J Tasks Match At Map Import Size Counts Words Room lane Lane.
  destruct (deadline_put_return points program call run t stop pid parent ep b rb cfg actors tasks base j pa job k te bytes synced cap na nb
    Linked Exec Healthy ltac:(lia) (or_introl End) Stable Cfg Snapshot J Tasks Match At Map Import Size Counts Words Room Lane)
    as (u & next & after & Bounds & Post).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 (proj2 Post)))))).
  exists u,next,after. split; [lia|exact Post].
Qed.

Definition put_pool_ready run t stop pid b base lane :=
  protected_view run pid t stop /\ exists bytes synced cap na nb,
    visible_mapping (at_state run t) (Some pid) = backing b bytes /\
    import_shared (backing b bytes) base = Some synced /\ 784 <= Z.of_nat (length bytes) /\
    Buffer.legal_counts cap na nb /\ buffer_words synced b cap na nb /\
    na+nb < cap /\ lane_count lane na nb < cap-1.

Definition producer_buffer_invariant run stop pid parent ep b rb cfg i actors tasks conf records :=
  forall t base j job k te sid begin,
    0 <= j < Zlength tasks -> ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    job = Znth j (Input.tasks records) -> assigned_index (Input.pa_count conf) job = i ->
    Input.kind (ConfigActors.actor_key (Znth i actors)) = Input.task_kind job -> (begin < t < stop)%nat ->
    batch_event run begin pid sid (begin_put_batch (Input.task_kind job)) Committed ->
    role_snapshot ep b rb cfg actors tasks None base -> TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg j) (at_state run t) ->
    put_pool_ready run t stop pid b (m_dry base) (lane_bit (Input.task_kind job)).

Theorem bounded_producer_buffer points program call run stop pid parent ep b rb cfg i actors tasks conf records :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  ~ running_at pid (at_state run stop) -> cfg <> b -> Zlength tasks <= 100 ->
  producer_buffer_invariant run stop pid parent ep b rb cfg i actors tasks conf records ->
  producer_buffer run stop pid parent ep b rb cfg i actors tasks conf records.
Proof.
  intros Linked Exec Healthy End Cfg Tasks Ready t base j job k te sid begin J Match Job Owner Lane Time Lock Snapshot Load At.
  destruct (Ready t base j job k te sid begin J Match Job Owner Lane Time Lock Snapshot Load At)
    as (Stable & bytes & synced & cap & na & nb & Map & Import & Size & Counts & Words & Room & Free).
  destruct (bounded_put_return _ _ _ _ t stop pid parent ep b rb cfg actors tasks base j (Input.pa_count conf) job
    k te bytes synced cap na nb Linked Exec Healthy (proj2 Time) End Stable Cfg Snapshot J Tasks Match At
    Map Import Size Counts Words Room Free) as (u & next & after & U & _ & _ & _ & _ & _ & Return).
  exists u, base. exact (conj U (conj Snapshot (conj Load Return))).
Qed.
