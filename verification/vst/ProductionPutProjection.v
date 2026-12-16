From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import BufferCheckExecution ClightProjection ProcessCore ProductionBufferAppend ProductionControl
  ProductionExecution ProductionLockedView ProductionPoolAppend ProductionPoolStore ProductionProducerBuffer
  ProductionPutReturn ProductionPutSource ProductionRoleEntry ProductionTaskImage ProductionTaskLoads
  ProductionTraceFields ProductionWorkerBound.
From SemFlow Require Buffer ConfigTask ConfigTaskRefinement Input ProductionComposition ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).

(* A common image of the read-only configuration forces agreement on
   the physical ID allocation, including when private stack blocks differ. *)
Lemma common_pointer_field family b bytes target common raw cfg config pos id :
  projected_pool family b bytes target common -> (exists f, family f raw) -> common_block family cfg config ->
  (forall f base, family f base -> blockwise f /\ forall synced,
    import_shared (backing b bytes) base = Some synced -> Mem.load Mint64 synced cfg pos = Some (Vptr id Ptrofs.zero)) ->
  exists text, common_block family id text /\ Mem.load Mint64 common config pos = Some (Vptr text Ptrofs.zero).
Proof.
  intros Pool (writer & Member) Config Fields.
  assert (Field : forall f base, family f base -> exists text,
    f id = Some (text, 0) /\ Mem.load Mint64 common config pos = Some (Vptr text Ptrofs.zero)).
  { intros f base Live. destruct (Pool f base Live) as (_ & synced & Import & Inj).
    destruct (Fields f base Live) as (Blocks & Read).
    destruct (Mem.load_inject _ _ _ _ _ _ _ _ _ Inj (Read synced Import) (Config f base Live)) as (v & Load & Rel).
    destruct (ClightProjection.projected_pointer _ _ _ _ Blocks Rel) as (text & -> & Map).
    rewrite Z.add_0_r in Load. now exists text. }
  destruct (Field writer raw Member) as (text & _ & Load). exists text. split; [|exact Load].
  intros f base Live. destruct (Field f base Live) as (dst & Map & Read). congruence.
Qed.

Theorem bounded_put_projects_pool points program call run t stop pid parent ep b rb cfg actors tasks base j pa job
    k te bytes synced cap na nb family target common config :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t < stop)%nat -> ~ running_at pid (at_state run stop) -> protected_view run pid t stop -> cfg <> b ->
  role_snapshot ep b rb cfg actors tasks None base -> 0 <= j < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches pa (Znth j tasks) job ->
  at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg j) (at_state run t) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes ->
  import_shared (backing b bytes) (m_dry base) = Some synced -> 784 <= Z.of_nat (length bytes) ->
  Buffer.legal_counts cap na nb -> buffer_words synced b cap na nb -> na+nb < cap ->
  let lane := lane_bit (Input.task_kind job) in let id := id_of (Znth j tasks) in
  lane_count lane na nb < cap-1 -> projected_pool family b bytes target common ->
  (exists f, family f (m_dry base)) -> common_block family cfg config ->
  (forall f raw, family f raw -> blockwise f /\ forall m, import_shared (backing b bytes) raw = Some m ->
    Mem.load Mint64 m cfg (task_pos j + 0) = Some (Vptr id Ptrofs.zero)) ->
  exists u next after text updated, (t < u < stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    visible_mapping (at_state run u) (Some pid) = backing b next /\
    import_shared (backing b next) (m_dry base) = Some after /\
    at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u) /\
    common_block family id text /\ Mem.load Mint64 common config (task_pos j + 0) = Some (Vptr text Ptrofs.zero) /\
    appended common target na nb text lane (Input.task_value job) (assigned_index pa job) updated /\
    buffer_words updated target cap (bumped na lane false) (bumped nb lane true) /\
    task_image updated target (slot_pos (na+nb)) text (Buffer.lane_index lane) (Input.task_value job) (assigned_index pa job) /\
    projected_pool family b next target updated.
Proof.
  intros Linked Exec Healthy Time End Stable Cfg Snapshot J Tasks Match At Map Import Size Counts Words Room lane id
    Lane Pool Member Config Fields.
  destruct (common_pointer_field _ _ _ _ _ _ _ _ _ _ Pool Member Config Fields) as (text & Text & Load).
  destruct (bounded_put_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Stable
    Cfg Snapshot J Tasks Match At Map Import Size Counts Words Room Lane)
    as (u & next & after & U & Local & Len & Visible & Refresh & Stores & Return).
  destruct (pool_append _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pool Member Text Import Size Counts Words Room Lane Stores Len Refresh)
    as (updated & Result).
  exists u, next, after, text, updated. exact (conj U (conj Local (conj Len (conj Visible (conj Refresh
    (conj Return (conj Text (conj Load Result)))))))).
Qed.
