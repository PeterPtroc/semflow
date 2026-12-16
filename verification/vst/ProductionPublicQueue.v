From SemFlow Require Import ProductionPrivateSteps.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProductionBufferAppend ProductionBufferRemove ProductionClosedImages
  ProductionConsumerBegin ProductionConsumerLog ProductionConsumerTask ProductionControl ProductionExecution
  ProductionGetReturn ProductionIntervalPool ProductionLockedView ProductionMutexInterval ProductionMutexSchedule
  ProductionParent ProductionProducerBuffer ProductionPublicImage ProductionPutReturn ProductionPutSource
  ProductionQueueImage ProductionQueuePool ProductionRoleEntry ProductionTaskLoads ProductionTimedFrame
  ProductionTraceFields ProductionWorkerBound.
From SemFlow Require Buffer ConfigActors ConfigTask ConfigTaskRefinement Input ProductionComposition
  ProductionDiagnostics ProgramLink SharedProjection.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation side a := (lane_bit (Input.kind (ConfigActors.actor_key a))).

(* The parent and the peers may be scheduled between any two stores.
   The ownership proof and the projected edit use the very same interval. *)
Lemma public_buffer_entry points program call run t stop pid parent ep b cfg tasks base c bytes common sid :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  projected_state (public_pool program b cfg tasks) b bytes b common (at_state run t) ->
  public_interval program b cfg tasks run t stop -> live_mutex (host_of (at_state run t)) sid (Some pid) ->
  at_control pid parent ep b base c (at_state run t) ->
  protected_view run pid t stop /\ visible_mapping (at_state run t) (Some pid) = backing b bytes /\
  exists synced, import_shared (backing b bytes) base = Some synced.
Proof.
  intros Linked Exec (Attached & Map & Rights & Images) (Client & Read) Held
    (old & current & archived & Found & Awake & View & Len & Import).
  unfold visible_mapping, uses_shared_view in View. rewrite Attached, Map in View. injection View as <-.
  split.
  - eapply owner_protected_view; [exact Linked|exact Exec| |exact Held|exact Client].
    exact (conj Attached (conj (ex_intro _ bytes (conj Map eq_refl)) Rights)).
  - split; [unfold visible_mapping, uses_shared_view; rewrite Attached; exact Map|].
    destruct (SharedProjection.import_new_backing _ _ _ _ _ Len Import) as (synced & Direct & _). now exists synced.
Qed.

Lemma public_prefix program b cfg tasks run t stop u : public_interval program b cfg tasks run t stop ->
  (u <= stop)%nat -> kernel_interval program (public_pool program b cfg tasks) b run t u.
Proof. intros Interval Bound i e Range. eapply public_projection; [exact Interval|lia]. Qed.

Theorem deadline_public_put_return points program call run t stop pid parent ep b rb cfg actors tasks base r conf job
    k te bytes common sid cap na nb live :
  let lane := lane_bit (Input.task_kind job) in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t <= stop)%nat -> private_deadline run pid stop -> cfg <> b ->
  role_snapshot ep b rb cfg actors tasks None base -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg r) (at_state run t) ->
  projected_state pool b bytes b common (at_state run t) -> public_interval program b cfg tasks run t stop ->
  live_mutex (host_of (at_state run t)) sid (Some pid) -> 784 <= Z.of_nat (length bytes) ->
  queue_view conf tasks b bytes cap na nb live -> na+nb < cap -> lane_count lane na nb < cap-1 ->
  exists u next after updated, (t < u <= stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u) /\
    import_shared (backing b next) (m_dry base) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\
    appended common b na nb (id_of (Znth r tasks)) lane (Input.task_value job) (assigned_index (Input.pa_count conf) job) updated /\
    (exists synced, import_shared (backing b bytes) (m_dry base) = Some synced /\
      appended synced b na nb (id_of (Znth r tasks)) lane (Input.task_value job) (assigned_index (Input.pa_count conf) job) after) /\
    queue_view conf tasks b next cap (bumped na lane false) (bumped nb lane true) (live ++ [queued_task conf tasks r job]).
Proof.
  intros lane pool Linked Exec Healthy Time End Cfg Snapshot Range Tasks Match At State Interval Held Size Queue Room Lane.
  destruct (public_buffer_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec State Interval Held At)
    as (Stable & Map & synced & Import).
  destruct (read_queue_view _ _ _ _ _ _ _ _ _ _ Queue Import Size) as (Ok & Words & _).
  destruct (deadline_put_return points program call run t stop pid parent ep b rb cfg actors tasks base r (Input.pa_count conf)
    job k te bytes synced cap na nb Linked Exec Healthy Time End Stable Cfg Snapshot Range Tasks Match At Map Import
    Size (proj1 Ok) Words Room Lane) as (u & next & after & Later & Local & Len & View & Direct & Edit & Return).
  assert (Base : forall p, pool p b <> None) by (intro p; unfold pool, public_pool; rewrite public_backing; discriminate).
  destruct (published_put points program call run t u pool b bytes b common pid parent ep (m_dry base) k te cfg r job
    conf tasks synced cap na nb live next after (id_of (Znth r tasks)) Linked Exec ltac:(lia) Base State
    (public_prefix _ _ _ _ _ _ _ u Interval ltac:(lia)) Queue At Map Import Size Range Match Room Lane
    (fun _ => public_task _ _ _ _ _ Range) Edit View Len Direct) as (Image & updated & Project & Inj & Stores).
  exists u, next, after, updated. exact (conj Later (conj Local (conj Len (conj Return (conj Direct
    (conj Inj (conj Project (conj Stores (conj (ex_intro _ synced (conj Import Edit)) Image))))))))).
Qed.

Theorem public_put_return points program call run t stop pid parent ep b rb cfg actors tasks base r conf job
    k te bytes common sid cap na nb live :
  let lane := lane_bit (Input.task_kind job) in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t < stop)%nat -> ~ running_at pid (at_state run stop) -> cfg <> b ->
  role_snapshot ep b rb cfg actors tasks None base -> 0 <= r < Zlength tasks -> Zlength tasks <= 100 ->
  ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth r tasks) job ->
  at_control pid parent ep b (m_dry base) (buffer_entry k te b cfg r) (at_state run t) ->
  projected_state pool b bytes b common (at_state run t) -> public_interval program b cfg tasks run t stop ->
  live_mutex (host_of (at_state run t)) sid (Some pid) -> 784 <= Z.of_nat (length bytes) ->
  queue_view conf tasks b bytes cap na nb live -> na+nb < cap -> lane_count lane na nb < cap-1 ->
  exists u next after updated, (t < u < stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    at_control pid parent ep b (m_dry base) (Returnstate Vundef (buffer_cont k te)) (at_state run u) /\
    import_shared (backing b next) (m_dry base) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\
    appended common b na nb (id_of (Znth r tasks)) lane (Input.task_value job) (assigned_index (Input.pa_count conf) job) updated /\
    (exists synced, import_shared (backing b bytes) (m_dry base) = Some synced /\
      appended synced b na nb (id_of (Znth r tasks)) lane (Input.task_value job) (assigned_index (Input.pa_count conf) job) after) /\
    queue_view conf tasks b next cap (bumped na lane false) (bumped nb lane true) (live ++ [queued_task conf tasks r job]).
Proof.
  intros lane pool Linked Exec Healthy Time End Cfg Snapshot Range Tasks Match At State Interval Held Size Queue Room Lane.
  destruct (deadline_public_put_return points program call run t stop pid parent ep b rb cfg actors tasks base r conf job k te bytes common sid cap na nb live
    Linked Exec Healthy ltac:(lia) (or_introl End) Cfg Snapshot Range Tasks Match At State Interval Held Size Queue Room Lane)
    as (u & next & after & updated & Bounds & Post).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact (proj1 (proj2 (proj2 Post)))).
  exists u,next,after,updated. split; [lia|exact Post].
Qed.

Theorem deadline_public_get_return points program call run t stop pid parent ep b cfg tasks base k x te a
    bytes common sid conf cap na nb live P :
  let lane := side a in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t <= stop)%nat -> private_deadline run pid stop -> pool pid x = None ->
  private_to b P -> ((memory_block Tsh 24 (Vptr x Ptrofs.zero) * P) * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (get_entry k x te b a) (at_state run t) ->
  projected_state pool b bytes b common (at_state run t) -> public_interval program b cfg tasks run t stop ->
  live_mutex (host_of (at_state run t)) sid (Some pid) -> 784 <= Z.of_nat (length bytes) ->
  queue_view conf tasks b bytes cap na nb live -> 0 < lane_count lane na nb ->
  exists u i written next after updated, (t < u <= stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u) /\
    import_shared (backing b next) (m_dry written) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\ Mem.valid_block (m_dry written) b /\
    ((local_task x (Znth i live) * P) * TT)%logic (m_phi written) /\
    (exists job, task_origin conf tasks (Znth i live) job) /\
    (exists synced, import_shared (backing b bytes) (m_dry base) = Some synced /\ x <> b /\
      get_effect (globalenv program) b (Z.of_nat (length bytes)) (get_cont k x te) x synced (m_dry written) after
        cap na nb live lane i) /\
    queue_view conf tasks b next cap (reduced na lane false) (reduced nb lane true) (remove_Znth i live).
Proof.
  intros lane pool Linked Exec Healthy Time End Hidden Private Own At State Interval Held Size Queue Pos.
  assert (Base : forall p, pool p b <> None) by (intro p; unfold pool, public_pool; rewrite public_backing; discriminate).
  assert (Apart : x <> b) by (intros ->; exact (Base pid Hidden)).
  destruct (public_buffer_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec State Interval Held At)
    as (Stable & Map & synced & Import).
  destruct (read_queue_view _ _ _ _ _ _ _ _ _ _ Queue Import Size) as (Ok & Words & Slots & Origins).
  destruct (deadline_get_return points program call run t stop pid parent ep b base k x te a bytes synced cap na nb live P
    Linked Exec Healthy Time End Stable Apart Private Own At Map Import Size Ok Words Slots Pos)
    as (u & i & written & next & after & Later & Local & Len & View & Sync & Direct & Edit & Valid & Task & Return).
  destruct (published_get points program call run t u pool b bytes b common pid parent ep (m_dry base) k x te a
    conf tasks synced cap na nb live lane i (m_dry written) next after Linked Exec ltac:(lia) Base State
    (public_prefix _ _ _ _ _ _ _ u Interval ltac:(lia)) Queue At Map Import Size Hidden (fun _ => image_blockwise _)
    Edit View Len Sync Direct) as (Origin & Image & updated & Project & Inj).
  exists u, i, written, next, after, updated. exact (conj Later (conj Local (conj Len (conj Return (conj Direct
    (conj Inj (conj Project (conj Valid (conj Task (conj Origin
      (conj (ex_intro _ synced (conj Import (conj Apart Edit))) Image))))))))))).
Qed.

Theorem public_get_return points program call run t stop pid parent ep b cfg tasks base k x te a
    bytes common sid conf cap na nb live P :
  let lane := side a in let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (t < stop)%nat -> ~ running_at pid (at_state run stop) -> pool pid x = None ->
  private_to b P -> ((memory_block Tsh 24 (Vptr x Ptrofs.zero) * P) * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (get_entry k x te b a) (at_state run t) ->
  projected_state pool b bytes b common (at_state run t) -> public_interval program b cfg tasks run t stop ->
  live_mutex (host_of (at_state run t)) sid (Some pid) -> 784 <= Z.of_nat (length bytes) ->
  queue_view conf tasks b bytes cap na nb live -> 0 < lane_count lane na nb ->
  exists u i written next after updated, (t < u < stop)%nat /\ local_interval run pid t u /\ length next = length bytes /\
    at_control pid parent ep b (m_dry written) (Returnstate (Vint Int.one) (get_cont k x te)) (at_state run u) /\
    import_shared (backing b next) (m_dry written) = Some after /\ Mem.inject (pool pid) after updated /\
    projected_state pool b next b updated (at_state run u) /\ Mem.valid_block (m_dry written) b /\
    ((local_task x (Znth i live) * P) * TT)%logic (m_phi written) /\
    (exists job, task_origin conf tasks (Znth i live) job) /\
    (exists synced, import_shared (backing b bytes) (m_dry base) = Some synced /\ x <> b /\
      get_effect (globalenv program) b (Z.of_nat (length bytes)) (get_cont k x te) x synced (m_dry written) after
        cap na nb live lane i) /\
    queue_view conf tasks b next cap (reduced na lane false) (reduced nb lane true) (remove_Znth i live).
Proof.
  intros lane pool Linked Exec Healthy Time End Hidden Private Own At State Interval Held Size Queue Pos.
  destruct (deadline_public_get_return points program call run t stop pid parent ep b cfg tasks base k x te a bytes common sid conf cap na nb live P
    Linked Exec Healthy ltac:(lia) (or_introl End) Hidden Private Own At State Interval Held Size Queue Pos)
    as (u & i & written & next & after & updated & Bounds & Post).
  assert (u <> stop) by (intro Eq; subst u; apply End; eapply control_running; exact (proj1 (proj2 (proj2 Post)))).
  exists u,i,written,next,after,updated. split; [lia|exact Post].
Qed.
