From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionBackingFrame ProductionExecution ProductionPoolFrame
  ProductionQueueImage ProductionRunningPool ProductionRunningTrace ProductionTimedFrame
  ProductionTraceProjection ProductionTraceRecord SharedProjection TraceRecordProof.
From SemFlow Require ProductionDiagnostics ProductionMainChildren ProductionProjection ProgramLink SharedInit.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation host run t := (host_of (at_state run t)).

Definition projected_state j b bytes target common s :=
  root_mapping_detached s = false /\ mapping (host_of s) = backing b bytes /\
  running_backing (host_of s) b (Z.of_nat (length bytes)) /\
  running_views_project j (host_of s) (shared_view b bytes) target common.

Lemma initial_projected_state b s :
  ProductionMainChildren.initial_mapping_image b s -> root_mapping_detached s = false ->
  exists f ready, f b = Some (b,0) /\ (forall x, x <> b -> f x = None) /\
    projected_state (fun _ => f) b (shared_bytes (ProductionProjection.zero_view b SharedInit.shared_size)) b ready s.
Proof.
  intros (f & ready & Base & Rest & Map & Images & Full) Attached. exists f, ready.
  refine (conj Base (conj Rest (conj Attached (conj Map (conj _ Images))))).
  cbn [ProductionProjection.zero_view shared_bytes]. rewrite repeat_length, Z2Nat.id; [exact Full|].
  change (0 <= 18328). lia.
Qed.

Lemma projected_interval points program call run t u j b bytes target common :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (t <= u)%nat ->
  (forall pid, j pid b <> None) -> projected_state j b bytes target common (at_state run t) ->
  kernel_interval program j b run t u ->
  pool_frame j b (Z.of_nat (length bytes)) (host run t) (host run u) /\
  forall next updated, mapping (host run u) = backing b next -> length next = length bytes ->
    running_views_project j (host run u) (shared_view b next) target updated ->
    projected_state j b next target updated (at_state run u).
Proof.
  intros Linked Exec Le At (Attached & Map & Full & Images) Interval.
  assert (Start : attached_backing (at_state run t) b (Z.of_nat (length bytes)))
    by (split; [exact Attached|split; [exists bytes; auto|exact Full]]).
  destruct (attached_interval_frame _ _ _ _ _ _ _ _ _ Linked Exec Le At Start Interval) as (Frame & End & _ & Rights).
  split; [exact Frame|]. intros next updated View Len Projection.
  refine (conj End (conj View (conj _ Projection))). now rewrite Len.
Qed.

(* Instantiate the post-state with the actual table immediately after
   the count store. The table may have gained or lost peers meanwhile. *)
Definition published_image program run t event pid b i actor id final :=
  exists bytes next, (t < event)%nat /\ visible_mapping (at_state run t) (Some pid) = backing b bytes /\
    mapping (host run (S event)) = backing b next /\ length next = length bytes /\
    forall j target common who text, (forall p, j p b <> None) ->
      projected_state j b bytes target common (at_state run t) -> kernel_interval program j b run t (S event) ->
      running_value j (host run t) actor who -> running_value j (host run t) id text ->
      exists updated, projected_state j b next target updated (at_state run (S event)) /\
        trace_effect target i who text common updated /\ Mem.load Mint32 updated target 788 = Some (vint (i+1)) /\
        Mem.unchanged_on (outside_record target i) common updated /\ Mem.inject (j pid) (m_dry final) updated /\
        (forall conf tasks cap na nb live, queue_image conf tasks common target cap na nb live ->
          queue_image conf tasks updated target cap na nb live).

Theorem published_row_at points program call run t event pid b i actor id final :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  row_write_at run t event pid b i actor id final -> 0 <= i < trace_cap ->
  published_image program run t event pid b i actor id final.
Proof.
  intros Linked Exec Row Space. destruct (running_row_at _ _ _ _ _ _ _ _ _ Row Space)
    as (bytes & next & Time & Map & Published & Len & Project).
  exists bytes, next. refine (conj Time (conj Map (conj Published (conj Len _)))).
  intros j target common who text At Start Interval Actor Id.
  destruct (projected_interval _ _ _ _ t (S event) _ _ _ _ _ Linked Exec ltac:(lia) At Start Interval) as (Frame & Done).
  destruct (Project j target common who text (proj2 (proj2 (proj2 Start))) Actor Id)
    as (updated & Edit & Count & Kept & Inj & Queue & Pool).
  exists updated. exact (conj (Done next updated Published Len (Pool _ Frame)) (conj Edit (conj Count (conj Kept (conj Inj Queue))))).
Qed.

Theorem published_row points program call run event pid b i actor id final :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  row_write run event pid b i actor id final -> 0 <= i < trace_cap ->
  exists t, published_image program run t event pid b i actor id final.
Proof. intros Linked Exec (t & Row) Space. exists t. eapply published_row_at; eassumption. Qed.
