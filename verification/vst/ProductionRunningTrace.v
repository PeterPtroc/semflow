From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionExecution ProductionPoolFrame ProductionQueueImage
  ProductionRunningPool ProductionTraceProjection ProductionTraceRecord SharedProjection TraceRecordProof.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation host run t := (host_of (at_state run t)).

Definition running_value (j : positive -> meminj) w v image :=
  forall pid p st, PTree.get pid (processes w) = Some p -> life p = Running st -> Val.inject (j pid) v image.

Lemma running_common j w b bytes v image :
  running_value j w v image -> common_value (running_family j w b bytes) v image.
Proof. intros Images f base (pid & p & st & Found & Live & -> & _). exact (Images _ _ _ Found Live). Qed.

(* The entry snapshot and the published view are the actual two endpoints
   of this row. The target memory can be supplied later by the invariant. *)
Definition running_row_image run t event pid b i actor id final :=
  exists bytes next, (t < event)%nat /\ visible_mapping (at_state run t) (Some pid) = backing b bytes /\
    mapping (host run (S event)) = backing b next /\ length next = length bytes /\
    forall j target common who text,
      running_views_project j (host run t) (shared_view b bytes) target common ->
      running_value j (host run t) actor who -> running_value j (host run t) id text ->
      exists updated, trace_effect target i who text common updated /\
        Mem.load Mint32 updated target 788 = Some (vint (i+1)) /\
        Mem.unchanged_on (outside_record target i) common updated /\ Mem.inject (j pid) (m_dry final) updated /\
        (forall conf tasks cap na nb live, queue_image conf tasks common target cap na nb live ->
          queue_image conf tasks updated target cap na nb live) /\
        (forall after, pool_frame j b (Z.of_nat (length bytes)) (host run t) after ->
          running_views_project j after (shared_view b next) target updated).

Theorem running_row_at run t event pid b i actor id final :
  row_write_at run t event pid b i actor id final -> 0 <= i < trace_cap ->
  running_row_image run t event pid b i actor id final.
Proof.
  intros (base & bytes & synced & next & Time & Map & Import & Member & Size & Effect & Published & Len & Sync) Space.
  exists bytes, next. refine (conj Time (conj Map (conj Published (conj Len _)))).
  intros j target common who text Images Actor Id.
  assert (Fit : TraceRecordWrite.slot_offset i + 32 <= Z.of_nat (length bytes)).
  { change (792 + i * 32 + 32 <= Z.of_nat (length bytes)) in Size. unfold TraceRecordWrite.slot_offset. lia. }
  pose proof (proj1 (running_pool _ _ _ _ _ _ ) Images) as Pool.
  destruct (trace_projects_pool _ _ _ _ _ base _ _ _ _ _ _ _ _ Pool (ex_intro (fun f => running_family j (host run t) b bytes f base) (j pid) (Member j))
    (running_common _ _ _ _ _ _ Actor) (running_common _ _ _ _ _ _ Id) Import Space Fit Effect Len Sync)
    as (updated & Edit & More & Direct & Frame).
  destruct (More _ _ (Member j)) as (_ & out & Read & Inj). assert (out = m_dry final) as -> by congruence.
  exists updated. refine (conj Edit (conj _ (conj Frame (conj Inj (conj _ _))))).
  - destruct Edit as (filled & _ & Write). eapply Mem.load_store_same in Write. exact Write.
  - intros. eapply trace_queue; eassumption.
  - intros after Kept. eapply pool_frame_projects; [eapply updated_running_pool; exact More|now rewrite Len].
Qed.

Theorem running_row run event pid b i actor id final :
  row_write run event pid b i actor id final -> 0 <= i < trace_cap ->
  exists t, running_row_image run t event pid b i actor id final.
Proof. intros (t & Write) Space. exists t. now apply running_row_at. Qed.
