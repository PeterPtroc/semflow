From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ClightProjection ProcessCore ProductionBufferAppend ProductionBufferRemove
  ProductionConsumerBegin ProductionConsumerLog ProductionControl ProductionExecution ProductionGetProjection
  ProductionGetReturn ProductionIntervalPool ProductionPoolAppend ProductionPoolFrame ProductionPoolStore
  ProductionProducerBuffer ProductionPutSource ProductionQueueImage ProductionRunningPool ProductionTaskLoads
  ProductionTimedFrame ProductionTraceFields SharedProjection.
From SemFlow Require Buffer ConfigTask ConfigTaskRefinement Input ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation host run t := (host_of (at_state run t)).

Definition queue_view conf tasks b bytes cap na nb live := exists raw m,
  import_shared (backing b bytes) raw = Some m /\ queue_image conf tasks m b cap na nb live.

Lemma read_queue_view conf tasks b bytes cap na nb live raw synced :
  queue_view conf tasks b bytes cap na nb live -> import_shared (backing b bytes) raw = Some synced ->
  784 <= Z.of_nat (length bytes) -> queue_image conf tasks synced b cap na nb live.
Proof. intros (base & m & From & Queue) To Size. eapply peer_queue_image; [exact From|exact To|exact Size|exact Queue]. Qed.

Lemma visible_backing s pid b bytes : visible_mapping s (Some pid) = backing b bytes -> mapping (host_of s) = backing b bytes.
Proof. unfold visible_mapping. destruct uses_shared_view; [auto|discriminate]. Qed.

Lemma advance_pool points program call run t u j b bytes target common next updated :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (t <= u)%nat ->
  (forall p, j p b <> None) -> projected_state j b bytes target common (at_state run t) ->
  kernel_interval program j b run t u -> mapping (host run u) = backing b next -> length next = length bytes ->
  projected_pool (running_family j (host run t) b bytes) b next target updated ->
  projected_state j b next target updated (at_state run u).
Proof.
  intros Linked Exec Le At Start Interval View Len More.
  destruct (projected_interval _ _ _ _ _ _ _ _ _ _ _ Linked Exec Le At Start Interval) as (Frame & Done).
  apply (Done _ _ View Len). eapply pool_frame_projects; [eapply updated_running_pool; exact More|now rewrite Len].
Qed.

(* Consume the concrete endpoints returned by bounded_put_return. No
   agreement about unrelated fields of the private snapshots is needed. *)
Theorem published_put points program call run t u j b bytes target common pid parent ep base k te cfg r job
    conf tasks synced cap na nb live next after text :
  let lane := lane_bit (Input.task_kind job) in let pa := Input.pa_count conf in let id := id_of (Znth r tasks) in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (t <= u)%nat ->
  (forall p, j p b <> None) -> projected_state j b bytes target common (at_state run t) ->
  kernel_interval program j b run t u -> queue_view conf tasks b bytes cap na nb live ->
  at_control pid parent ep b base (buffer_entry k te b cfg r) (at_state run t) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes -> import_shared (backing b bytes) base = Some synced ->
  784 <= Z.of_nat (length bytes) -> 0 <= r < Zlength tasks -> ConfigTaskRefinement.entry_matches pa (Znth r tasks) job ->
  na + nb < cap -> lane_count lane na nb < cap-1 -> (forall p, j p id = Some (text,0)) ->
  appended synced b na nb id lane (Input.task_value job) (assigned_index pa job) after ->
  visible_mapping (at_state run u) (Some pid) = backing b next -> length next = length bytes ->
  import_shared (backing b next) base = Some after ->
  queue_view conf tasks b next cap (bumped na lane false) (bumped nb lane true) (live ++ [queued_task conf tasks r job]) /\
  exists updated, projected_state j b next target updated (at_state run u) /\ Mem.inject (j pid) after updated /\
    appended common target na nb text lane (Input.task_value job) (assigned_index pa job) updated.
Proof.
  intros lane pa id Linked Exec Le At Start Interval Queue Control Map Import Size Index Match Room Lane Text Edit View Len Direct.
  pose proof (read_queue_view _ _ _ _ _ _ _ _ _ _ Queue Import Size) as Image.
  split; [exists base, after; split; [exact Direct|eapply append_queue_image; eassumption]|].
  pose proof (control_member j _ _ _ _ _ _ _ _ _ Control ltac:(reflexivity) Map Import) as Member.
  pose proof (proj1 (running_pool _ _ _ _ _ _) (proj2 (proj2 (proj2 Start)))) as Pool.
  assert (Same : common_block (running_family j (host run t) b bytes) id text).
  { intros f raw (p & q & st & _ & _ & -> & _). apply Text. }
  destruct Image as (Ok & Words & _).
  destruct (pool_append _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pool
    (ex_intro (fun f => running_family j (host run t) b bytes f base) (j pid) Member) Same Import Size
    (proj1 Ok) Words Room Lane Edit Len Direct) as (updated & Effect & _ & _ & More).
  destruct (More _ _ Member) as (_ & out & Read & Inj). assert (out = after) as -> by congruence.
  exists updated. refine (conj _ (conj Inj Effect)).
  exact (advance_pool _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Le At Start Interval (visible_backing _ _ _ _ View) Len More).
Qed.

Theorem published_get points program call run t u j b bytes target common pid parent ep base k x te a
    conf tasks synced cap na nb live lane i written next after :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (t <= u)%nat ->
  (forall p, j p b <> None) -> projected_state j b bytes target common (at_state run t) ->
  kernel_interval program j b run t u -> queue_view conf tasks b bytes cap na nb live ->
  at_control pid parent ep b base (get_entry k x te b a) (at_state run t) ->
  visible_mapping (at_state run t) (Some pid) = backing b bytes -> import_shared (backing b bytes) base = Some synced ->
  784 <= Z.of_nat (length bytes) -> j pid x = None -> (forall p, blockwise (j p)) ->
  get_effect (globalenv program) b (Z.of_nat (length bytes)) (get_cont k x te) x synced written after cap na nb live lane i ->
  visible_mapping (at_state run u) (Some pid) = backing b next -> length next = length bytes ->
  import_shared (backing b bytes) written = Some written -> import_shared (backing b next) written = Some after ->
  (exists job, task_origin conf tasks (Znth i live) job) /\
  queue_view conf tasks b next cap (reduced na lane false) (reduced nb lane true) (remove_Znth i live) /\
  exists updated, projected_state j b next target updated (at_state run u) /\ Mem.inject (j pid) after updated.
Proof.
  intros Linked Exec Le At Start Interval Queue Control Map Import Size Private Blocks Edit View Len Sync Direct.
  pose proof (read_queue_view _ _ _ _ _ _ _ _ _ _ Queue Import Size) as Image.
  destruct (remove_queue_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Image Edit) as (Origin & Result).
  refine (conj Origin (conj (ex_intro _ written (ex_intro _ after (conj Direct Result))) _)).
  pose proof (control_member j _ _ _ _ _ _ _ _ _ Control ltac:(reflexivity) Map Import) as Member.
  pose proof (proj1 (running_pool _ _ _ _ _ _) (proj2 (proj2 (proj2 Start)))) as Pool.
  assert (All : forall f raw, running_family j (host run t) b bytes f raw -> blockwise f).
  { intros f raw (p & q & st & _ & _ & -> & _). apply Blocks. }
  destruct Image as (Ok & _ & Slots & _).
  destruct (get_projects_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pool Member Private All Import Size Ok Slots
    Sync Len Direct Edit) as (updated & More & Path).
  destruct (More (j pid) written (or_intror (conj eq_refl eq_refl))) as (_ & out & Read & Inj).
  assert (out = after) as -> by congruence. exists updated. split; [|exact Inj].
  eapply advance_pool; [exact Linked|exact Exec|exact Le|exact At|exact Start|exact Interval|eapply visible_backing; exact View|exact Len|].
  intros f raw In. apply More. now left.
Qed.
