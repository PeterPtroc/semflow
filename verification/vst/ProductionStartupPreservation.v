From Coq Require Import Lia List ZArith.
From VST.veric Require Import juicy_base juicy_mem.
From VST.zlist Require Import sublist.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionDelayStack
  ProductionExecution ProductionReap ProductionReportImage ProductionSavedReport ProductionSpawn
  ProductionStartupCut ProductionWorkerBase ProductionWorkerInterval ProductionWorkerStatic.
From SemFlow Require ProductionDiagnostics ProgramLink SharedProjection WorkerSpawnResources.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Open Scope Z_scope.

(* The image is chosen once, including when a cut is taken while asleep.
   The last state is still live at a delivery cut, before the signal step. *)
Definition report_span program call run b pid n t :=
  exists cell stream fmt original, report_image program call run b cell stream fmt original /\
    forall j, (n <= j <= t)%nat -> running_at pid (at_state run j) /\
      forall a, a = cell \/ a = stream \/ a = fmt -> saved_block pid a b original (at_state run j).

Lemma report_span_at program call run b pid n t j :
  report_span program call run b pid n t -> (n <= j <= t)%nat ->
  saved_report program call run b pid (at_state run j).
Proof.
  intros (cell & stream & fmt & original & Image & Span) Range.
  exists cell,stream,fmt,original. exact (conj Image (proj2 (Span j Range))).
Qed.

Theorem worker_report_span points program call run b pid n t :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  worker_interval program (linux points) run pid n t ->
  saved_report program call run b pid (at_state run n) -> running_at pid (at_state run t) ->
  report_span program call run b pid n t.
Proof.
  intros Link Exec (Quiet & Acts & Progress) (cell & stream & fmt & original & Image & Saved) End.
  exists cell,stream,fmt,original. split; [exact Image|]. intros j Range.
  assert (Live : running_at pid (at_state run j)).
  { destruct (Nat.eq_dec j t) as [->|Ne]; [exact End|].
    exact (progress_running _ _ _ _ (Progress j ltac:(lia))). }
  split; [exact Live|]. intros a Which.
  eapply worker_static_interval; [exact Link|exact Exec| |exact (proj1 Range)| |exact (Saved _ Which)|exact Live].
  - destruct Image as (_ & _ & _ & S & C & F & _). destruct Which as [->|[-> | ->]]; assumption.
  - split; [intros i batch B;apply Quiet;lia|]. split.
    + intros i e B. apply Acts. lia.
    + intros i B. apply Progress. lia.
Qed.

(* Keep the frame outside the disjunction. A postcondition of worker_cut
   alone is unavailable at an observation or a pending delivery. *)
Definition reporting_cut program ext call run b pid n stop (Q : nat -> Prop) :=
  exists t, (n <= t <= stop)%nat /\ worker_interval program ext run pid n t /\
    report_span program call run b pid n t /\
    (Q t \/ (running_at pid (at_state run t) /\ worker_progress program ext pid (at_state run t) /\
      (t = stop \/ action_at run t = Some (SigkillDelivered pid)))).

Lemma protect_worker_cut points program call run b pid n stop P Q :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  saved_report program call run b pid (at_state run n) ->
  worker_cut program (linux points) run pid n stop P ->
  (forall t, P t -> running_at pid (at_state run t)) ->
  (forall t, saved_report program call run b pid (at_state run t) -> P t -> Q t) ->
  reporting_cut program (linux points) call run b pid n stop Q.
Proof.
  intros Link Exec Saved (t & Range & Trace & Result) Running Next.
  assert (Live : running_at pid (at_state run t)) by (destruct Result as [Here|[Here _]]; auto).
  pose proof (worker_report_span _ _ _ _ _ _ _ _ Link Exec Trace Saved Live) as Span.
  exists t. refine (conj Range (conj Trace (conj Span _))).
  destruct Result as [Here|Early]; [left|now right].
  exact (Next t (report_span_at _ _ _ _ _ _ _ t Span ltac:(lia)) Here).
Qed.

Lemma worker_snapshot_import ep b rb cfg actors tasks jm bytes m :
  worker_snapshot ep b rb cfg actors tasks jm ->
  import_shared (Some (shared_view b bytes)) (m_dry jm) = Some m ->
  exists after, m_dry after = m /\ worker_snapshot ep b rb cfg actors tasks after /\
    Mem.loadv Mint32 (m_dry after) ep = Mem.loadv Mint32 (m_dry jm) ep.
Proof.
  intros [Valid (eb & eo & sid & conf & producers & status & children & cells &
    -> & Err & Align & Table & Cfg & Private & Owned)] Import.
  pose proof (spawn_frame_outside children cells cfg (Zlength actors) b _ Table Cfg Private) as Outside.
  destruct (WorkerSpawnResources.shared_refresh_preserves_private_assertion _ _ _ _ Import
    (Outside bytes) Owned) as (after & Dry & Frame).
  exists after. split; [exact Dry|]. split.
  - split.
    + unfold Mem.valid_block. rewrite Dry, (Mem.nextblock_storebytes _ _ _ _ _ Import). exact Valid.
    + exists eb,eo,sid,conf,producers,status,children,cells.
      exact (conj eq_refl (conj Err (conj Align (conj Table (conj Cfg (conj Private Frame)))))).
  - rewrite Dry. exact (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb _ (or_introl Err)).
Qed.

(* Tie the VST postcondition to both the archived process and the image
   produced by importing the current shared bytes for its next step. *)
Definition synced_control pid parent ep b jm c s :=
  at_control pid parent ep b (m_dry jm) c s /\ exists archived bytes,
    current_process s pid = Some (process parent ep (Running (c archived))) /\
    visible_mapping s (Some pid) = Some (shared_view b bytes) /\
    import_shared (Some (shared_view b bytes)) archived = Some (m_dry jm).

Theorem worker_snapshot_sync pid parent ep b rb cfg actors tasks jm c s :
  worker_snapshot ep b rb cfg actors tasks jm -> at_control pid parent ep b (m_dry jm) c s ->
  exists ready, worker_snapshot ep b rb cfg actors tasks ready /\
    synced_control pid parent ep b ready c s /\
    Mem.loadv Mint32 (m_dry ready) ep = Mem.loadv Mint32 (m_dry jm) ep.
Proof.
  intros Snap (old & bytes & archived & At & Idle & View & Size & Import).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (m & Direct & Refresh).
  destruct (worker_snapshot_import _ _ _ _ _ _ _ _ _ Snap Direct) as (ready & Dry & After & Load).
  exists ready. split; [exact After|]. split; [|exact Load]. unfold synced_control. rewrite Dry. split.
  - destruct (SharedProjection.import_new_backing _ _ _ _ _ (eq_sym Size) Direct) as (back & Back & Reload).
    assert (back = archived) as -> by congruence.
    exists old,bytes,archived. exact (conj At (conj Idle (conj View (conj Size Reload)))).
  - exists archived,bytes. exact (conj At (conj View Refresh)).
Qed.

Theorem startup_delay_resources points program call run n stop pid parent ep b rb cfg actors tasks jm k ms :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  0 <= ms <= 3000 -> saved_report program call run b pid (at_state run n) ->
  worker_snapshot ep b rb cfg actors tasks jm ->
  at_control pid parent ep b (m_dry jm) (delay_call k ms) (at_state run n) ->
  reporting_cut program (linux points) call run b pid n stop (fun t => exists ready (failed : bool),
    worker_snapshot ep b rb cfg actors tasks ready /\ synced_control pid parent ep b ready
      (Returnstate (if failed then Vint Int.mone else Vint Int.zero) (call_cont k)) (at_state run t) /\
    (failed = true -> exists err, Mem.loadv Mint32 (m_dry ready) ep = Some (Vint err))).
Proof.
  intros Link Exec Time Range Saved Snap At.
  eapply protect_worker_cut; [exact Link|exact Exec|exact Saved|
    exact (interruptible_snapshot_delay _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k ms Link Exec Time Range Snap At)| |].
  - intros t (after & failed & _ & Here & _). exact (control_running _ _ _ _ _ _ _ Here).
  - intros t _ (after & failed & New & Here & Error).
    destruct (worker_snapshot_sync _ _ _ _ _ _ _ _ _ _ _ New Here) as (ready & Frame & Synced & Load).
    exists ready,failed. split; [exact Frame|]. split; [exact Synced|]. rewrite Load. exact Error.
Qed.
