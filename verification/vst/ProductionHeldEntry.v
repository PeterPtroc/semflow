From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProductionCritical ProductionExecution ProductionHeldMutex
  ProductionIntervalPool ProductionMutexInterval ProductionMutexSchedule ProductionPermitInterval ProductionPoolFrame ProductionPrivateSteps
  ProductionPublicImage ProductionPublicQueue ProductionPublicRows ProductionQueuePool ProductionRound ProductionSemop SysV.
From SemFlow Require Input ProductionDiagnostics ProgramLink.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).

Lemma public_slice program b cfg tasks run start stop t u :
  public_interval program b cfg tasks run start stop -> (start <= t)%nat -> (u <= stop)%nat ->
  public_interval program b cfg tasks run t u.
Proof. intros (Client & Read) L R. split; intros j e B; [apply Client|apply Read]; lia. Qed.

(* Preserve the common target across private steps and arbitrary peer schedules.
   The pool frame also accounts for a peer fork or exit during this interval. *)
Lemma public_same_mapping points program call run b cfg tasks t u bytes common :
  let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (t <= u)%nat ->
  projected_state pool b bytes b common (at_state run t) -> public_interval program b cfg tasks run t u ->
  mapping (host run u) = mapping (host run t) -> projected_state pool b bytes b common (at_state run u).
Proof.
  intros pool Linked Exec Bound State Interval Same.
  assert (Base : forall p, pool p b <> None) by (intro p; unfold pool, public_pool; rewrite public_backing; discriminate).
  destruct (projected_interval _ _ _ _ _ _ _ _ _ _ _ Linked Exec Bound Base State
    (public_projection _ _ _ _ _ _ _ Interval)) as (Frame & Done).
  apply Done; [rewrite Same; exact (proj1 (proj2 State))|reflexivity|].
  exact (pool_frame_projects _ _ _ _ _ _ _ (proj2 (proj2 (proj2 State))) Frame).
Qed.

Definition public_at program b cfg tasks run t := exists bytes common,
  projected_state (public_pool program b cfg tasks) b bytes b common (at_state run t).

Definition public_transfer program b cfg tasks run t u :=
  public_interval program b cfg tasks run t u -> public_at program b cfg tasks run t -> public_at program b cfg tasks run u.

Lemma transfer_join program b cfg tasks run t u v : (t <= u <= v)%nat ->
  public_transfer program b cfg tasks run t u -> public_transfer program b cfg tasks run u v ->
  public_transfer program b cfg tasks run t v.
Proof.
  intros Bounds Left Right Interval State. apply Right; [|apply Left; [|exact State]];
    (eapply public_slice; [exact Interval|lia|lia]).
Qed.

Lemma transfer_same points program call run b cfg tasks t u :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (t <= u)%nat ->
  mapping (host run u) = mapping (host run t) -> public_transfer program b cfg tasks run t u.
Proof.
  intros Linked Exec Le Same Interval (bytes & common & State). exists bytes,common.
  exact (public_same_mapping _ _ _ _ _ _ _ _ _ _ _ Linked Exec Le State Interval Same).
Qed.

Lemma transfer_frame points program call run b cfg tasks first t u last :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  (first <= t <= u)%nat -> (u <= last)%nat -> mapping (host run t) = mapping (host run first) ->
  public_transfer program b cfg tasks run t u -> mapping (host run last) = mapping (host run u) ->
  public_transfer program b cfg tasks run first last.
Proof.
  intros Linked Exec Bounds Le Pre Middle Post. eapply transfer_join with (u:=t); [lia| |].
  - eapply transfer_same; [exact Linked|exact Exec|lia|exact Pre].
  - eapply transfer_join with (u:=u); [lia|exact Middle|]. eapply transfer_same; [exact Linked|exact Exec|lia|exact Post].
Qed.

Lemma transfer_write program run t event pid b cfg i tasks id index final :
  projected_write program run t event pid b cfg i tasks id index final ->
  public_transfer program b cfg tasks run t (S event).
Proof.
  intros (bytes & next & Lt & Visible & _ & _ & Write) Interval (old & common & State).
  pose proof (proj1 (proj2 State)) as Map. rewrite (visible_backing _ _ _ _ Visible) in Map. injection Map as <-.
  destruct (Write common State Interval) as (updated & Done & _). now exists next,updated.
Qed.

Theorem held_buffer_entry points program call run conf tasks b cfg sid pid first t na nb live i acquire bytes common :
  let pool := public_pool program b cfg tasks in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < t)%nat -> private_span run pid (S first) t ->
  projected_state pool b bytes b common (at_state run first) -> public_interval program b cfg tasks run first t ->
  projected_state pool b bytes b common (at_state run t) /\ permit_interval run (Some pid) (S first) t /\
  live_mutex (host run t) sid (Some pid) /\ 792 <= Z.of_nat (length bytes) /\
  queue_view conf tasks b bytes (Input.capacity conf) na nb live.
Proof.
  intros pool Linked Exec Free Acq Begin Time Span State Interval.
  assert (Client : client_interval program b run (S first) t) by (intros j e B; apply (proj1 Interval); lia).
  destruct (held_span_mapping points program call run conf tasks b sid pid first (S first) t na nb live i acquire
    Linked Exec Free Acq Begin ltac:(lia) Time Client ltac:(intros j p op B; lia) Span) as (Quiet & Same).
  destruct (critical_prefix _ _ _ _ first t _ _ _ _ Exec Time (proj1 Free) (proj1 (proj2 Free)) Acq Begin Client Quiet)
    as (Commit & _ & _ & Held).
  split; [exact (public_same_mapping _ _ _ _ _ _ _ _ _ _ _ Linked Exec (Nat.lt_le_incl _ _ Time) State Interval
    (eq_trans Same Commit))|]. split; [exact Quiet|]. split; [exact Held|].
  destruct (proj2 (proj2 Free)) as (old & raw & m & v & Map & Import & Queue & _).
  rewrite (proj1 (proj2 State)) in Map. injection Map as <-. split; [|exact Queue].
  exact (proj1 (proj2 (free_image _ _ _ _ _ _ _ _ _ _ _ _ Free (proj1 (proj2 State)) Import))).
Qed.
