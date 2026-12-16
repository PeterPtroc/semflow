From Coq Require Import Arith Lia PArith.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionAttachedPool ProductionCritical
  ProductionExecution ProductionMutexInterval ProductionPermitInterval ProductionPrivateSteps ProductionRound
  ProductionSectionWrites ProductionSemop SysV.
From SemFlow Require ProductionDiagnostics ProgramLink.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).

Lemma private_permits run pid first n u :
  permit_interval run (Some pid) first n -> private_span run pid n u -> permit_interval run (Some pid) first u.
Proof.
  intros Quiet Span t who op R Action. destruct (Nat.lt_ge_cases t n); [exact (Quiet t who op ltac:(lia) Action)|].
  destruct (Pos.eq_dec who pid) as [->|Other].
  - destruct (Span t _ ltac:(lia) Action eq_refl) as ([[Eq _]|(batch & Eq & _)] & _); inversion Eq; exact I.
  - destruct op; cbn [uninterrupted]; try exact I; [congruence|].
    destruct ret; [exists pid; split; congruence|exact I|exact I].
Qed.

(* Peers are covered by the mutex invariant, while the actual owner's
   stack writes and interrupted calls carry their own export equations. *)
Theorem held_span_mapping points program call run conf tasks b sid pid first n u na nb live i acquire :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> first < n -> n <= u ->
  client_interval program b run (S first) u -> permit_interval run (Some pid) (S first) n ->
  private_span run pid n u ->
  permit_interval run (Some pid) (S first) u /\ mapping (host run u) = mapping (host run n).
Proof.
  intros Linked Exec (Full & Free & _) Acq Begin Time Bound Client Quiet Span.
  pose proof (private_permits _ _ _ _ _ Quiet Span) as Silent. split; [exact Silent|].
  induction Bound as [|t Bound IH]; [reflexivity|].
  transitivity (mapping (host run t)).
  2: { apply IH; [intros j e B; apply Client|intros j e B; apply Span|intros j p op B; apply Silent]; lia. }
  pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action; [|now rewrite (proj1 Step)].
  destruct (critical_prefix _ _ _ _ first t _ _ _ _ Exec ltac:(lia) Full Free Acq Begin)
    as (_ & _ & Attached & Held); [intros j e R; apply Client; lia|intros j p op R; apply Silent; lia|].
  assert (Visible : visible_mapping (at_state run (S t)) (Some pid) = visible_mapping (at_state run t) (Some pid)).
  { assert (Dec : {event_process event = Some pid} + {event_process event <> Some pid}) by (decide equality; apply Pos.eq_dec).
    destruct Dec as [Self|Other]; [exact (proj2 (Span t event ltac:(lia) Action Self))|].
    exact (proj2 (owner_protected_view _ _ _ _ t (S t) _ _ _ _ Linked Exec Attached Held
      ltac:(intros j e R; apply Client; lia)) t event ltac:(lia) ltac:(intros j e R; lia) Action Other). }
  destruct (Client t event ltac:(lia) Action) as (op & -> & _).
  pose proof (attached_kernel_backing _ _ _ _ _ _ _ (proj2 Step) Attached) as Next.
  unfold visible_mapping, uses_shared_view in Visible. now rewrite (proj1 Attached), (proj1 Next) in Visible.
Qed.

Theorem held_private_span points program call run conf tasks b sid pid first n u na nb live i acquire release xa xb out index :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> first < n -> n <= u ->
  client_interval program b run (S first) u -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index -> private_span run pid n u ->
  permit_interval run (Some pid) (S first) u /\ mapping (host run u) = mapping (host run n) /\
  staged run b conf tasks first u na nb live i acquire release xa xb out index.
Proof.
  intros Linked Exec Free Acq Begin Time Bound Client Quiet Stage Span.
  destruct (held_span_mapping _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Free Acq Begin Time Bound Client Quiet Span)
    as (Silent & Same). split; [exact Silent|]. split; [exact Same|]. eapply staged_move; [exact Stage|exact Same].
Qed.

Theorem held_log_begin points program call run conf tasks b sid pid first n na nb live i :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> batch_event run first pid sid lock_batch Committed ->
  first < n -> client_interval program b run (S first) n -> private_span run pid (S first) n ->
  permit_interval run (Some pid) (S first) n /\ mapping (host run n) = mapping (host run first) /\
  staged run b conf tasks first n na nb live i lock_batch unlock_batch na nb live i.
Proof.
  intros Linked Exec Free Begin Time Client Span.
  pose proof (proj1 (critical_prefix _ _ _ _ first (S first) _ _ _ _ Exec ltac:(lia) (proj1 Free) (proj1 (proj2 Free))
    AcquireLock Begin ltac:(intros j e R; lia) ltac:(intros j p op R; lia))) as Same.
  destruct (held_span_mapping points program call run conf tasks b sid pid first (S first) n na nb live i lock_batch
    Linked Exec Free AcquireLock Begin ltac:(lia) Time Client ltac:(intros j p op R; lia) Span) as (Quiet & Map).
  split; [exact Quiet|]. split; [exact (eq_trans Map Same)|].
  eapply staged_move; [eapply staged_log; exact Free|exact (eq_trans Map Same)].
Qed.

Theorem held_log_end points program call run conf tasks b sid pid first n last na nb live i acquire release xa xb out index :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> first < n -> n <= last ->
  client_interval program b run (S first) last -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index -> private_span run pid n last ->
  batch_event run last pid sid release Committed ->
  section run pid b sid conf tasks first last na nb live i xa xb out index /\
  free_pool conf tasks (at_state run (S last)) b sid xa xb out index /\ mapping (host run (S last)) = mapping (host run n).
Proof.
  intros Linked Exec Free Acq Begin Time Bound Client Quiet Stage Span End.
  destruct (held_private_span points program call run conf tasks b sid pid first n last na nb live i acquire release xa xb out index Linked Exec Free Acq Begin Time Bound
    Client Quiet Stage Span) as (Silent & Same & Final).
  pose proof (staged_release _ _ _ _ _ _ first last _ _ _ _ _ _ _ _ _ _ ltac:(lia) Silent Begin End Final) as Section.
  split; [exact Section|]. split; [exact (proj1 (section_free_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exec Client Free Section))|].
  destruct (critical_prefix _ _ _ _ first last _ _ _ _ Exec ltac:(lia) (proj1 Free) (proj1 (proj2 Free)) Acq Begin Client Silent)
    as (_ & _ & Attached & Held).
  assert (Rel : release_batch release).
  { destruct Stage as (old & src & m & after & current & raw & before & Start & From & Edit & _). destruct Edit; constructor. }
  exact (eq_trans (proj2 (mutex_release_simulates _ _ _ _ _ (proj1 Held) Rel
    (proj2 (attached_commit _ _ _ _ _ _ _ _ _ Exec Attached End)))) Same).
Qed.
