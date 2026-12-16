From Coq Require Import Classical_Prop Lia List PArith ZArith.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionAttachedPool ProductionCritical
  ProductionExecution ProductionInitialPool ProductionMutexInterval ProductionMutexSchedule ProductionPermitInterval
  ProductionRound ProductionSections ProductionSemop ProductionTimedFrame SysV TraceMutex.
From SemFlow Require ProductionDiagnostics ProgramLink SharedInit.

Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation commit run t pid batch :=
  (action_at run t = Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed)))).

Lemma observed_commit points program call run t b sid owner pid batch :
  execution program (linux points) call run -> attached_backing (at_state run t) b SharedInit.shared_size ->
  live_mutex (host run t) sid owner -> client_interval program b run t (S t) -> commit run t pid batch ->
  batch_event run t pid sid batch Committed /\
  ((owner = None /\ acquire_batch batch) \/ (owner = Some pid /\ release_batch batch)).
Proof.
  intros Exec Attached Live Client Action.
  pose proof (proj2 (attached_commit_action _ _ _ _ _ _ _ _ Exec Attached Action)) as Stock.
  destruct (Client t _ ltac:(lia) Action) as (op & Eq & [Request Replay] & _). injection Eq as <-.
  split.
  - destruct (proj1 Live) as (v & Values & _).
    destruct (production_batch_commit _ _ _ _ _ _ _ Stock Values) as (After & Check & Undo).
    split; [exact Action|]. exists v, (sum_batch batch v). refine (conj Values (conj After (conj _ Replay))).
    rewrite Undo. destruct batch; [destruct Request as [A|[R _]]; [inversion A|inversion R]|constructor; exact Check].
  - destruct Request as [Acquire|(Release & Held)].
    + left. split; [exact (proj1 (mutex_acquire_simulates _ _ _ _ _ _ (proj1 Live) Acquire Stock))|exact Acquire].
    + right. split; [now apply (holds_iff _ _ _ _ (proj1 Live))|exact Release].
Qed.

Definition opened run b sid conf tasks start t first pid acquire na nb live i :=
  history run b sid conf tasks start first na nb live i /\ first < t /\ acquire_batch acquire /\
  batch_event run first pid sid acquire Committed /\ permit_interval run (Some pid) (S first) t.

Definition scanned run b sid conf tasks start t :=
  (exists na nb live i, history run b sid conf tasks start t na nb live i) \/
  exists first pid acquire na nb live i, opened run b sid conf tasks start t first pid acquire na nb live i.

(* Source obligations are local to the holder. Neither a partition of the
   schedule nor an invariant about the next free state is an input. *)
Definition owner_steps run b sid conf tasks start stop := forall t first pid acquire na nb live i,
  t < stop -> opened run b sid conf tasks start t first pid acquire na nb live i ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  (forall code, action_at run t <> Some (KernelEvent (ProcessAction pid (Exited code)))) /\
  forall release, batch_event run t pid sid release Committed -> release_batch release ->
    exists xa xb out index, section run pid b sid conf tasks first t na nb live i xa xb out index.

Lemma opened_pool points program call run b sid conf records tasks start t first pid acquire na nb live i :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start t ->
  opened run b sid conf tasks start t first pid acquire na nb live i ->
  free_pool conf tasks (at_state run first) b sid na nb live i /\
  attached_backing (at_state run t) b SharedInit.shared_size /\ live_mutex (host run t) sid (Some pid).
Proof.
  intros Linked Exec Initial Client (Steps & Lt & Acquire & Event & Quiet).
  assert (Prefix : client_interval program b run start first) by (intros j e R; apply Client; lia).
  destruct (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Steps) as (Le & _ & _ & Free).
  assert (Inside : client_interval program b run (S first) t) by (intros j e R; apply Client; lia).
  split; [exact Free|]. exact (proj2 (proj2 (critical_prefix _ _ _ _ _ _ _ _ _ _ Exec Lt
    (proj1 Free) (proj1 (proj2 Free)) Acquire Event Inside Quiet))).
Qed.

(* Freeze the invariant at acquisition while the backing is being edited.
   Only a release has to reconstruct it, at the actual successor state. *)
Definition pool_predicate := nat -> Z -> Z -> list Buffer.item -> Z -> Prop.

Definition scan_with run b sid conf tasks start t (P : pool_predicate) :=
  (exists na nb live i, history run b sid conf tasks start t na nb live i /\ P t na nb live i) \/
  exists first pid acquire na nb live i, opened run b sid conf tasks start t first pid acquire na nb live i /\
    P first na nb live i.

Definition idle_preserves run b sid conf tasks start stop (P : pool_predicate) := forall t na nb live i,
  start <= t < stop -> free_pool conf tasks (at_state run t) b sid na nb live i ->
  permit_interval run None t (S t) -> P t na nb live i -> P (S t) na nb live i.

Definition owner_preserves run b sid conf tasks start stop (P : pool_predicate) := forall t first pid acquire na nb live i,
  t < stop -> opened run b sid conf tasks start t first pid acquire na nb live i ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> P first na nb live i ->
  (forall code, action_at run t <> Some (KernelEvent (ProcessAction pid (Exited code)))) /\
  forall release, batch_event run t pid sid release Committed -> release_batch release ->
    exists xa xb out index, section run pid b sid conf tasks first t na nb live i xa xb out index /\ P (S t) xa xb out index.

Theorem scan_invariant points program call run b sid conf records tasks start stop t (P : pool_predicate) :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  P start 0%Z 0%Z nil 0%Z -> idle_preserves run b sid conf tasks start stop P ->
  owner_preserves run b sid conf tasks start stop P -> start <= t <= stop -> scan_with run b sid conf tasks start t P.
Proof.
  intros Linked Exec Initial Client Seed Idle Owners (Le & Limit). induction Le as [|t Le IH].
  - left. exists 0%Z,0%Z,nil,0%Z. split; [constructor|exact Seed].
  - assert (Prefix : client_interval program b run start t) by (intros j e R; apply Client; lia).
    assert (One : client_interval program b run t (S t)) by (intros j e R; apply Client; lia).
    destruct (IH ltac:(lia)) as [(na & nb & live & i & Steps & Inv)|(first & pid & acquire & na & nb & live & i & Open & Inv)].
    + destruct (history_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Steps) as (_ & _ & _ & Pool).
      destruct (classic (exists pid batch, commit run t pid batch)) as [(pid & batch & Act)|No].
      * destruct (observed_commit _ _ _ _ _ _ _ _ _ _ Exec (proj1 Pool) (proj1 (proj2 Pool)) One Act) as (Event & [(_ & Acq)|(Eq & _)]);
          [|discriminate Eq]. right. exists t, pid, batch, na, nb, live, i.
        split; [|exact Inv].
        refine (conj Steps (conj (Nat.lt_succ_diag_r t) (conj Acq (conj Event _)))). intros j p op R; lia.
      * assert (Quiet : permit_interval run None t (S t)).
        { intros j p op R Act. assert (j = t) by lia. subst j. destruct op; try exact I.
          - intro Eq. discriminate Eq.
          - destruct ret; try exact I. exfalso. apply No. now exists p, batch. }
        left. exists na, nb, live, i. split; [eapply sections_idle; [exact Steps|lia|exact Quiet]|].
        apply Idle; [lia|exact Pool|exact Quiet|exact Inv].
    + destruct (opened_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Open)
        as (Free & Attached & Held).
      destruct (Owners _ _ _ _ _ _ _ _ Limit Open Free Inv) as (Alive & Finish).
      destruct (classic (exists batch, commit run t pid batch)) as [(batch & Act)|No].
      * destruct (observed_commit _ _ _ _ _ _ _ _ _ _ Exec Attached Held One Act) as (Event & [(Eq & _)|(_ & Rel)]);
          [discriminate Eq|]. destruct (Finish _ Event Rel) as (xa & xb & out & index & Done & Next).
        left. exists xa, xb, out, index. split; [eapply sections_release; [exact (proj1 Open)|exact Done]|exact Next].
      * right. exists first, pid, acquire, na, nb, live, i. destruct Open as (Steps & Lt & Acq & Event & Quiet).
        split; [|exact Inv].
        refine (conj Steps (conj _ (conj Acq (conj Event _)))); [lia|].
        intros j p op R Act. destruct (Nat.eq_dec j t) as [->|Other]; [|apply (Quiet j p op); [lia|exact Act]].
        destruct op; try exact I; cbn [uninterrupted].
        -- intro Eq. injection Eq as <-. eapply Alive; exact Act.
        -- destruct ret; try exact I. exists pid. split; [reflexivity|]. intros <-. apply No. now exists batch.
Qed.

Theorem scan_prefix points program call run b sid conf records tasks start stop t :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  owner_steps run b sid conf tasks start stop -> start <= t <= stop -> scanned run b sid conf tasks start t.
Proof.
  intros Linked Exec Initial Client Owners Range. set (P := fun (_ : nat) (_ _ : Z) (_ : list Buffer.item) (_ : Z) => True).
  assert (Preserve : owner_preserves run b sid conf tasks start stop P).
  { intros u first pid ac a d xs j Limit Open Free _.
    destruct (Owners _ _ _ _ _ _ _ _ Limit Open Free) as (Alive & Finish). split; [exact Alive|].
    intros batch Event Release. destruct (Finish _ Event Release) as (xa & xb & out & index & Done).
    exists xa,xb,out,index. now split. }
  destruct (scan_invariant _ _ _ _ _ _ _ _ _ _ _ _ P Linked Exec Initial Client I
    ltac:(unfold idle_preserves, P; auto) Preserve Range) as [(a & d & xs & j & H & _)|(u & p & ac & a & d & xs & j & H & _)].
  - left. now exists a,d,xs,j.
  - right. now exists u,p,ac,a,d,xs,j.
Qed.

(* A real successful acquisition rules out the outstanding-holder branch
   of the scan, including when the candidate holder is the caller itself. *)
Lemma acquired_invariant points program call run b sid conf records tasks start stop first pid acquire (P : pool_predicate) :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  scan_with run b sid conf tasks start first P -> start <= first <= stop -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed ->
  exists na nb live i, history run b sid conf tasks start first na nb live i /\ P first na nb live i.
Proof.
  intros Linked Exec Initial Client Scan Le Acquire Event.
  destruct Scan as [Done|(j & who & batch & na & nb & live & i & Open & _)]; [exact Done|].
  assert (Prefix : client_interval program b run start first) by (intros k e R; apply Client; lia).
  destruct (opened_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Open)
    as (_ & Attached & Held).
  pose proof (proj2 (attached_commit _ _ _ _ _ _ _ _ _ Exec Attached Event)) as Stock.
  pose proof (proj1 (mutex_acquire_simulates _ _ _ _ _ _ (proj1 Held) Acquire Stock)) as Eq. discriminate Eq.
Qed.

Theorem acquired_history points program call run b sid conf records tasks start stop first pid acquire :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  owner_steps run b sid conf tasks start stop -> start <= first <= stop -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed ->
  exists na nb live i, history run b sid conf tasks start first na nb live i.
Proof.
  intros Linked Exec Initial Client Owners Le Acquire Event.
  pose proof (scan_prefix _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Client Owners Le) as Scan.
  assert (Trivial : scan_with run b sid conf tasks start first (fun _ _ _ _ _ => True)).
  { destruct Scan as [(a & d & xs & j & H)|(u & p & ac & a & d & xs & j & H)].
    - left. exists a,d,xs,j. now split.
    - right. exists u,p,ac,a,d,xs,j. now split. }
  destruct (acquired_invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Client Trivial Le Acquire Event)
    as (a & d & xs & j & H & _). now exists a,d,xs,j.
Qed.

Theorem scanned_free points program call run b sid conf records tasks start stop t :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  initial_pool conf records tasks (at_state run start) b sid -> client_interval program b run start stop ->
  owner_steps run b sid conf tasks start stop -> start <= t <= stop ->
  (forall pid, ~ holds (host run t) pid) ->
  exists na nb live i, history run b sid conf tasks start t na nb live i /\
    free_pool conf tasks (at_state run t) b sid na nb live i.
Proof.
  intros Linked Exec Initial Client Owners Le Free.
  assert (Prefix : client_interval program b run start t) by (intros k e R; apply Client; lia).
  destruct (scan_prefix _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Client Owners Le)
    as [(na & nb & live & i & Done)|(j & who & batch & na & nb & live & i & Open)].
  - exists na, nb, live, i. split; [exact Done|]. eapply sections_free; [exact Linked|exact Exec|
      exact (initial_free_pool _ _ _ _ _ _ Initial)|exact Done|exact Prefix].
  - destruct (opened_pool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Initial Prefix Open)
      as (_ & Attached & Held). exfalso. apply (Free who), (holds_iff _ _ _ _ (proj1 Held)). reflexivity.
Qed.
