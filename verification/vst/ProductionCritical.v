From Coq Require Import Lia List PArith ZArith.
From compcert Require Import AST Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProcessSleep ProductionAdmission ProductionAttachedPool
  ProductionBalance ProductionExecution ProductionInitialPool ProductionMutexInterval ProductionMutexSchedule
  ProductionPermitInterval ProductionPrivateSchedule ProductionQueuePool ProductionSemop ProductionTimedFrame SysV.
From SemFlow Require Input MmapGuard ProductionDiagnostics ProgramLink SharedInit TraceRecordProof.

Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition free_pool conf tasks s b sid na nb live i :=
  attached_backing s b SharedInit.shared_size /\ live_mutex (host_of s) sid None /\
  free_view conf tasks s b sid na nb live i.

Lemma initial_free_pool conf records tasks s b sid : initial_pool conf records tasks s b sid ->
  free_pool conf tasks s b sid 0 0 [] 0.
Proof.
  intro Initial. split; [exact (proj1 Initial)|]. split; [|now apply initial_free_view with records].
  split; [exact (proj1 (proj2 (proj2 Initial)))|intros p Eq; discriminate Eq].
Qed.

Local Lemma timed_commit rt pid batch next :
  timed_step MmapGuard.linux_step rt (ProcessAction pid (SemopEnded batch Committed)) next ->
  clight_production_fragment (timed_process_host rt) pid (SemopEnded batch Committed) (timed_process_host next).
Proof. intro Step. inversion Step; subst. eapply nonlocal_stock; [eassumption|discriminate]. Qed.

Lemma attached_commit_action points program call run j b pid batch :
  execution program (linux points) call run -> attached_backing (at_state run j) b SharedInit.shared_size ->
  action_at run j = Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))) ->
  attached_backing (at_state run (S j)) b SharedInit.shared_size /\
  clight_production_fragment (host run j) pid (SemopEnded batch Committed) (host run (S j)).
Proof.
  intros Exec Attached Action. pose proof (proj2 Exec j) as Step. rewrite Action in Step.
  destruct Step as [_ Move]. split; [eapply attached_kernel_backing; eassumption|].
  inversion Move as [before event next Timed| | |]; subst.
  pose proof (proj1 Attached) as Active. unfold runtime_for, uses_shared_view in Timed.
  cbn [timed_actor] in Timed. rewrite Active in Timed.
  cbn [host_of project_kernel runtime merge_runtime timed_process_host host_mapping]. rewrite Active.
  pose proof (timed_commit _ _ _ _ Timed) as Stock. unfold host_mapping.
  destruct (timed_process_host next). exact Stock.
Qed.

Lemma attached_commit points program call run j b sid pid batch :
  execution program (linux points) call run -> attached_backing (at_state run j) b SharedInit.shared_size ->
  batch_event run j pid sid batch Committed ->
  attached_backing (at_state run (S j)) b SharedInit.shared_size /\
  clight_production_fragment (host run j) pid (SemopEnded batch Committed) (host run (S j)).
Proof. intros Exec Attached (Action & _). eapply attached_commit_action; eassumption. Qed.

Theorem critical_prefix points program call run first last pid b sid acquire :
  execution program (linux points) call run -> first < last ->
  attached_backing (at_state run first) b SharedInit.shared_size -> live_mutex (host run first) sid None ->
  acquire_batch acquire -> batch_event run first pid sid acquire Committed ->
  client_interval program b run (S first) last -> permit_interval run (Some pid) (S first) last ->
  mapping (host run (S first)) = mapping (host run first) /\
  semaphore_set (host run last) = semaphore_set (host run (S first)) /\
  attached_backing (at_state run last) b SharedInit.shared_size /\ live_mutex (host run last) sid (Some pid).
Proof.
  intros Exec Order Attached Free Acquire Begin Client Quiet.
  destruct (attached_commit _ _ _ _ _ _ _ _ _ Exec Attached Begin) as (Full & Stock).
  destruct (mutex_acquire_simulates _ _ _ _ _ _ (proj1 Free) Acquire Stock) as (_ & Locked & Map).
  assert (Live : live_mutex (host run (S first)) sid (Some pid)).
  { split; [exact Locked|]. intros who Eq. injection Eq as <-.
    destruct Stock as (prog & Link & Step). inversion Step; subst.
    match goal with Red : reduce _ _ _ _ _ _ _ _ _ |- _ => inversion Red; subst end.
    eexists _, _. split; [apply Maps.PTree.gss|reflexivity]. }
  destruct (interval_permits _ _ _ _ _ _ _ _ _ Exec Order Live Client Quiet) as (Same & Held).
  refine (conj Map (conj Same (conj _ Held))).
  eapply attached_interval_backing; [exact Exec|exact Order|exact Full|].
  intros t e R Action. destruct (Client t e R Action) as (op & -> & _). now exists op.
Qed.

Definition quiet_owner program b run owner start stop := forall t op pid,
  start <= t < stop -> action_at run t = Some (KernelEvent op) -> timed_actor op = Some pid ->
  owner = Some pid -> private_timer program b (runtime (at_state run t)) op.

Theorem quiet_mapping points program call run start stop b sid owner :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> start <= stop ->
  attached_backing (at_state run start) b SharedInit.shared_size -> live_mutex (host run start) sid owner ->
  client_interval program b run start stop -> permit_interval run owner start stop ->
  quiet_owner program b run owner start stop ->
  mapping (host run stop) = mapping (host run start) /\ attached_backing (at_state run stop) b SharedInit.shared_size.
Proof.
  intros Linked Exec Le Full Initial. induction Le as [|t Le IH]; intros Client Quiet Owner; [now split|].
  assert (Prefix : client_interval program b run start t) by (intros j e R; apply Client; lia).
  assert (Silent : permit_interval run owner start t) by (intros j p op R; apply Quiet; lia).
  destruct (IH Prefix Silent) as (Same & Attached); [intros j e p R; apply Owner; lia|].
  pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [event|] eqn:Action.
  - assert (Time : start <= t < S t) by lia. destruct (Client _ _ Time Action) as (op & -> & _ & Private).
    pose proof (attached_kernel_backing _ _ _ _ _ _ _ (proj2 Step) Attached) as Next.
    destruct Attached as (Active & (bytes & Map & _) & _).
    assert (NoWrite : private_timer program b (runtime (at_state run t)) op).
    { destruct (timed_actor op) as [pid|] eqn:Actor.
      - destruct owner as [who|].
        + destruct (Pos.eq_dec who pid) as [->|Other]; [exact (Owner _ _ _ Time Action Actor eq_refl)|].
          apply (Private _ eq_refl). rewrite (holds_iff _ _ _ _ (proj1 (proj2
            (interval_permits _ _ _ _ _ _ _ _ _ Exec Le Initial Prefix Silent)))). congruence.
        + apply (Private _ eq_refl). rewrite (holds_iff _ _ _ _ (proj1 (proj2
            (interval_permits _ _ _ _ _ _ _ _ _ Exec Le Initial Prefix Silent)))). discriminate.
      - destruct op; cbn [timed_actor] in Actor; try discriminate Actor; exact I. }
    pose proof (private_kernel_view _ _ _ _ _ _ _ (root_pid call) Linked (proj2 Step) Active Map NoWrite) as View.
    unfold visible_mapping, uses_shared_view in View. rewrite Active, (proj1 Next) in View.
    split; [exact (eq_trans View Same)|exact Next].
  - rewrite (proj1 Step). now split.
Qed.

Theorem free_interval points program call run start stop b sid conf tasks na nb live i :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> start <= stop ->
  free_pool conf tasks (at_state run start) b sid na nb live i -> client_interval program b run start stop ->
  permit_interval run None start stop -> free_pool conf tasks (at_state run stop) b sid na nb live i.
Proof.
  intros Linked Exec Le (Full & Free & View) Client Quiet.
  destruct (quiet_mapping _ _ _ _ _ _ _ _ _ Linked Exec Le Full Free Client Quiet)
    as (Map & Next); [intros t op pid _ _ _ Eq; discriminate Eq|].
  destruct (interval_permits _ _ _ _ _ _ _ _ _ Exec Le Free Client Quiet) as (Same & Final).
  refine (conj Next (conj Final _)). unfold free_view. now rewrite Map, Same.
Qed.

Theorem critical_round points program call run first last pid b sid conf tasks na nb live i acquire release
    xa xb out index bytes raw next :
  execution program (linux points) call run -> first < last ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  batch_event run first pid sid acquire Committed -> batch_event run last pid sid release Committed ->
  client_interval program b run (S first) last -> permit_interval run (Some pid) (S first) last ->
  mapping (host run last) = backing b bytes -> import_shared (backing b bytes) raw = Some next ->
  queue_view conf tasks b bytes (Input.capacity conf) xa xb out ->
  Mem.load Mint32 next b 788 = Some (TraceRecordProof.vint index) ->
  (forall old base m, mapping (host run first) = backing b old ->
    import_shared (backing b old) base = Some m -> flags_kept m b next) ->
  settlement b next na nb acquire release xa xb ->
  free_pool conf tasks (at_state run (S last)) b sid xa xb out index.
Proof.
  intros Exec Order (Full & Free & View) Begin End Client Quiet Map Import Queue Count Keep Done.
  assert (Acquire : acquire_batch acquire) by (destruct Done; constructor).
  assert (Release : release_batch release) by (destruct Done; constructor).
  destruct (critical_prefix _ _ _ _ _ _ _ _ _ _ Exec Order Full Free Acquire Begin Client Quiet)
    as (_ & Same & Attached & Held).
  destruct (attached_commit _ _ _ _ _ _ _ _ _ Exec Attached End) as (After & Stock).
  destruct (mutex_release_simulates _ _ _ _ _ (proj1 Held) Release Stock) as (Unlocked & Equal).
  split; [exact After|]. split; [split; [exact Unlocked|intros p Eq; discriminate Eq]|].
  eapply release_free_view; [exact View|exact (proj1 Free)|exact Begin|exact End|exact Same|
    exact (eq_trans Equal Map)|exact Import|exact Queue|exact Count|exact Keep|exact Done].
Qed.
