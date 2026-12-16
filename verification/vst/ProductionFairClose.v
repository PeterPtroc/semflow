From Coq Require Import Lia List PArith ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memdata Memory Values.
From SemFlow Require Import IpcPublishEntry MainCloseEntry MainClosePublishCall ProcessCore ProcessMutex
  ProductionCloseBody ProductionCloseImage ProductionCollectBack ProductionCollectCounts ProductionCollectDispatch
  ProductionCollectLoop ProductionCollectResume ProductionCommitSpan ProductionControl ProductionCritical ProductionExecution
  ProductionFairEvent ProductionFairReport ProductionFairSemop ProductionHeldEntry ProductionHeldMutex ProductionHeldProgress
  ProductionHeldRead ProductionQueuePool ProductionLockedView ProductionMutexInterval ProductionParent ProductionParentFrame ProductionParentHistory
  ProductionParentOwners ProductionParentTrace ProductionPermitInterval ProductionPrivateProgress ProductionPrivateSteps
  ProductionPublish ProductionReapReport ProductionReapSlots ProductionReportFrame ProductionRound ProductionSectionWrites
  ProductionSemop ProductionTimedFrame ProductionTraceAcquire SysV.
From SemFlow Require ConfigActors ConfigTask Input ProcessProjectionLifecycle ProductionComposition ProductionDiagnostics
  ProgramLink SharedInit SharedProjection TraceRecordProof.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation backing b bytes := (Some (shared_view b bytes)).

Section Close.
Context (program : Clight.program) (call : Invocation) (run : ConcreteRun) (c : Collector) (sid : int)
  (conf : Input.Configuration) (records : list Input.InputRecord) (tasks : list ConfigTask.TaskEntry)
  (ids : list positive) (actors : list ConfigActors.ActorCell).
Let pid := root_pid call.
Let b := shared_addr c.
Let cfg := config_addr c.
Let rb := run_addr c.
Let ep := collector_errno c.
Let payload := live_payload c sid conf actors tasks.

(* Refresh at the actual locked control, then carry the scalar edit across
   the scheduled steps of all processes, up to the publish call. *)
Lemma held_close_edit points slots te bit first n base na nb live i :
  let R := saved_collector c slots (payload slots) in let count := permits_for conf bit in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> private_to b (payload slots) -> 1 <= count <= 8 ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> batch_event run first pid sid lock_batch Committed ->
  (first < n)%nat -> private_span run pid (S first) n -> while_held program b run pid first -> R base ->
  collector_at call run c base (locked_at c te sid bit) n ->
  exists u after, (n < u)%nat /\ local_interval run pid n u /\ permit_interval run (Some pid) (S first) u /\
    staged run b conf tasks first u na nb live i lock_batch (publish_batch (lane bit) count) na nb live i /\
    public_transfer program b cfg tasks run first u /\ R after /\
    collector_at call run c after (publish_begin (publish_k c te sid conf bit) sid (lane bit) count) u.
Proof.
  intros R count Linked Exec Allowed Healthy Private Outside Bounds Free Lock Time Back Client Saved Site.
  assert (Before : permit_interval run (Some pid) (S first) n).
  { eapply private_permits; [|exact Back]. intros j p op B; lia. }
  destruct (held_log_begin points program call run conf tasks b sid pid first n na nb live i Linked Exec Free Lock
    Time (Client n Time Before (parent_private _ _ _ _ Back)) Back) as (Quiet & Pre & _).
  destruct (critical_prefix _ _ _ _ first n _ _ _ _ Exec Time (proj1 Free) (proj1 (proj2 Free)) AcquireLock Lock
    (Client n Time Quiet (parent_private _ _ _ _ Back)) Quiet) as (_ & _ & Attached & Held).
  assert (Clients : held_clients program b run pid first n (fun _ => True)).
  { intros u Later _ Local. apply Client; [lia|exact (extend_permits _ _ _ _ _ Quiet Local)|
      exact (ProductionParentFrame.parent_join _ _ _ _ _ (parent_private _ _ _ _ Back) (parent_local _ _ _ _ Local))]. }
  pose proof (held_guarded_view _ _ _ _ _ _ _ _ _ _ Linked Exec Time Attached Held Clients) as Stable.
  pose proof Site as At. destruct At as (old & bytes & archived & Found & Idle & Visible & Len & Original).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Len Original) as (fresh & Import & Refresh).
  destruct (proj1 (proj2 Attached)) as (bs & Map & Size).
  pose proof (visible_backing _ _ _ _ Visible) as M. fold b in M, Visible, Import.
  assert (bs = bytes) as -> by congruence.
  assert (Fit : 786 <= Z.of_nat (length bytes)) by (rewrite Size; vm_compute; discriminate).
  destruct (close_body program c slots sid conf actors tasks te bit base bytes fresh Linked Private Outside Saved Import Fit)
    as (next & after & Length & Store & Direct & Kept & Steps).
  destruct (progress_locked_call points program call run n (fun _ => True) pid None ep b (m_dry base)
    (locked_at c te sid bit) bytes fresh (publish_begin (publish_k c te sid conf bit) sid (lane bit) count (m_dry after),
      backing b next) Linked Exec Healthy I (or_intror (conj eq_refl (conj eq_refl (proj1 Allowed)))) Stable Site
      Visible Import ltac:(intro; now split) ltac:(intros m Eq; discriminate Eq) Steps)
    as (u & Later & _ & Local & Here & Ready & Seen).
  pose proof (visible_backing _ _ _ _ Seen) as Post.
  exists u,after. refine (conj Later (conj Local (conj (extend_permits _ _ _ _ _ Quiet Local) (conj _ (conj _ (conj Kept _)))))).
  - eapply staged_close; [lia|exact (eq_trans (eq_sym Pre) M)|exact Import| |exact Post|exact Direct].
    destruct bit; exact Store.
  - eapply transfer_frame with (t:=n) (u:=u); [exact Linked|exact Exec|lia|lia|exact Pre| |reflexivity].
    eapply transfer_scalar; [exact Linked|exact Exec|lia|exact Site|intro; reflexivity|exact Visible|exact Import|
      exact Store| | |exact Post|exact Length|exact Direct]; cbn [size_chunk]; unfold TraceRecordProof.kind_code; destruct bit; lia.
  - exists next,next,(m_dry after). exact (conj Here (conj Ready (conj Seen (conj eq_refl
      (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Direct))))).
Qed.

Theorem fair_held_close points slots te bit first n base na nb live i :
  let R := saved_collector c slots (payload slots) in let count := permits_for conf bit in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  collector_private c -> private_to b (payload slots) -> 1 <= count <= 8 ->
  batch_event run first pid sid lock_batch Committed -> (first < n)%nat -> private_span run pid (S first) n ->
  while_held program b run pid first -> R base -> collector_at call run c base (locked_at c te sid bit) n ->
  free_pool conf tasks (at_state run first) b sid na nb live i ->
  exists last t final, (n < last < t)%nat /\ batch_event run last pid sid (publish_batch (lane bit) count) Committed /\
    permit_interval run (Some pid) (S first) last /\ section run pid b sid conf tasks first last na nb live i na nb live i /\
    public_transfer program b cfg tasks run first (S last) /\ private_span run pid (S last) t /\
    parent_actions run pid (S first) t /\ R final /\ collector_at call run c final (close_return c (close_regs te bit)) t.
Proof.
  intros R count Linked Exec Allowed Healthy Private Outside Bounds Lock Time Back Client Start Site Free.
  destruct (held_close_edit points slots te bit first n base na nb live i Linked Exec Allowed Healthy Private Outside Bounds
    Free Lock Time Back Client Start Site) as (u & after & Later & Local & Held & Stage & Transfer & Saved & At).
  pose proof (ProductionParentFrame.parent_join _ _ _ _ _ (parent_private _ _ _ _ Back) (parent_local _ _ _ _ Local)) as PrefixActions.
  pose proof (held_private_set _ _ _ _ first u _ _ _ _ _ _ _ _ _ _ Exec Free AcquireLock Lock ltac:(lia) Client Held PrefixActions) as Sets.
  pose proof (proj2 (proj2 (proj2 (proj2 Private)))) as Align.
  destruct (collector_mutex_resources c slots sid conf actors tasks (live_counts actors slots) Private Outside after Saved)
    as (Live & eb & eo & F & Eq & Err & Frame & Own & Restore).
  unfold collector_errno in Eq. injection Eq as <- <-.
  destruct (progress_publish points program call run u (fun _ => True) pid None (errno_addr c) (errno_offset c) b after
    (publish_k c te sid conf bit) sid (lane bit) count F Linked Exec Healthy I
    (or_intror (conj eq_refl (conj eq_refl (conj eq_refl (conj Allowed (conj Sets Align)))))) Live I Err (proj1 Frame)
    Bounds Own At) as (last & v & written & Times & _ & Release & Span & Tail & V & Kept & Return).
  destruct (progress_path _ _ _ _ _ _ v _ _ _ _ _ (root_private_progress points program call run Linked Exec
    (proj1 Allowed) Healthy) I (close_publish_result_path (globalenv program) (close_k c te bit) (ptr rb) (ptr cfg)
      bit sid b count Int.zero) Return) as (t & End & _ & Final & Done).
  pose proof (private_permits _ _ _ _ _ Held Span) as Silent.
  destruct (held_log_end points program call run conf tasks b sid pid first u last na nb live i lock_batch
    (publish_batch (lane bit) count) na nb live i Linked Exec Free AcquireLock Lock ltac:(lia) ltac:(lia)
    (Client last ltac:(lia) Silent
      (ProductionParentFrame.parent_join _ _ _ _ _ PrefixActions (parent_private _ _ _ _ Span))) Held Stage Span Release) as (Section & Pool & Post).
  exists last,t,written. split; [lia|].
  refine (conj Release (conj Silent (conj Section (conj _ (conj (span_join _ _ _ _ _ Tail Final)
    (conj _ (conj (Restore written V Kept) Done))))))).
  - eapply transfer_frame with (t:=first) (u:=u); [exact Linked|exact Exec|lia|lia|reflexivity|exact Transfer|exact Post].
  - eapply ProductionParentFrame.parent_join; [apply parent_private; exact Back|].
    eapply ProductionParentFrame.parent_join; [apply parent_local; exact Local|].
    eapply ProductionParentFrame.parent_join; [apply parent_private; exact Span|].
    eapply ProductionParentFrame.parent_join; [eapply parent_batch; exact Release|].
    apply parent_private. exact (span_join _ _ _ _ _ Tail Final).
Qed.

Definition close_admission (inv : loop_guard) := forall slots bit te jm t,
  inv slots t ->
  tracks_forks ids slots -> live_count actors slots bit = 0 ->
  back_site call run c slots (payload slots) te jm (close_at c te bit) t ->
  parent_admission program call run c sid conf tasks t (fun _ => True).

Definition closed_chain bit t u :=
  parent_chain program run pid b cfg sid conf records tasks t u [] /\
  parent_actions run pid t u /\ exists first last, (t < first < last)%nat /\ (last < u)%nat /\ batch_event run first pid sid lock_batch Committed /\
    permit_interval run (Some pid) (S first) last /\
    batch_event run last pid sid (publish_batch (lane bit) (permits_for conf bit)) Committed /\
    private_span run pid t first /\ private_span run pid (S last) u.

Theorem fair_close_contract points inv :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> collector_private c -> close_admission inv ->
  close_call_contract call run c ids actors payload closed_chain inv.
Proof.
  intros Linked Exec Allowed Healthy Valid Private Admit slots bit te jm t Prior Tracked Empty Site.
  destruct (Admit slots bit te jm t Prior Tracked Empty Site) as (Attached & Sets & Enter).
  destruct Site as (Ledger & Regs & Outside & Own & At).
  assert (Range : 1 <= permits_for conf bit <= 8).
  { destruct (Input.valid_input_bounds _ _ _ Valid) as (_ & _ & _ & Ca & Cb & _). destruct bit; [exact Cb|exact Ca]. }
  set (R := saved_collector c slots (payload slots)).
  assert (Start : R jm) by (split; [eapply attached_control_valid; [exact Attached|exact At]|exact Own]).
  pose proof (collector_mutex_resources c slots sid conf actors tasks (live_counts actors slots) Private Outside) as Mutex.
  destruct (fair_trace_mutex points program call run t (errno_addr c) (errno_offset c) b jm rb sid R
    (close_lock_cont (close_k c te bit) (ptr rb) (ptr cfg) bit sid) false _ _ Linked Exec Allowed Healthy Sets
    (proj2 (proj2 (proj2 (proj2 Private)))) Mutex Start I (close_lock_path program (close_k c te bit) rb (ptr cfg)
      bit sid Linked) (close_lock_result_path (globalenv program) (close_k c te bit) (ptr rb) (ptr cfg) bit sid true) At)
    as (first & n & base & Times & Lock & Wait & Back & Saved & Locked).
  destruct (Enter first ltac:(lia) Wait Lock) as (Clients & na & nb & live & i & Free & _).
  assert (Replay := fun x y q j => fair_held_close points slots te bit first n base x y q j Linked Exec Allowed
    Healthy Private Outside Range Lock (proj2 Times) Back Clients Saved Locked).
  destruct (Replay na nb live i Free)
    as (last & u & after & Bounds & Release & Quiet & _ & _ & Tail & Actions & Kept & Returned).
  assert (All : parent_actions run pid t u).
  { eapply ProductionParentFrame.parent_join; [apply parent_private; exact Wait|].
    eapply ProductionParentFrame.parent_join; [eapply parent_batch; exact Lock|exact Actions]. }
  exists u,after. split; [lia|]. split.
  - split; [|split; [exact All|]; exists first,last; split; [lia|]; split; [lia|exact (conj Lock (conj Quiet (conj Release (conj Wait Tail))))]].
    eapply parent_surround with (first:=first) (last:=last); [lia|exact Wait|lia|exact Tail|].
    eapply parent_close; [lia|exact Lock|exact Quiet|exact Release|]. intros x y q j Pool.
    destruct (Replay x y q j Pool) as (other & v & final & Limit & Unlock & Held & Section & Transfer & _).
    pose proof (release_time_unique run pid first last other sid _ _ ltac:(lia) Quiet Release ltac:(lia) Held Unlock) as Eq.
    subst other. exact (conj Section Transfer).
  - split; [|split; [|exact (conj Outside (conj (proj2 Kept) Returned))]].
    + eapply ledger_parent_actions with (n:=t); [exact Exec|lia|exact All|exact Ledger].
    + unfold back_regs, collector_registers, close_regs. rewrite !PTree.gso by discriminate. exact Regs.
Qed.

Lemma fair_parent_calls : parent_calls program call run c sid conf records tasks actors
  (reported_chain program call run c sid conf records tasks actors) closed_chain.
Proof. split; [intros i child t u _ H|intros bit r w H]; exact (proj1 H). Qed.
End Close.
