From SemFlow Require Import ProductionRowReceipt.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessMutex ProductionConsumerRecord ProductionControl
  ProductionCritical ProductionExecution ProductionHeldProgress ProductionHeldEntry ProductionHeldRead ProductionHeldRow ProductionLockedView ProductionMutexInterval
  ProductionParent ProductionPermitInterval ProductionQueuePool ProductionSectionWrites ProductionSemop
  ProductionTraceAcquire ProductionTraceReserve ProductionWorkerBound ProductionWorkerDispatch SysV TraceRecordProof.
From SemFlow Require Input ProcessLinuxFile ProcessProjectionLifecycle ProductionComposition ProductionDiagnostics
  ProgramLink SharedProjection TraceCall TraceLockedEntry.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).

(* Pure caller paths under a held lock can consume their private guard
   on the refreshed view, keeping the very same staged shared image. *)
Theorem progress_held_path points program call run conf tasks b sid pid parent ep first n (cut : nat -> Prop) na nb live i acquire release
    xa xb out index base c d G :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n)%nat -> cut n -> view_progress program (linux points) call run pid cut ->
  held_clients program b run pid first n cut -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  refresh_guard b base G -> guarded_path (globalenv program) G c d -> memory_parametric c ->
  (forall m m', c m <> d m') -> at_control pid parent ep b base c (at_state run n) ->
  exists u, (n < u)%nat /\ cut u /\ local_interval run pid n u /\ permit_interval run (Some pid) (S first) u /\
    staged run b conf tasks first u na nb live i acquire release xa xb out index /\
    mapping (host_of (at_state run u)) = mapping (host_of (at_state run n)) /\
    at_control pid parent ep b base d (at_state run u).
Proof.
  intros Linked Exec Healthy Free Acq Begin From Time Progress Clients Quiet Stage Guard Path Param Diff At.
  destruct (critical_prefix _ _ _ _ first n _ _ _ _ Exec From (proj1 Free) (proj1 (proj2 Free)) Acq Begin)
    as (_ & _ & Attached & Held); [exact (held_clients_here _ _ _ _ _ _ _ Clients Time)|exact Quiet|].
  pose proof (held_guarded_view _ _ _ _ _ _ _ _ _ _ Linked Exec From Attached Held Clients) as Stable.
  destruct At as (old & bytes & archived & Found & Idle & Visible & Len & Original).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Len Original) as (fresh & Import & Refresh).
  pose proof (unchanged_view_path _ _ _ (Some (shared_view b bytes))
    (guarded_path_at _ _ _ _ fresh Path (Guard _ _ Import))
    ltac:(rewrite (proj1 (Param fresh)); exact (ProcessProjectionLifecycle.synced_import_idempotent _ _ _ Import))) as Steps.
  destruct (progress_locked_call _ _ _ _ n cut pid parent ep b base c bytes fresh (d fresh, Some (shared_view b bytes))
    Linked Exec Healthy Time Progress Stable (ex_intro _ old (ex_intro _ bytes (ex_intro _ archived
      (conj Found (conj Idle (conj Visible (conj Len Original))))))) Visible Import Param (fun m => Diff m fresh) Steps)
    as (u & Bounds & Limit & Local & Here & Ready & Map).
  pose proof (eq_trans (visible_backing _ _ _ _ Map) (eq_sym (visible_backing _ _ _ _ Visible))) as Same.
  exists u. split; [exact Bounds|]. refine (conj Limit (conj Local (conj (extend_permits _ _ _ _ _ Quiet Local) (conj _ (conj Same _))))).
  - eapply staged_move; [exact Stage|exact Same].
  - exists bytes,bytes,fresh. exact (conj Here (conj Ready (conj Map (conj eq_refl Import)))).
Qed.

Theorem held_path points program call run conf tasks b sid pid parent ep first n stop na nb live i acquire release
    xa xb out index base c d G :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n <= stop)%nat -> ~ running_at pid (at_state run stop) ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  refresh_guard b base G -> guarded_path (globalenv program) G c d -> memory_parametric c ->
  (forall m m', c m <> d m') -> at_control pid parent ep b base c (at_state run n) ->
  exists u, (n < u < stop)%nat /\ local_interval run pid n u /\ permit_interval run (Some pid) (S first) u /\
    staged run b conf tasks first u na nb live i acquire release xa xb out index /\
    mapping (host_of (at_state run u)) = mapping (host_of (at_state run n)) /\
    at_control pid parent ep b base d (at_state run u).
Proof.
  intros Linked Exec Healthy Free Acq Begin Time End Client Quiet Stage Guard Path Param Diff At.
  destruct (progress_held_path points program call run conf tasks b sid pid parent ep first n
    (fun z => (z <= stop)%nat) na nb live i acquire release xa xb out index base c d G
    Linked Exec Healthy Free Acq Begin (proj1 Time) (proj2 Time) (or_introl (ex_intro _ stop (conj eq_refl (or_introl End))))
    (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage Guard Path Param Diff At) as (u & U & Limit & Rest).
  assert (u <> stop).
  { intro Done. subst u. destruct Rest as (_ & _ & _ & _ & Here). apply End. eapply control_running; exact Here. }
  exists u. split; [lia|exact Rest].
Qed.

Definition held_call k rb cfg cell who task token result := Callstate (Ctypes.Internal TraceCall.trace_locked_fn)
  [ptr rb; vint (row_code token); actor_at cfg cell; Vint who; task_param task; Vint result] k.

Theorem progress_held_trace_locked points program call run conf records tasks b sid pid parent ep first n (cut : nat -> Prop) na nb live i acquire release
    xa xb out index base k rb cfg cell a who task token result F used pending :
  let P := consumer_fields cfg cell a task F in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> reserve conf records index used (token :: pending) ->
  public_task_id tasks task -> free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n)%nat -> cut n -> view_progress program (linux points) call run pid cut ->
  held_clients program b run pid first n cut -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  private_to b P -> (P * TT)%logic (m_phi base) -> refresh_guard b (m_dry base) (TraceLockedEntry.shared_load rb b) ->
  is_call_cont k -> at_control pid parent ep b (m_dry base) (held_call k rb cfg cell who task token result) (at_state run n) ->
  exists read event u final, (n < read < event)%nat /\ (event < u)%nat /\ cut u /\
    count_read run read pid b (m_dry base) index /\ local_interval run pid n u /\ public_transfer program b cfg tasks run n u /\
    permit_interval run (Some pid) (S first) u /\
    (held_slot program run event pid b cfg cell a tasks index final task who token result xa xb /\
     row_progress run b n event u index) /\
    reserve conf records (index+1) (token :: used) pending /\
    staged run b conf tasks first u na nb live i acquire release xa xb out (index+1) /\
    Mem.valid_block (m_dry final) b /\ (P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) k) (at_state run u).
Proof.
  intros P Linked Exec Healthy Valid Credits Text Free Acq Begin From Time Progress Clients Quiet Stage Private Own Load Caller At.
  pose proof (TraceLockedEntry.trace_locked_acquire_path program k rb (vint (row_code token)) (actor_at cfg cell)
    (Vint who) (task_param task) (Vint result) b Linked) as Path.
  destruct (progress_held_path points program call run conf tasks b sid pid parent ep first n cut na nb live i acquire release
    xa xb out index _ _ _ _ Linked Exec Healthy Free Acq Begin From Time Progress Clients Quiet Stage Load Path
    ltac:(intro; now split) ltac:(intros m m' E; discriminate E) At) as (v & V & Limit & Head & Held & Current & Same & Acquire).
  destruct (progress_held_row points program call run conf records tasks b sid pid parent ep first v cut na nb live i acquire release
    xa xb out index base k rb cfg cell a who task token result F used pending Linked Exec Healthy Valid Credits Text Free Acq Begin
    ltac:(lia) Limit Progress (held_clients_suffix _ _ _ _ _ _ v _ Clients ltac:(lia) Head) Held Current Private Own Acquire)
    as (read & t & event & u & final & R & E & U & Read & Tail & Transfer & Permit & (Slot & Change) & Post).
  assert (Call : call_cont k = k) by (destruct k; try contradiction; reflexivity). rewrite Call in Post.
  exists read,event,u,final. split; [lia|]. split; [lia|]. split; [exact U|]. refine (conj Read (conj _ (conj _ (conj Permit (conj (conj Slot (progress_before _ _ _ _ _ _ _ Change Same)) Post))))).
  - intros j e Range. destruct (lt_dec j v); [apply Head; lia|apply Tail; lia].
  - eapply transfer_join with (u:=v); [lia| |exact Transfer]. eapply transfer_same; [exact Linked|exact Exec|lia|exact Same].
Qed.

Theorem held_trace_locked points program call run conf records tasks b sid pid parent ep first n stop na nb live i acquire release
    xa xb out index base k rb cfg cell a who task token result F used pending :
  let P := consumer_fields cfg cell a task F in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> reserve conf records index used (token :: pending) ->
  public_task_id tasks task -> free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n <= stop)%nat -> ~ running_at pid (at_state run stop) ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  private_to b P -> (P * TT)%logic (m_phi base) -> refresh_guard b (m_dry base) (TraceLockedEntry.shared_load rb b) ->
  is_call_cont k -> at_control pid parent ep b (m_dry base) (held_call k rb cfg cell who task token result) (at_state run n) ->
  exists read event u final, (n < read < event)%nat /\ (event < u < stop)%nat /\
    count_read run read pid b (m_dry base) index /\ local_interval run pid n u /\ public_transfer program b cfg tasks run n u /\
    permit_interval run (Some pid) (S first) u /\
    (held_slot program run event pid b cfg cell a tasks index final task who token result xa xb /\
     row_progress run b n event u index) /\
    reserve conf records (index+1) (token :: used) pending /\
    staged run b conf tasks first u na nb live i acquire release xa xb out (index+1) /\
    Mem.valid_block (m_dry final) b /\ (P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) k) (at_state run u).
Proof.
  intros P Linked Exec Healthy Valid Credits Text Free Acq Begin Time End Client Quiet Stage Private Own Load Caller At.
  destruct (progress_held_trace_locked points program call run conf records tasks b sid pid parent ep first n
    (fun z => (z <= stop)%nat) na nb live i acquire release xa xb out index base k rb cfg cell a who task token result F used pending
    Linked Exec Healthy Valid Credits Text Free Acq Begin (proj1 Time) (proj2 Time)
    (or_introl (ex_intro _ stop (conj eq_refl (or_introl End)))) (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage Private Own Load Caller At)
    as (read & event & u & final & J & T & U & Rest).
  assert (u <> stop).
  { intro Done. subst u. destruct Rest as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Here). apply End. eapply control_running; exact Here. }
  exists read,event,u,final. split; [exact J|]. split; [lia|exact Rest].
Qed.
