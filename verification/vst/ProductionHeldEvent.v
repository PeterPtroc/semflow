From SemFlow Require Import ProductionRowReceipt ProductionFiled.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProductionApply ProductionHeldProgress ProductionPrivateProgress
  ProcessCore ProcessMutex ProductionConsumerRecord ProductionControl ProductionCritical
  ProductionExecution ProductionHeldCall ProductionHeldEntry ProductionHeldMutex ProductionHeldRow ProductionMutex ProductionMutexInterval
  ProductionParent ProductionPrivateSteps ProductionRoleEntry ProductionRound ProductionSemop ProductionStartupFrame
  ProductionTraceAcquire ProductionTraceCall ProductionTraceReserve ProductionTraceUnlock ProductionWorkerBound
  ProductionWorkerDispatch SysV TraceRecordProof.
From SemFlow Require Input MainReapReport ProductionComposition ProductionDiagnostics ProgramLink TraceCall TraceLockedEntry.

#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero).

(* Two reversible views of the same caller resources. The errno cell is
   needed on both sides of trace_locked, including interrupted waits. *)
Definition mutex_resources ep b rb sid (R : juicy_mem -> Prop) := forall jm, R jm ->
  Mem.valid_block (m_dry jm) b /\ exists eb eo F, let P := (errno_bytes eb eo * F)%logic in
    ep = Vptr eb eo /\ eb <> b /\ trace_frame b rb sid P /\ (P * TT)%logic (m_phi jm) /\
    forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) -> R after.

Definition event_fields b cfg cell a task (R : juicy_mem -> Prop) := forall jm, R jm ->
  exists F, let P := consumer_fields cfg cell a task F in
    private_to b P /\ (P * TT)%logic (m_phi jm) /\
    forall after, Mem.valid_block (m_dry after) b -> (P * TT)%logic (m_phi after) -> R after.

Definition saved_role ep b rb cfg actors tasks slot sid jm :=
  role_snapshot ep b rb cfg actors tasks slot jm /\ TraceCall.semid_load rb sid (m_dry jm).

Lemma role_mutex_resources ep b rb cfg actors tasks slot sid produces : role_slot b produces slot ->
  mutex_resources ep b rb sid (saved_role ep b rb cfg actors tasks slot sid).
Proof.
  intros Kind jm (Snap & Read). split; [exact (proj1 Snap)|].
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ _ Snap Kind) as (eb & eo & saved & F & Eq & Err & Frame & Own & Back).
  assert (saved = sid) as -> by (pose proof (proj2 (proj2 Frame jm Own)); unfold TraceCall.semid_load in *; congruence).
  exists eb,eo,F. refine (conj Eq (conj Err (conj Frame (conj Own _)))).
  intros after Live Kept. exact (conj (Back after Live Kept) (proj2 (proj2 Frame after Kept))).
Qed.

Definition event_call k rb cfg cell who task token result := Callstate (Ctypes.Internal MainReapReport.log_fn)
  [ptr rb; vint (row_code token); actor_at cfg cell; Vint who; task_param task; Vint result] k.

(* The lock is located before the caller supplies the current queue and
   outstanding charge. This rule also covers non-worker trace_event calls. *)
Theorem deadline_trace_event points program call run conf records tasks b sid pid parent ep n target base k rb cfg cell a
    who task token result R :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n <= target)%nat -> private_deadline run pid target ->
  is_call_cont k -> public_task_id tasks task -> is_pointer_or_null (task_param task) ->
  mutex_resources ep b rb sid R -> event_fields b cfg cell a task R -> R base ->
  at_control pid parent ep b (m_dry base) (event_call k rb cfg cell who task token result) (at_state run n) ->
  exists first, (n < first <= target)%nat /\ private_span run pid n first /\ batch_event run first pid sid lock_batch Committed /\
  forall stop, (first < stop)%nat -> private_deadline run pid stop ->
  forall na nb live i used pending, free_pool conf tasks (at_state run first) b sid na nb live i ->
    reserve conf records i used (token :: pending) -> client_interval program b run (S first) stop ->
    exists event recorded last, (first < event < last)%nat /\ (last <= stop)%nat /\
      (held_slot program run event pid b cfg cell a tasks i recorded task who token result na nb /\
       filing run pid b conf tasks first last event 0 1) /\
      batch_event run last pid sid unlock_batch Committed /\
      section run pid b sid conf tasks first last na nb live i na nb live (i+1) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+1) /\
      reserve conf records (i+1) (token :: used) pending /\ after_commit run pid last (fun t => exists after, R after /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
Proof.
  intros Linked Exec Healthy Valid Time Early Caller Text Ptr Mutex Fields Start At.
  destruct (Mutex base Start) as (Live & eb & eo & P & -> & Err & Frame & Own & Restore).
  set (ev := Int.repr (row_code token)). set (actor := actor_at cfg cell). set (arg := task_param task).
  assert (Guard : refresh_guard b (m_dry base) (TraceCall.semid_load rb sid)).
  { eapply private_frame_guard; [exact (proj1 Frame)|exact Own|]. intros jm H. exact (proj2 (proj2 Frame jm H)). }
  destruct (deadline_private_guarded_path _ _ _ _ n target _ _ _ _ _ _ _ _ Linked Exec Healthy Time Early Guard
    (TraceCall.trace_event_lock_path program k rb (Vint ev) actor (Vint who) arg (Vint result) sid Linked) At)
    as (l & L & Before & Lock).
  set (lk := TraceCall.trace_lock_cont k (ptr rb) (Vint ev) actor (Vint who) arg (Vint result) sid).
  destruct (deadline_mutex _ _ _ _ l target pid parent eb eo b base lk false sid P Linked Exec Healthy ltac:(lia)
    Early Live I Err (proj1 Frame) Own Lock) as (first & J & Event & Wait & Resume).
  exists first. split; [lia|]. split; [exact (span_join _ _ _ _ _ Before Wait)|]. split; [exact Event|].
  intros stop Later End na nb live i used pending Free Credits Client.
  destruct (Resume stop Later End) as (r & T & Back & locked & V & Updated & Return).
  pose proof (TraceCall.trace_lock_route_path program k (ptr rb) ev actor who arg result sid true Linked
    (fun _ => conj I (conj I Ptr))) as Route.
  destruct (progress_path _ _ _ _ _ _ r _ _ _ _ _ (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy End)
    (proj2 T) Route Return)
    as (v & B & CutV & Path & Call).
  destruct (held_log_begin points program call run conf tasks b sid pid first v na nb live i Linked Exec Free Event
    ltac:(lia) ltac:(intros z e H; apply Client; lia) (span_join _ _ _ _ _ Back Path)) as (Quiet & Pre & Stage).
  assert (Readable : refresh_guard b (m_dry locked) (TraceLockedEntry.shared_load rb b)).
  { eapply private_frame_guard; [exact (proj1 Frame)|exact Updated|]. intros jm H. exact (proj1 (proj2 Frame jm H)). }
  destruct (Fields locked (Restore locked V Updated)) as (F & Private & Inputs & Saved).
  set (kc := locked_cont k rb ev actor who arg result sid).
  destruct (progress_held_trace_locked points program call run conf records tasks b sid pid parent _ first v (fun t => (t <= stop)%nat) na nb live i
    lock_batch unlock_batch na nb live i locked kc rb cfg cell a who task token result F used pending Linked Exec Healthy
    Valid Credits Text Free AcquireLock Event ltac:(lia) CutV (or_introl (ex_intro _ stop (conj eq_refl End)))
    (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage Private Inputs Readable I Call)
    as (read & event & u & recorded & Times & Limit & CutU & _ & _ & Row & Held & (Slot & Flow) & Paid & New & Fresh & Kept & Logged).
  destruct (Mutex recorded (Saved recorded Fresh Kept)) as (_ & eb' & eo' & Q & Eq & Err' & Frame' & Own' & Restore').
  injection Eq as <- <-.
  destruct (deadline_trace_unlock _ _ _ _ u stop pid parent eb eo b recorded k rb (Vint ev) actor (Vint who) arg
    (Vint result) sid Q Linked Exec Healthy CutU End Fresh Caller Err' Frame' Own' Logged)
    as (last & Unlock & Release & Span & Continue).
  destruct (held_log_end points program call run conf tasks b sid pid first u last na nb live i lock_batch unlock_batch
    na nb live (i+1) Linked Exec Free AcquireLock Event ltac:(lia) ltac:(lia) ltac:(intros z e H; apply Client; lia)
    Held New Span Release) as (Section & Pool & Post).
  exists event,recorded,last. split; [lia|]. split; [lia|].
  refine (conj (conj Slot (file_first _ _ _ _ _ _ _ _ 1 _ _ _ _ _ _ _ _ Free Section Pool (receipt_move _ _ _ _ _ _ (proj1 Flow) Post))) (conj Release (conj Section (conj _ (conj Pool (conj Paid _)))))).
  - eapply transfer_frame with (t:=v) (u:=u); [exact Linked|exact Exec|lia|lia|exact Pre|exact Row|exact Post].
  - intros limit Later' Done. destruct (Continue limit Later' Done) as (t & Bound & Tail & after & V' & Res & Returned).
    exists t. split; [exact Bound|]. split; [exact Tail|]. exists after. exact (conj (Restore' after V' Res) Returned).
Qed.

Theorem held_trace_event points program call run conf records tasks b sid pid parent ep n stop base k rb cfg cell a
    who task token result R :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> (n <= stop)%nat -> ~ running_at pid (at_state run stop) ->
  is_call_cont k -> public_task_id tasks task -> is_pointer_or_null (task_param task) ->
  mutex_resources ep b rb sid R -> event_fields b cfg cell a task R -> R base ->
  at_control pid parent ep b (m_dry base) (event_call k rb cfg cell who task token result) (at_state run n) ->
  exists first, (n < first < stop)%nat /\ private_span run pid n first /\ batch_event run first pid sid lock_batch Committed /\
  forall na nb live i used pending, free_pool conf tasks (at_state run first) b sid na nb live i ->
    reserve conf records i used (token :: pending) -> client_interval program b run (S first) stop ->
    exists event recorded last t after, (first < event < last)%nat /\ (last < t < stop)%nat /\
      (held_slot program run event pid b cfg cell a tasks i recorded task who token result na nb /\
       filing run pid b conf tasks first last event 0 1) /\
      batch_event run last pid sid unlock_batch Committed /\
      section run pid b sid conf tasks first last na nb live i na nb live (i+1) /\
      public_transfer program b cfg tasks run first (S last) /\
      free_pool conf tasks (at_state run (S last)) b sid na nb live (i+1) /\
      reserve conf records (i+1) (token :: used) pending /\ private_span run pid (S last) t /\ R after /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros Linked Exec Healthy Valid Time End Caller Text Ptr Mutex Fields Start At.
  destruct (deadline_trace_event points program call run conf records tasks b sid pid parent ep n stop base k rb cfg cell a
    who task token result R Linked Exec Healthy Valid Time (or_introl End) Caller Text Ptr Mutex Fields Start At)
    as (first & J & Left & Event & Held).
  assert (first <> stop) by (intro Eq; subst first; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Event)]).
  exists first. split; [lia|]. split; [exact Left|]. split; [exact Event|].
  intros na nb live i used pending Free Credits Client.
  destruct (Held stop ltac:(lia) (or_introl End) na nb live i used pending Free Credits Client)
    as (event & recorded & last & Times & Limit & Slot & Release & Section & Transfer & Pool & Paid & Resume).
  assert (last <> stop) by (intro Eq; subst last; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Release)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (t & T & Right & after & Res & Next).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact Next).
  exists event,recorded,last,t,after. split; [exact Times|]. split; [lia|].
  exact (conj Slot (conj Release (conj Section (conj Transfer (conj Pool (conj Paid (conj Right (conj Res Next)))))))).
Qed.
