From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ClightControl IpcMutexEntry ProcessCore ProductionConsumerRecord ProductionControl
  ProductionExecution ProductionFairSemop ProductionHeldCall ProductionHeldEvent ProductionHeldRow ProductionMutex
  ProductionParent ProductionPrivateProgress ProductionPrivateSteps ProductionRoleEntry ProductionSemop
  ProductionStartupFrame ProductionTraceAcquire ProductionTraceCall ProductionTraceUnlock ProductionWorkerDispatch
  SysV TraceRecordProof TraceUnlock.
From SemFlow Require ProductionComposition ProductionDiagnostics ProgramLink TraceCall TraceLockedEntry.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero).

(* Both halves of trace_event reload the semaphore identifier. The same
   caller frame survives all retries and is restored at the next call site. *)
Theorem fair_trace_mutex points program call run n eb eo b base rb sid R k unlock c d :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  private_set run pid n sid -> (align_chunk Mint32 | Ptrofs.unsigned eo) ->
  mutex_resources ep b rb sid R -> R base -> is_call_cont k ->
  guarded_path (globalenv program) (TraceCall.semid_load rb sid) c (at_mutex k unlock sid) ->
  control_path (globalenv program) (Returnstate (Vint Int.zero) k) d ->
  at_control pid None ep b (m_dry base) c (at_state run n) ->
  exists j t after, (n < j < t)%nat /\ batch_event run j pid sid (mutex_batch unlock) Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\ R after /\
    at_control pid None ep b (m_dry after) d (at_state run t).
Proof.
  intros pid ep Linked Exec Allowed Healthy Sets Align Mutex Start Caller Enter Leave At.
  destruct (Mutex base Start) as (Live & eb' & eo' & F & Eq & Err & Frame & Own & Restore).
  unfold ep in Eq. injection Eq as <- <-.
  pose proof (root_private_progress points program call run Linked Exec (proj1 Allowed) Healthy) as Progress.
  assert (Guard : refresh_guard b (m_dry base) (TraceCall.semid_load rb sid)).
  { eapply private_frame_guard; [exact (proj1 Frame)|exact Own|]. intros jm H. exact (proj2 (proj2 Frame jm H)). }
  destruct (progress_guarded_path _ _ _ _ _ _ n _ _ _ _ _ _ Progress I Guard Enter At) as (u & U & _ & Head & Lock).
  destruct (fair_mutex _ _ _ _ u eb eo b base k unlock sid F Linked Exec Allowed Healthy
    (private_set_suffix _ _ _ _ _ Sets U Head) Align Live Caller Err (proj1 Frame) Own Lock)
    as (j & v & after & J & Event & Wait & Back & V & Saved & Returned).
  destruct (progress_path _ _ _ _ _ _ v _ _ _ _ _ Progress I Leave Returned) as (t & T & _ & Tail & Done).
  exists j,t,after. split; [lia|]. exact (conj Event (conj (span_join _ _ _ _ _ Head Wait)
    (conj (span_join _ _ _ _ _ Back Tail) (conj (Restore after V Saved) Done)))).
Qed.

Theorem fair_trace_lock points program call run n eb eo b base k rb cfg cell who task token result sid R :
  let pid := root_pid call in let ep := Vptr eb eo in
  let kc := locked_cont k rb (Int.repr (row_code token)) (actor_at cfg cell) who (task_param task) result sid in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  private_set run pid n sid -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> is_pointer_or_null (task_param task) ->
  mutex_resources ep b rb sid R -> R base ->
  at_control pid None ep b (m_dry base) (event_call k rb cfg cell who task token result) (at_state run n) ->
  exists first v locked, (n < first < v)%nat /\ batch_event run first pid sid lock_batch Committed /\
    private_span run pid n first /\ private_span run pid (S first) v /\ R locked /\
    refresh_guard b (m_dry locked) (TraceLockedEntry.shared_load rb b) /\
    at_control pid None ep b (m_dry locked) (held_call kc rb cfg cell who task token result) (at_state run v).
Proof.
  intros pid ep kc Linked Exec Allowed Healthy Sets Align Ptr Mutex Start At.
  set (ev := Int.repr (row_code token)). set (actor := actor_at cfg cell). set (arg := task_param task).
  set (lk := TraceCall.trace_lock_cont k (ptr rb) (Vint ev) actor (Vint who) arg (Vint result) sid).
  destruct (fair_trace_mutex _ _ _ _ n eb eo b base rb sid R lk false _ _ Linked Exec Allowed Healthy Sets Align
    Mutex Start I (TraceCall.trace_event_lock_path program k rb (Vint ev) actor (Vint who) arg (Vint result) sid Linked)
    (TraceCall.trace_lock_route_path program k (ptr rb) ev actor who arg result sid true Linked
      (fun _ => conj I (conj I Ptr))) At) as (first & v & locked & Time & Event & Wait & Back & Saved & Call).
  exists first,v,locked. refine (conj Time (conj Event (conj Wait (conj Back (conj Saved (conj _ Call)))))).
  destruct (Mutex locked Saved) as (_ & eb' & eo' & F & _ & _ & Frame & Own & _).
  eapply private_frame_guard; [exact (proj1 Frame)|exact Own|]. intros jm H. exact (proj1 (proj2 Frame jm H)).
Qed.

Theorem fair_trace_unlock points program call run n eb eo b base k rb ev actor who task code sid R :
  let pid := root_pid call in let ep := Vptr eb eo in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  private_set run pid n sid -> (align_chunk Mint32 | Ptrofs.unsigned eo) -> is_call_cont k ->
  mutex_resources ep b rb sid R -> R base ->
  at_control pid None ep b (m_dry base) (after_trace_record k (ptr rb) ev actor who task code sid) (at_state run n) ->
  exists last t after, (n < last < t)%nat /\ batch_event run last pid sid unlock_batch Committed /\
    private_span run pid n last /\ private_span run pid (S last) t /\ R after /\
    at_control pid None ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros pid ep Linked Exec Allowed Healthy Sets Align Caller Mutex Start At.
  set (regs := trace_unlock_temps (trace_success_temps (ptr rb) ev actor who task code sid) sid).
  exact (fair_trace_mutex _ _ _ _ n eb eo b base rb sid R (trace_unlock_cont k regs) true _ _
    Linked Exec Allowed Healthy Sets Align Mutex Start I (trace_success_path _ k rb ev actor who task code sid Linked)
    (ProductionTraceUnlock.return_path _ k regs Int.zero Caller) At).
Qed.
