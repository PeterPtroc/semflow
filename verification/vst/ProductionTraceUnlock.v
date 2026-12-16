From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProductionApply ProductionPrivateProgress ClightControl ProcessCore ProductionControl ProductionExecution ProductionMutex
  ProductionMutexEntry ProductionParent ProductionPrivateSteps ProductionRoleEntry ProductionSemop ProductionStartupFrame ProductionTraceCall
  ProductionWorkerBound SysV TraceClight TraceUnlock.
From SemFlow Require ClightLocal IpcMutexEntry ProductionComposition ProductionDiagnostics ProgramLink TraceCall TraceRecordProof.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr x := (Vptr x Ptrofs.zero) (only parsing).
Local Notation vint := TraceRecordProof.vint.

(* trace_event reloads the semaphore identifier after trace_locked returns.
   Every step here allows a new import of the backing shared block. *)
Theorem trace_success_path program k rb ev actor who task code sid :
  ProgramLink.linked = Some program ->
  guarded_path (globalenv program) (TraceCall.semid_load rb sid)
    (after_trace_record k (ptr rb) ev actor who task code sid)
    (at_trace_unlock k (ptr rb) ev actor who task code sid).
Proof.
  intro Linked. pose proof TraceUnlock.linked_unlock_symbol as Symbol. rewrite Linked in Symbol.
  destruct Symbol as (fn & Position & Function).
  pose proof TraceCall.trace_linked_layout as Layout. rewrite Linked in Layout.
  unfold after_trace_record, TraceCall.trace_locked_cont.
  next_guarded ltac:(apply ClightLocal.step_returnstate). next_guarded ltac:(apply ClightLocal.step_skip_seq).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := vint 0); apply eval_Etempvar, PTree.gss).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). next_guarded ltac:(apply ClightLocal.step_seq).
  next_guarded ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vfalse);
    [eapply eval_Ebinop with (v1 := vint 0) (v2 := Vint Int.mone);
       [apply eval_Etempvar, PTree.gss | eapply eval_Eunop with (v1 := Vint Int.one); constructor | reflexivity]
    | reflexivity]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq). do 2 (next_guarded ltac:(apply ClightLocal.step_seq)).
  next_guarded ltac:(eapply ClightLocal.step_set with (v := Vint sid);
    eapply TraceCall.eval_trace_semid_dry with (run := rb);
      [exact Layout | unfold trace_success_temps, TraceCall.trace_lock_temps, TraceCall.trace_temps;
         repeat (first [rewrite PTree.gss | rewrite PTree.gso by discriminate]); reflexivity | assumption]).
  next_guarded ltac:(apply ClightLocal.step_skip_seq).
  unfold at_trace_unlock, IpcMutexEntry.at_mutex, trace_unlock_cont, trace_unlock_temps.
  next_guarded ltac:(eapply ClightLocal.step_call with (vf := ptr fn)
    (tyargs := [tint]) (tyres := tint) (cconv := cc_default);
    [reflexivity | eapply eval_Elvalue with (loc := fn) (ofs := Ptrofs.zero) (bf := Full);
      [now apply eval_Evar_global | now apply deref_loc_reference]
    | eapply eval_Econs with (v1 := Vint sid); [apply eval_Etempvar, PTree.gss | reflexivity | constructor]
    | exact Function | reflexivity]).
  apply rt1n_refl.
Qed.

Local Lemma return_path ge k te result : is_call_cont k ->
  control_path ge (Returnstate (Vint result) (trace_unlock_cont k te)) (Returnstate (Vint result) k).
Proof.
  intro Caller. unfold trace_unlock_cont.
  next_control ltac:(apply ClightLocal.step_returnstate). next_control ltac:(apply ClightLocal.step_skip_seq).
  next_control ltac:(eapply ClightLocal.step_return_1 with (v := Vint result);
    [apply eval_Etempvar, PTree.gss | reflexivity | reflexivity]).
  destruct k; try contradiction; apply rt1n_refl.
Qed.

Theorem deadline_trace_unlock points program call run n stop pid parent eb eo b base k rb ev actor who task code sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> trace_frame b rb sid R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (after_trace_record k (ptr rb) ev actor who task code sid) (at_state run n) ->
  exists j, (n < j <= stop)%nat /\ batch_event run j pid sid unlock_batch Committed /\ private_span run pid n j /\
    after_commit run pid j (fun t => exists after, Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err [Private Read] Own At.
  assert (Guard : refresh_guard b (m_dry base) (TraceCall.semid_load rb sid)).
  { eapply private_frame_guard; [exact Private|exact Own|]. intros jm Frame. exact (proj2 (Read jm Frame)). }
  destruct (deadline_private_guarded_path _ _ _ _ n stop _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Guard
    (trace_success_path _ k rb ev actor who task code sid Linked) At) as (u & U & Before & Call).
  set (regs := trace_unlock_temps (trace_success_temps (ptr rb) ev actor who task code sid) sid).
  destruct (deadline_mutex _ _ _ _ u stop pid parent eb eo b base (trace_unlock_cont k regs) true sid P
    Linked Exec Healthy ltac:(lia) End Live I Err Private Own Call) as (j & J & Event & Wait & Resume).
  exists j. split; [lia|]. split; [exact Event|]. split; [exact (span_join _ _ _ _ _ Before Wait)|].
  intros limit Later Done. destruct (Resume limit Later Done) as (v & V & Back & after & Valid & Frame & Returned).
  destruct (progress_path _ _ _ _ _ _ v _ _ _ _ _ (deadline_private_progress _ _ _ _ _ _ _ Linked Exec Healthy Done)
    (proj2 V) (return_path _ k regs Int.zero Caller) Returned) as (t & T & CT & Tail & DoneAt).
  exists t. split; [lia|]. split; [exact (span_join _ _ _ _ _ Back Tail)|]. exists after. exact (conj Valid (conj Frame DoneAt)).
Qed.

Theorem bounded_trace_unlock points program call run n stop pid parent eb eo b base k rb ev actor who task code sid P :
  let ep := Vptr eb eo in let R := (errno_bytes eb eo * P)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  is_call_cont k -> eb <> b -> trace_frame b rb sid R -> (R * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (after_trace_record k (ptr rb) ev actor who task code sid) (at_state run n) ->
  exists unlock t after, (n < unlock < t)%nat /\ (t < stop)%nat /\ batch_event run unlock pid sid unlock_batch Committed /\
    private_span run pid n unlock /\ private_span run pid (S unlock) t /\
    Mem.valid_block (m_dry after) b /\ (R * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep R Linked Exec Healthy Time End Live Caller Err Frame Own At.
  destruct (deadline_trace_unlock _ _ _ _ n stop pid parent eb eo b base k rb ev actor who task code sid P
    Linked Exec Healthy Time (or_introl End) Live Caller Err Frame Own At)
    as (j & J & Event & Left & Resume).
  assert (j <> stop) by (intro Eq; subst j; apply End; eapply deadline_action_running; [exact Exec|exact (proj1 Event)]).
  destruct (Resume stop ltac:(lia) (or_introl End)) as (t & T & Right & after & V & Kept & Next).
  assert (t <> stop) by (intro Eq; subst t; apply End; eapply control_running; exact Next).
  exists j,t,after. split; [lia|]. split; [lia|exact (conj Event (conj Left (conj Right (conj V (conj Kept Next)))))].
Qed.
