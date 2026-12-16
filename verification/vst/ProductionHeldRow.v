From SemFlow Require Import ProductionRowReceipt.
From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBookedTrace ProductionConsumerRecord
  ProductionControl ProductionCritical ProductionExecution ProductionHeldProgress ProductionHeldRead ProductionHeldEntry ProductionLockedView
  ProductionMutexInterval ProductionParent ProductionPermitInterval ProductionPublicImage ProductionPublicRows
  ProductionSectionWrites ProductionSemop ProductionTraceAcquire ProductionTraceBudget ProductionTraceFields
  ProductionTraceRecord ProductionTraceRelease ProductionTraceReserve ProductionWorkerBound ProductionWorkerDispatch
  SysV TraceRecordProof TraceRecordWrite.
From SemFlow Require ConfigActors ConfigTask Input ProductionComposition ProductionDiagnostics ProgramLink TraceLockedEntry.

#[local] Existing Instance TraceRecordProof.CompSpecs.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation ptr b := (Vptr b Ptrofs.zero).
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).

Definition row_code token : Z := match token with
  | Asked _ => 0 | PutRow _ => 1 | Again _ | FirstGet _ => 2
  | Got _ => 3 | DoneRow _ => 4 | Report _ => 5 end.

Definition public_task_id tasks (task : option LoggedTask) := match task with
  | Some x => exists r, 0 <= r < Zlength tasks /\ id_ptr x = task_text tasks r
  | None => True end.

Definition held_slot program run event pid b cfg cell a tasks index final task who token result xa xb :=
  exists dash, let id := record_id task (ptr dash) in let ev := row_code token in
    dash_symbol program = Some dash /\ 0 <= xa <= 32 /\ 0 <= xb <= 32 /\
    projected_row program run event pid b cfg cell tasks id index final /\
    (trace_count (ptr b) (index+1) * (record_slot (ptr b) index (actor_at cfg cell) id who ev result
      (kind_byte ev (record_kind task (lane_bit (lane a)))) xa xb * TT))%logic (m_phi final).

(* A reserved event is discharged by the same run's acquire, eight field
   stores and release. The return is ready for another row under this lock. *)
Theorem progress_held_row points program call run conf records tasks b sid pid parent ep first n (cut : nat -> Prop) na nb live i acquire release
    xa xb out index base k rb cfg cell a who task token result F used pending :
  let actor := actor_at cfg cell in let P := consumer_fields cfg cell a task F in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> reserve conf records index used (token :: pending) ->
  public_task_id tasks task -> free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n)%nat -> cut n -> view_progress program (linux points) call run pid cut ->
  held_clients program b run pid first n cut -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_acquire k (ptr rb) (vint (row_code token)) actor
    (Vint who) (task_param task) (Vint result) b) (at_state run n) ->
  exists read t event u final, (n <= read < t)%nat /\ (t < event < u)%nat /\ cut u /\
    count_read run read pid b (m_dry base) index /\ local_interval run pid n u /\
    public_transfer program b cfg tasks run n u /\
    permit_interval run (Some pid) (S first) u /\
    (held_slot program run event pid b cfg cell a tasks index final task who token result xa xb /\
     row_progress run b n event u index) /\
    reserve conf records (index+1) (token :: used) pending /\
    staged run b conf tasks first u na nb live i acquire release xa xb out (index+1) /\
    Mem.valid_block (m_dry final) b /\ (P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run u).
Proof.
  intros actor P Linked Exec Healthy Valid Credits Text Free Acq Begin From Time Progress Clients Quiet Stage Private Own At.
  destruct (spend _ _ _ _ _ _ _ Valid Credits) as (Room & Next).
  assert (Range : 0 <= row_code token <= 5) by (destruct token; cbn [row_code]; lia).
  assert (Id : match task with Some x => isptr (id_ptr x) | None => True end).
  { destruct task as [x|]; [|exact I]. destruct Text as (r & _ & Eq). rewrite Eq. exact I. }
  destruct (progress_held_read points program call run conf tasks b sid pid parent ep first n cut na nb live i acquire release
    xa xb out index (m_dry base) k rb _ _ _ _ _ Linked Exec Healthy Free Acq Begin From Time Progress Clients Quiet Stage At)
    as (read & t & r & Times & Limit & Local & Held & Current & Read & Same & Pre & Guard).
  destruct (progress_booked_record points program call run conf tasks b sid pid parent ep first read t cut na nb live i acquire release
    xa xb out index base k (ptr rb) cfg cell a who task (row_code token) result r F Linked Exec Healthy Room Range Id
    Free Acq Begin ltac:(lia) Limit Progress (held_clients_suffix _ _ _ _ _ _ t _ Clients ltac:(lia) Local) Held Current Read Same Private Own Guard)
    as (Eq & Na & Nb & event & u & final & dash & Bounds & U & Tail & Symbol & Published & Write & Updated & Map & Written & Rest).
  subst r. assert (Project : projected_write program run t event pid b cfg cell tasks (record_id task (ptr dash)) index final).
  { eapply public_row_at; [exact Linked|exact Exec|exact Room|exact Write|].
    intro w. destruct task as [x|].
    + destruct Text as (j & J & Eq). cbn [record_id]. rewrite Eq. now apply public_text.
    + apply public_pointer, public_member. right. now left. }
  exists read,t,event,u,final. refine (conj Times (conj Bounds (conj U (conj Read (conj _ (conj _
    (conj (extend_permits _ _ _ _ _ Held Tail) (conj _ (conj Next (conj _ Rest)))))))))).
  - intros j e R. destruct (lt_dec j t); [apply Local; lia|apply Tail; lia].
  - eapply transfer_join with (u:=t); [lia|eapply transfer_same; [exact Linked|exact Exec|lia|exact (eq_trans Same Pre)]|].
    eapply transfer_join with (u:=S event); [lia|eapply transfer_write; exact Project|].
    eapply transfer_same; [exact Linked|exact Exec|lia|exact Map].
  - split; [|exact (progress_written _ _ _ _ _ _ _ _ _ _ _ Room Published Write (eq_trans Same Pre) Map)].
    exists dash. refine (conj Symbol (conj Na (conj Nb (conj _ Written)))).
    refine (conj Room (conj Published (conj _ _))); now exists t.
  - eapply staged_move; [exact Updated|exact Map].
Qed.

Theorem held_row points program call run conf records tasks b sid pid parent ep first n stop na nb live i acquire release
    xa xb out index base k rb cfg cell a who task token result F used pending :
  let actor := actor_at cfg cell in let P := consumer_fields cfg cell a task F in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> reserve conf records index used (token :: pending) ->
  public_task_id tasks task -> free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n <= stop)%nat -> ~ running_at pid (at_state run stop) ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (TraceLockedEntry.at_trace_count_acquire k (ptr rb) (vint (row_code token)) actor
    (Vint who) (task_param task) (Vint result) b) (at_state run n) ->
  exists read t event u final, (n <= read < t)%nat /\ (t < event < u)%nat /\ (u < stop)%nat /\
    count_read run read pid b (m_dry base) index /\ local_interval run pid n u /\
    public_transfer program b cfg tasks run n u /\
    permit_interval run (Some pid) (S first) u /\
    (held_slot program run event pid b cfg cell a tasks index final task who token result xa xb /\
     row_progress run b n event u index) /\
    reserve conf records (index+1) (token :: used) pending /\
    staged run b conf tasks first u na nb live i acquire release xa xb out (index+1) /\
    Mem.valid_block (m_dry final) b /\ (P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (vint 0) (call_cont k)) (at_state run u).
Proof.
  intros actor P Linked Exec Healthy Valid Credits Text Free Acq Begin Time End Client Quiet Stage Private Own At.
  destruct (progress_held_row points program call run conf records tasks b sid pid parent ep first n
    (fun z => (z <= stop)%nat) na nb live i acquire release xa xb out index base k rb cfg cell a who task token result F used pending
    Linked Exec Healthy Valid Credits Text Free Acq Begin (proj1 Time) (proj2 Time)
    (or_introl (ex_intro _ stop (conj eq_refl (or_introl End)))) (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage Private Own At)
    as (read & t & event & u & final & J & T & U & Rest).
  assert (u <> stop).
  { intro Done. subst u. destruct Rest as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Here). apply End. eapply control_running; exact Here. }
  exists read,t,event,u,final. split; [exact J|]. split; [exact T|]. split; [lia|exact Rest].
Qed.
