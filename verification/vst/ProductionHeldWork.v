From SemFlow Require Import ProductionRowReceipt.
From Coq Require Import Lia List ZArith.
From SemFlow Require Import ProductionHeldProgress ProductionPrivateSteps.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ClightControl IpcMutexEntry ProcessCore ProcessMutex ProductionConsumerFrame ProductionConsumerLog
  ProductionConsumerLoop ProductionConsumerRecord ProductionConsumerResume ProductionConsumerTask ProductionControl
  ProductionCritical ProductionExecution ProductionHeldCall ProductionHeldEntry ProductionHeldRow ProductionLockedView ProductionMutexEntry
  ProductionMutexInterval ProductionPermitInterval ProductionQueueReplay ProductionSectionWrites ProductionSemop
  ProductionTraceAcquire ProductionTraceCall ProductionTraceReserve ProductionWorkerBound SysV TraceRecordProof.
From SemFlow Require ConfigActors ConfigTask Input Observation ProductionComposition ProductionDiagnostics
  ProductionTraceBudget ProgramLink TraceLockedEntry.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance TraceRecordProof.CompSpecs.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation lane a := (Input.kind (ConfigActors.actor_key a)).
Local Notation done := ProductionTraceBudget.DoneRow.
Local Notation again := ProductionTraceBudget.Again.

Definition work_charge op job := match op with
  | Taken => ProductionTraceBudget.Got job | Completed => done job | Again => again job end.

Theorem deadline_held_work_log points program call run conf records tasks b sid pid parent ep first n stop na nb live i acquire release
    xa xb out index base k rb cfg cell actors x P j job op used pending :
  let a := Znth cell actors in let task := work_task op x j in let ev := work_event op in let result := work_result op job in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> reserve conf records index used (work_charge op job :: pending) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n <= stop)%nat -> private_deadline run pid stop ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  is_call_cont k -> x <> b -> task_origin conf tasks j job -> lane a = Input.task_kind job ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (work_call k rb cfg cell pid (task_param task) ev result) (at_state run n) ->
  exists read event u final, (n < read < event)%nat /\ (event < u <= stop)%nat /\
    count_read run read pid b (m_dry base) index /\ local_interval run pid n u /\ public_transfer program b cfg tasks run n u /\
    permit_interval run (Some pid) (S first) u /\
    (consumer_slot run pid b cfg cell a event index final task ev result xa xb /\ row_progress run b n event u index) /\
    consumer_row run pid b cfg cell a tasks conf event (work_row op job xa xb) /\
    reserve conf records (index+1) (work_charge op job :: used) pending /\
    staged run b conf tasks first u na nb live i acquire release xa xb out (index+1) /\
    Mem.valid_block (m_dry final) b /\ (holding x j P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (Vint Int.zero) k) (at_state run u).
Proof.
  intros a task ev result Linked Exec Healthy Valid Credits Free Acq Begin Time End Client Quiet Stage Caller Apart
    (r & R & Match & Item) Lane Frame Own At.
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & Loads).
  assert (Readable : refresh_guard b (m_dry base) (TraceLockedEntry.shared_load rb b)).
  { eapply private_frame_guard; [exact Private|exact Own|]. intros jm H. exact (proj1 (Loads jm H)). }
  destruct (ProductionConsumerLog.work_fields _ _ _ _ _ _ _ _ _ _ j op Frame) as (F & Fields).
  assert (Text : public_task_id tasks task).
  { unfold task. rewrite Item. destruct op; [exists r|exists r|exact I]; now split. }
  assert (Code : row_code (work_charge op job) = ev) by now destruct op.
  rewrite Fields in Private, Own.
  assert (Start : at_control pid parent ep b (m_dry base)
    (held_call k rb cfg cell (Int.repr (Z.pos pid)) task (work_charge op job) result) (at_state run n)).
  { unfold held_call. rewrite Code. exact At. }
  destruct (progress_held_trace_locked points program call run conf records tasks b sid pid parent ep first n (fun t => (t <= stop)%nat) na nb live i acquire release
    xa xb out index base k rb cfg cell a _ task _ result F used pending Linked Exec Healthy Valid Credits Text Free Acq Begin (proj1 Time) (proj2 Time)
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_held_clients _ _ _ _ _ _ _ Client) Quiet Stage Private Own Readable Caller Start)
    as (read & event & u & final & Times & Limit & Cut & Read & Local & Transfer & Held & ((dash & Symbol & Na & Nb &
      (Space & Publish & Write & _) & Slot) & Change) & Next & Updated & Live & Kept & Return).
  rewrite Code in Slot. fold a task in Fields. rewrite <- Fields in Kept.
  assert (Row : consumer_slot run pid b cfg cell a event index final task ev result xa xb).
  { exists program,dash. exact (conj Linked (conj Symbol (conj Space (conj Na (conj Nb (conj Publish (conj Write Slot))))))). }
  exists read,event,u,final. split; [exact Times|]. split; [lia|]. refine (conj Read (conj Local (conj Transfer (conj Held (conj (conj Row Change)
    (conj _ (conj Next (conj Updated (conj Live (conj Kept Return)))))))))).
  exists index,final,xa,xb. unfold task in Row. rewrite Item in Row. destruct op.
  - right. exists r,job,x. exact (conj R (conj Match (conj Lane (or_introl (conj eq_refl Row))))).
  - right. exists r,job,x. exact (conj R (conj Match (conj Lane (or_intror (conj eq_refl Row))))).
  - left. exact (conj eq_refl Row).
Qed.

Theorem held_work_log points program call run conf records tasks b sid pid parent ep first n stop na nb live i acquire release
    xa xb out index base k rb cfg cell actors x P j job op used pending :
  let a := Znth cell actors in let task := work_task op x j in let ev := work_event op in let result := work_result op job in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> reserve conf records index used (work_charge op job :: pending) ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> acquire_batch acquire ->
  batch_event run first pid sid acquire Committed -> (first < n <= stop)%nat -> ~ running_at pid (at_state run stop) ->
  client_interval program b run (S first) stop -> permit_interval run (Some pid) (S first) n ->
  staged run b conf tasks first n na nb live i acquire release xa xb out index ->
  is_call_cont k -> x <> b -> task_origin conf tasks j job -> lane a = Input.task_kind job ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (work_call k rb cfg cell pid (task_param task) ev result) (at_state run n) ->
  exists read event u final, (n < read < event)%nat /\ (event < u < stop)%nat /\
    count_read run read pid b (m_dry base) index /\ local_interval run pid n u /\ public_transfer program b cfg tasks run n u /\
    permit_interval run (Some pid) (S first) u /\
    (consumer_slot run pid b cfg cell a event index final task ev result xa xb /\ row_progress run b n event u index) /\
    consumer_row run pid b cfg cell a tasks conf event (work_row op job xa xb) /\
    reserve conf records (index+1) (work_charge op job :: used) pending /\
    staged run b conf tasks first u na nb live i acquire release xa xb out (index+1) /\
    Mem.valid_block (m_dry final) b /\ (holding x j P * TT)%logic (m_phi final) /\
    at_control pid parent ep b (m_dry final) (Returnstate (Vint Int.zero) k) (at_state run u).
Proof.
  intros a task ev result L E H V B F Ac Start T End C Q S Caller X Origin Lane Frame Own At.
  destruct (deadline_held_work_log points program call run conf records tasks b sid pid parent ep first n stop na nb live i
    acquire release xa xb out index base k rb cfg cell actors x P j job op used pending L E H V B F Ac Start T (or_introl End)
    C Q S Caller X Origin Lane Frame Own At) as (read & event & u & final & Times & Limit & R & Local & Transfer & Held & Row &
    Image & Paid & Stage & Live & Kept & Return).
  assert (u <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Return).
  exists read,event,u,final. split; [exact Times|]. split; [lia|].
  exact (conj R (conj Local (conj Transfer (conj Held (conj Row (conj Image (conj Paid (conj Stage (conj Live (conj Kept Return)))))))))).
Qed.

Theorem deadline_held_work_pair points program call run conf records tasks b sid pid parent ep first n stop na nb live i
    base k te rb cfg cell actors x P j job used pending q :
  let a := Znth cell actors in let ut := resume_regs (again_regs te) sid in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> booked conf records i used (done job :: again job :: pending) q ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> batch_event run first pid sid lock_batch Committed ->
  (first < n <= stop)%nat -> private_deadline run pid stop -> client_interval program b run (S first) stop ->
  permit_interval run (Some pid) (S first) n -> staged run b conf tasks first n na nb live i lock_batch unlock_batch na nb live i ->
  x <> b -> task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_regs te rb cfg cell a pid ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (work_call (done_cont k x te) rb cfg cell pid (Vptr x Ptrofs.zero) 4
    (Int.repr (Input.process_task job))) (at_state run n) ->
  exists d r u logged asked, (n < d < r)%nat /\ (r < u <= stop)%nat /\
    local_interval run pid n u /\ public_transfer program b cfg tasks run n u /\ permit_interval run (Some pid) (S first) u /\
    (consumer_slot run pid b cfg cell a d i logged (Some (logged_item x j)) 4 (Int.repr (Input.process_task job)) na nb /\ receipt run b d u i) /\
    (consumer_slot run pid b cfg cell a r (i+1) asked None 2 Int.zero na nb /\ receipt run b r u (i+1)) /\
    consumer_row run pid b cfg cell a tasks conf d (Observation.Result job (Input.process_task job)) /\
    consumer_row run pid b cfg cell a tasks conf r Observation.RequestGet /\
    booked conf records (i+2) (again job :: done job :: used) pending q /\
    staged run b conf tasks first u na nb live i lock_batch unlock_batch na nb live (i+2) /\
    consumer_regs ut rb cfg cell a pid /\ Mem.valid_block (m_dry asked) b /\ (holding x j P * TT)%logic (m_phi asked) /\
    at_control pid parent ep b (m_dry asked) (at_mutex (resume_cont k x ut) true sid) (at_state run u).
Proof.
  intros a ut Linked Exec Healthy Valid Credits Free Begin Time End Client Quiet Stage Apart Origin Lane Regs Frame Own At.
  destruct (deadline_held_work_log points program call run conf records tasks b sid pid parent ep first n stop na nb live i
    lock_batch unlock_batch na nb live i base (done_cont k x te) rb cfg cell actors x P j job Completed used
    (again job :: pending ++ due q) Linked Exec Healthy Valid Credits Free AcquireLock Begin Time End Client Quiet Stage
    I Apart Origin Lane Frame Own At) as (rd & d & w & logged & D & W & _ & L1 & First & Q1 & (Slot1 & Flow1) & Row1 & Next & S1 & _ & H1 & Logged).
  destruct (again_path _ k x _ _ _ _ _ _ Linked Regs) as (ARegs & Request).
  destruct (progress_held_path points program call run conf tasks b sid pid parent ep first w (fun t => (t <= stop)%nat) na nb live i lock_batch unlock_batch
    na nb live (i+1) (m_dry logged) _ _ (fun _ => True) Linked Exec Healthy Free AcquireLock Begin ltac:(lia) (proj2 W)
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_held_clients _ _ _ _ _ _ _ Client) Q1 S1
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Request) ltac:(intro; now split) ltac:(intros m m' E; discriminate E) Logged)
    as (s & S & CutS & L2 & Q2 & S2 & Pre & AgainAt).
  destruct (deadline_held_work_log points program call run conf records tasks b sid pid parent ep first s stop na nb live i
    lock_batch unlock_batch na nb live (i+1) logged (again_cont k x (again_regs te)) rb cfg cell actors x P j job Again
    (done job :: used) (pending ++ due q) Linked Exec Healthy Valid Next Free AcquireLock Begin ltac:(lia) End Client Q2 S2
    I Apart Origin Lane Frame H1 AgainAt) as (rr & r & t & asked & R & T & _ & L3 & Second & Q3 & (Slot2 & Flow2) & Row2 & Paid & S3 & V & H & Asked).
  destruct (resume_path _ k x _ _ _ _ _ _ sid Linked ARegs) as (URegs & Release).
  destruct (holding_trace _ _ _ _ _ _ _ _ _ _ j Frame Apart) as (Private & Loads).
  replace (i+1+1) with (i+2) in S3, Paid by lia.
  destruct (progress_held_path points program call run conf tasks b sid pid parent ep first t (fun t => (t <= stop)%nat) na nb live i lock_batch unlock_batch
    na nb live (i+2) (m_dry asked) _ _ _ Linked Exec Healthy Free AcquireLock Begin ltac:(lia) (proj2 T)
    (or_introl (ex_intro _ stop (conj eq_refl End))) (bounded_held_clients _ _ _ _ _ _ _ Client) Q3 S3
    (private_frame_guard _ _ _ _ Private H (fun m h => proj2 (Loads m h))) Release
    ltac:(intro; now split) ltac:(intros m m' E; discriminate E) Asked) as (u & U & CutU & L4 & Q4 & S4 & Post & Unlock).
  exists d,r,u,logged,asked. split; [lia|]. split; [lia|]. split.
  - intros z e B. destruct (Nat.lt_ge_cases z w); [apply L1; lia|]. destruct (Nat.lt_ge_cases z s); [apply L2; lia|].
    destruct (Nat.lt_ge_cases z t); [apply L3|apply L4]; lia.
  - split.
    + eapply transfer_join with (u:=w); [lia|exact First|].
      eapply transfer_frame with (t:=s) (u:=t); [exact Linked|exact Exec|lia|lia|exact Pre|exact Second|exact Post].
    + destruct (receipt_pair _ _ _ _ _ _ _ _ _ (proj1 Flow1) Pre Flow2 Post) as (Saved1 & Saved2).
      exact (conj Q4 (conj (conj Slot1 Saved1) (conj (conj Slot2 Saved2) (conj Row1 (conj Row2 (conj Paid (conj S4 (conj URegs (conj V (conj H Unlock)))))))))).
Qed.

Theorem held_work_pair points program call run conf records tasks b sid pid parent ep first n stop na nb live i
    base k te rb cfg cell actors x P j job used pending q :
  let a := Znth cell actors in let ut := resume_regs (again_regs te) sid in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  Input.valid_input (input_image call) conf records -> booked conf records i used (done job :: again job :: pending) q ->
  free_pool conf tasks (at_state run first) b sid na nb live i -> batch_event run first pid sid lock_batch Committed ->
  (first < n <= stop)%nat -> ~ running_at pid (at_state run stop) -> client_interval program b run (S first) stop ->
  permit_interval run (Some pid) (S first) n -> staged run b conf tasks first n na nb live i lock_batch unlock_batch na nb live i ->
  x <> b -> task_origin conf tasks j job -> lane a = Input.task_kind job -> consumer_regs te rb cfg cell a pid ->
  consumer_frame ep b rb cfg cell actors tasks x sid P -> (holding x j P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (work_call (done_cont k x te) rb cfg cell pid (Vptr x Ptrofs.zero) 4
    (Int.repr (Input.process_task job))) (at_state run n) ->
  exists d r u logged asked, (n < d < r)%nat /\ (r < u < stop)%nat /\
    local_interval run pid n u /\ public_transfer program b cfg tasks run n u /\ permit_interval run (Some pid) (S first) u /\
    (consumer_slot run pid b cfg cell a d i logged (Some (logged_item x j)) 4 (Int.repr (Input.process_task job)) na nb /\ receipt run b d u i) /\
    (consumer_slot run pid b cfg cell a r (i+1) asked None 2 Int.zero na nb /\ receipt run b r u (i+1)) /\
    consumer_row run pid b cfg cell a tasks conf d (Observation.Result job (Input.process_task job)) /\
    consumer_row run pid b cfg cell a tasks conf r Observation.RequestGet /\
    booked conf records (i+2) (again job :: done job :: used) pending q /\
    staged run b conf tasks first u na nb live i lock_batch unlock_batch na nb live (i+2) /\
    consumer_regs ut rb cfg cell a pid /\ Mem.valid_block (m_dry asked) b /\ (holding x j P * TT)%logic (m_phi asked) /\
    at_control pid parent ep b (m_dry asked) (at_mutex (resume_cont k x ut) true sid) (at_state run u).
Proof.
  intros a ut L E H V B F Start T End C Q S Apart Origin Lane Regs Frame Own At.
  destruct (deadline_held_work_pair points program call run conf records tasks b sid pid parent ep first n stop na nb live i
    base k te rb cfg cell actors x P j job used pending q L E H V B F Start T (or_introl End) C Q S Apart Origin Lane Regs Frame Own At)
    as (d & r & u & logged & asked & Times & Limit & Local & Transfer & Held & Slot1 & Slot2 & Row1 & Row2 & Paid & Stage &
      URegs & Live & Kept & Return).
  assert (u <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Return).
  exists d,r,u,logged,asked. split; [exact Times|]. split; [lia|]. split; [exact Local|]. split; [exact Transfer|].
  exact (conj Held (conj Slot1 (conj Slot2 (conj Row1 (conj Row2 (conj Paid (conj Stage (conj URegs (conj Live (conj Kept Return)))))))))).
Qed.
