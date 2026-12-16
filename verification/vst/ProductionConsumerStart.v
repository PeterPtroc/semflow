From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionConsumerLoop ProductionConsumerRecord
  ProductionConsumerRequest ProductionControl ProductionExecution ProductionMutexEntry ProductionRoleEntry ProductionRoleHead ProductionSemop
  ProductionTraceAcquire ProductionTraceCall ProductionTraceGuard ProductionTraceUnlock ProductionWorkerBound
  ProductionWorkerDispatch ProductionWorkerRole SysV WorkerClight.
From SemFlow Require ClightLocal ConfigActors Observation ProductionComposition ProductionDiagnostics ProgramLink
  TraceCall WorkerActorResources.

#[local] Existing Instance ConfigActors.actor_cell_default.
Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation start := WorkerActorResources.actor_start.

Definition initial_regs rb cfg i a pid := PTree.set _t'1 (Vint Int.zero) (request_temps rb cfg i a pid).
Theorem request_return_path ge k rb cfg i a pid x :
  consumer_regs (initial_regs rb cfg i a pid) rb cfg i a pid /\
  control_path ge (Returnstate (Vint Int.zero) (request_cont k rb cfg i a pid x))
    (loop_head (role_cont k rb cfg i (start a) pid false) x (initial_regs rb cfg i a pid)).
Proof.
  split.
  - unfold consumer_regs, initial_regs, request_temps, consumer_temps. repeat split;
      repeat (first [rewrite PTree.gss|rewrite PTree.gso by discriminate]); reflexivity.
  - unfold request_cont. next_control ltac:(apply ClightLocal.step_returnstate).
    next_control ltac:(apply ClightLocal.step_skip_seq).
    next_control ltac:(eapply ClightLocal.step_ifthenelse with (b := false) (v1 := Vint Int.zero);
      [eapply eval_Ebinop with (v1 := Vint Int.zero) (v2 := Vint Int.mone);
        [apply eval_Etempvar, PTree.gss|eapply eval_Eunop; [constructor|reflexivity]|reflexivity]|reflexivity]).
    next_control ltac:(apply ClightLocal.step_skip_seq). apply rt1n_refl.
Qed.

Definition request_invariant run stop pid parent ep b k rb cfg i actors tasks x :=
  let a := Znth i actors in
  forall lock read t base sid index, (lock < read < t)%nat -> (t < stop)%nat ->
    batch_event run lock pid sid lock_batch Committed -> count_read run read pid b (m_dry base) index ->
    role_snapshot ep b rb cfg actors tasks (Some x) base -> TraceCall.semid_load rb sid (m_dry base) ->
    at_control pid parent ep b (m_dry base) (request_guard k rb cfg i a pid x sid b index) (at_state run t) ->
    current_trace_pool run t stop pid b (m_dry base) index.

Theorem bounded_consumer_start points program call run n stop pid parent ep b base k rb cfg i x actors tasks conf :
  let a := Znth i actors in let cont := role_cont k rb cfg i (start a) pid false in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> x <> b -> 0 <= i < Zlength actors -> Zlength actors <= 32 ->
  request_invariant run stop pid parent ep b k rb cfg i actors tasks x ->
  role_snapshot ep b rb cfg actors tasks (Some x) base ->
  at_control pid parent ep b (m_dry base) (consumer_request k rb cfg i a pid x) (at_state run n) ->
  exists sid lock request unlock next after te, (n < lock < request)%nat /\ (request < unlock < next)%nat /\ (next < stop)%nat /\
    batch_event run lock pid sid lock_batch Committed /\ consumer_row run pid b cfg i a tasks conf request Observation.RequestGet /\
    batch_event run unlock pid sid unlock_batch Committed /\
    consumer_at run pid parent ep b cont rb cfg i a x actors tasks sid next after te.
Proof.
  intros a cont Linked Exec Healthy Time End Slot Index Size Guard Snapshot At.
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ false Snapshot (conj eq_refl Slot))
    as (eb & eo & sid & P & -> & Err & Frame & Own & Back).
  set (kc := request_cont k rb cfg i a pid x). set (who := Int.repr (Z.pos pid)).
  destruct (bounded_trace_guard _ _ _ _ n stop pid parent eb eo b base kc rb (Int.repr 2) (actor_at cfg i) who nullval Int.zero sid P
    Linked Exec Healthy Time End (proj1 Snapshot) Err I eq_refl Frame Own At)
    as (lock & read & t & held & index & L & T & Lock & Read & Live & Updated & Check).
  pose proof (Back held Live Updated) as Saved. pose proof (proj2 (proj2 Frame held Updated)) as Load.
  pose proof (Guard lock read t held sid index ltac:(lia) (proj2 T) Lock Read Saved Load Check) as Pool.
  destruct (request_fields _ _ _ _ _ _ _ _ _ i Saved Slot Load Index Size) as (F & Private & Inputs & Restore).
  set (kl := locked_cont kc rb (Int.repr 2) (actor_at cfg i) who nullval Int.zero sid).
  destruct (bounded_consumer_record _ _ _ _ read t stop pid parent _ b held kl rb cfg i a index None 2 Int.zero F
    Linked Exec Healthy (proj2 T) End I I ltac:(lia) Read Pool Private Inputs Check)
    as (request & u & recorded & na & nb & R & U & Published & Valid & Kept & Logged).
  destruct (Restore recorded Valid Kept) as (Recorded & Semid).
  destruct (role_snapshot_errno_frame _ _ _ _ _ _ _ _ false Recorded (conj eq_refl Slot))
    as (eb' & eo' & saved & Q & E & Err' & Frame' & Own' & Back').
  inversion E; subst eb' eo'.
  assert (saved = sid) as -> by (pose proof (proj2 (proj2 Frame' recorded Own')); unfold TraceCall.semid_load in *; congruence).
  destruct (bounded_trace_unlock _ _ _ _ u stop pid parent eb eo b recorded kc rb (Vint (Int.repr 2))
    (actor_at cfg i) (Vint who) nullval (Vint Int.zero) sid Q Linked Exec Healthy ltac:(lia) End Valid I Err' Frame' Own' Logged)
    as (unlock & v & released & Unlock & V & Free & _ & _ & Valid' & Res & Returned).
  destruct (request_return_path (globalenv program) k rb cfg i a pid x) as (Regs & Path).
  destruct (bounded_control_path _ _ _ _ v stop _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Path Returned)
    as (next & N & Head).
  exists sid, lock, request, unlock, next, released, (initial_regs rb cfg i a pid).
  split; [lia|]. split; [lia|]. split; [lia|]. refine (conj Lock (conj _ (conj Free _))).
  - exists index, recorded, na, nb. left. exact (conj eq_refl Published).
  - exact (conj Regs (conj (Back' released Valid' Res) (conj (proj2 (proj2 Frame' released Res)) Head))).
Qed.
