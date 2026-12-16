From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProductionControl ProductionDelayControl ProductionDelayInit
  ProductionDelayMemory ProductionDelayStack ProductionExecution ProductionParent ProductionSleepSchedule
  ProductionSleepWake ProductionStartupFrame ProductionWorkerBound.
From SemFlow Require ProductionComposition ProductionDiagnostics ProductionProgress ProgramLink WorkerDelay.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
From SemFlow Require Import ProductionInterruptible ProductionWorkerInterval ProductionDelayCut ProductionSleepCut ProductionDelayReply ProductionDelayErrno.

Definition delay_reply run pid parent ep b k (P : mpred) t :=
  exists after (failed : bool), Mem.valid_block (m_dry after) b /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (if failed then Vint Int.mone else Vint Int.zero) (call_cont k)) (at_state run t) /\
    (failed = true -> exists err, Mem.loadv Mint32 (m_dry after) ep = Some (Vint err)).

Lemma interruptible_delay_release points program call run n stop pid parent ep b base k k' slot te P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  call_cont k' = call_cont k -> Mem.valid_block (m_dry base) b -> slot <> b -> private_to b P ->
  (delay_frame slot P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_exit k' slot te false) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (delay_reply run pid parent ep b k P).
Proof.
  intros Link Exec Time Cont Live Stack Private Owned At.
  destruct (delay_exit_effect points program pid parent ep b base k' slot te P false Link Stack Private Owned) as [Cert Step].
  eapply worker_bind; [apply worker_private; exact (interruptible_step _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time At Cert Step)|].
  intros u Range (after & Next & Frame & Valid). apply worker_now; [lia|]. exists after,false.
  rewrite Cont in Next. refine (conj (Valid Live) (conj Frame (conj Next _))). intro Impossible. discriminate Impossible.
Qed.

Lemma interruptible_delay_failure points program call run n stop pid parent eb eo b base k k' slot te R err :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  eb <> b -> Mem.load Mint32 (m_dry base) eb (Ptrofs.unsigned eo) = Some (Vint err) ->
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  call_cont k' = call_cont k -> Mem.valid_block (m_dry base) b -> slot <> b -> private_to b P ->
  (delay_frame slot P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_exit k' slot te true) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (delay_reply run pid parent ep b k P).
Proof.
  intros ep P PrivateErr Load Link Exec Time Cont Live Stack Private Owned At.
  destruct (delay_exit_effect points program pid parent ep b base k' slot te P true Link Stack Private Owned) as [Cert Step].
  eapply worker_bind; [apply worker_private; exact (interruptible_step _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time At Cert
    (private_return_errno _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R _ PrivateErr Load Step))|].
  intros u Range (after & Next & Frame & Valid & Read). apply worker_now; [lia|]. exists after,true.
  rewrite Cont in Next. exact (conj (Valid Live) (conj Frame (conj Next (fun _ => ex_intro _ err Read)))).
Qed.

Theorem interruptible_sleep_loop points program call run n stop pid parent eb eo b base k slot te R s ns :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  (n <= stop)%nat -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (sleep_head k slot te) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (delay_reply run pid parent ep b k P).
Proof.
  intros ep P Link Exec Time Live Stack Errno Private Norm Owned At.
  remember (stop - n)%nat as fuel. revert n base te s ns Time Live Norm Owned At Heqfuel.
  induction fuel as [fuel IH] using lt_wf_ind. intros n base te s ns Time Live Norm Owned At Fuel.
  eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time
    (sleep_call_path _ k slot te Link) At)|].
  intros u Order Request.
  eapply worker_bind; [exact (interruptible_nanosleep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R s ns Link Exec (proj2 Order)
    Live Stack Errno Private Norm Owned Request)|].
  intros t Later (start & finish & Begin & -> & Action & Result).
  destruct Result as [(jm & Valid & [(_ & Budget & Frame & Returned)|
    (rs & rn & _ & Normal & Budget & Interrupt & Frame & Returned)])|(jm & err & Valid & Class & Event & Load & Frame & Returned)].
  - eapply worker_bind; [apply worker_private; exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Later)
      (sleep_done_path _ k slot te) Returned)|].
    intros v End Return.
    exact (interruptible_delay_release points program call run v stop pid parent ep b jm k k slot (sleep_result te 0) P
      Link Exec (proj2 End) eq_refl Valid Stack Private (forget_timer _ _ _ _ _ Frame) Return).
  - eapply worker_bind; [exact (interruptible_sleep_errno _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 4 Link Exec (proj2 Later)
      Errno Interrupt (or_introl eq_refl) Returned)|].
    intros v End Head. exact (IH (stop-v)%nat ltac:(lia) v jm (retry_temps te ep) rs rn (proj2 End) Valid Normal Frame Head eq_refl).
  - eapply worker_bind; [exact (interruptible_sleep_errno _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ err Link Exec (proj2 Later)
      Errno Load (or_intror Class) Returned)|].
    intros v End Return. destruct (Z.eq_dec err 4) as [Eq|Other]; [lia|].
    exact (interruptible_delay_failure points program call run v stop pid parent eb eo b jm k (body_cont k) slot
      (failure_temps te ep err) R _ Errno Load Link Exec (proj2 End) eq_refl Valid Stack Private (forget_timer _ _ _ _ _ Frame) Return).
Qed.

Theorem interruptible_delay_ms points program call run n stop pid parent eb eo b base k ms R :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  (n <= stop)%nat -> Mem.valid_block (m_dry base) b ->
  0 <= ms <= 3000 -> eb <> b -> private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (delay_reply run pid parent ep b k P).
Proof.
  intros ep P Link Exec Time Live Range Errno Private Owned At.
  eapply worker_bind; [apply worker_private; exact (interruptible_delay_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time Live Range Private Owned At)|].
  intros t Bounds (after & Valid & [(_ & Frame & Next)|(_ & slot & Stack & Frame & Head)]).
  - apply worker_now; [lia|]. exists after,false. refine (conj Valid (conj Frame (conj Next _))). intro Impossible. discriminate Impossible.
  - exact (interruptible_sleep_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R (seconds ms) (nanos ms) Link Exec (proj2 Bounds)
      Valid Stack Errno Private (proj1 (WorkerDelay.convert_delay _ Range)) Frame Head).
Qed.
