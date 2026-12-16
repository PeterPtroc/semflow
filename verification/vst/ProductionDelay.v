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
Local Notation duration := WorkerDelay.ts_duration.

Definition delay_completed run n stop pid parent ep b k (P : mpred) elapsed :=
  exists j after, (n < j < stop)%nat /\ no_commit run pid n j /\ elapsed <= run_time run j - run_time run n /\
    Mem.valid_block (m_dry after) b /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) (at_state run j).

Local Lemma delay_prefix program ext call run n m stop pid parent ep b k P elapsed remaining :
  execution program ext call run -> (n <= m)%nat -> no_commit run pid n m ->
  elapsed <= run_time run m - run_time run n + remaining ->
  delay_completed run m stop pid parent ep b k P remaining -> delay_completed run n stop pid parent ep b k P elapsed.
Proof.
  intros Exec Order Quiet Budget (j & after & Bounds & Rest & Time & Result).
  exists j, after. split; [lia|]. split; [exact (quiet_join _ _ _ _ _ Quiet Rest)|]. split; [lia|exact Result].
Qed.

(* Signal rounding can increase the requested remainder. Use the actual
   trace interval as the well-founded measure, not the time budget. *)
Theorem deadline_sleep_loop points program call run n stop pid parent eb eo b base k slot te R s ns :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (sleep_head k slot te) (at_state run n) ->
  delay_completed run n (S stop) pid parent ep b k P (duration s ns).
Proof.
  intros ep P Linked Exec Healthy Time End Live Stack Errno Private Norm Owned At.
  assert (Clock : forall i j, (i <= j)%nat -> run_time run i <= run_time run j)
    by (intros i j; exact (ProductionProgress.execution_clock_monotone _ _ _ _ _ _ Exec)).
  remember (stop - n)%nat as fuel. revert n base te s ns Time Live Norm Owned At Heqfuel.
  induction fuel as [fuel IH] using lt_wf_ind. intros n base te s ns Time Live Norm Owned At Fuel.
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ (sleep_call_path _ k slot te Linked)) At) as (u & Order & Path & Request).
  destruct (deadline_nanosleep _ _ _ _ u stop _ _ _ _ _ _ _ _ _ R s ns Exec Healthy ltac:(lia) End Live Stack Errno
    Private Norm Owned Request) as (start & finish & Begin & Done & Action & Sleep & jm & Valid & Result).
  pose proof (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Path) Sleep) as Quiet.
  pose proof (Clock n start ltac:(lia)) as Earlier.
  destruct Result as [(_ & Budget & Frame & Returned)|(rs & rn & _ & Normal & Budget & Interrupt & Frame & Returned)].
  - destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Done End
      (fun _ _ _ => I) (control_path_guard _ _ _ _ (sleep_done_path _ k slot te)) Returned) as (v & Bounds & Back & Return).
    destruct (deadline_delay_return _ _ _ _ v stop _ _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Valid Stack
      Private (forget_timer _ _ _ _ _ Frame) Return) as (j & after & Later & Release & Post).
    pose proof (Clock finish j ltac:(lia)) as Elapsed. exists j, after. split; [lia|].
    split; [exact (quiet_join _ _ _ _ _ Quiet (quiet_join _ _ _ _ _ (quiet_private _ _ _ _ Back) Release))|].
    split; [lia|exact Post].
  - destruct (deadline_sleep_retry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Done End Errno Interrupt Returned)
      as (v & Next & Retry & Head).
    pose proof (Clock finish v ltac:(lia)) as Elapsed.
    eapply (delay_prefix _ _ _ _ n v _ _ _ _ _ _ _ _ (duration rs rn) Exec); [lia| |lia|].
    { exact (quiet_join _ _ _ _ _ Quiet (quiet_private _ _ _ _ Retry)). }
    exact (IH (stop - v)%nat ltac:(lia) v jm _ rs rn ltac:(lia) Valid Normal Frame Head eq_refl).
Qed.

Theorem bounded_sleep_loop points program call run n stop pid parent eb eo b base k slot te R s ns :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b P -> WorkerDelay.ts_norm s ns ->
  (timer_frame slot (ticks s) (ticks ns) P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (sleep_head k slot te) (at_state run n) ->
  delay_completed run n stop pid parent ep b k P (duration s ns).
Proof. 
  intros ep P L E H T D V S0 A F N O C.
  destruct (deadline_sleep_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) V S0 A F N O C)
    as (j & after & B & Post). exists j,after. split; [|exact Post].
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 (Post)))))). lia.
 Qed.

Theorem deadline_delay_ms points program call run n stop pid parent eb eo b base k ms R :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  0 <= ms <= 3000 -> eb <> b -> private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  delay_completed run n (S stop) pid parent ep b k P (WorkerDelay.ns_ms ms).
Proof.
  intros ep P Linked Exec Healthy Time End Live Range Errno Private Owned At.
  destruct (Z.eq_dec ms 0) as [->|Positive].
  - destruct (deadline_delay_zero _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Live Private Owned At)
      as (j & after & Later & Quiet & Post). exists j, after. split; [lia|]. refine (conj Quiet (conj _ Post)).
    pose proof (ProductionProgress.execution_clock_monotone _ _ _ _ n j Exec ltac:(lia)) as Clock.
    unfold WorkerDelay.ns_ms, run_time. lia.
  - destruct (deadline_delay_init _ _ _ _ _ _ _ _ _ _ _ _ ms _ Linked Exec Healthy Time End Live ltac:(lia) Private Owned At)
      as (u & slot & jm & Order & Quiet & Stack & Valid & Frame & First).
    destruct (deadline_private_guarded_path _ _ _ _ u stop _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy ltac:(lia) End
      (fun _ _ _ => I) (control_path_guard _ _ _ _ (sleep_first_path _ k slot (delay_temps ms))) First) as (v & Next & Path & Head).
    destruct (WorkerDelay.convert_delay _ Range) as (Norm & Budget).
    eapply (delay_prefix _ _ _ _ n v _ _ _ _ _ _ _ _ (duration (seconds ms) (nanos ms)) Exec); [lia| | |].
    + exact (quiet_join _ _ _ _ _ Quiet (quiet_private _ _ _ _ Path)).
    + pose proof (ProductionProgress.execution_clock_monotone _ _ _ _ n v Exec ltac:(lia)) as Clock.
      unfold seconds, nanos, run_time. lia.
    + exact (deadline_sleep_loop _ _ _ _ v stop _ _ _ _ _ _ _ _ _ R _ _ Linked Exec Healthy ltac:(lia) End
        Valid Stack Errno Private Norm Frame Head).
Qed.

Theorem bounded_delay_ms points program call run n stop pid parent eb eo b base k ms R :
  let ep := Vptr eb eo in let P := (errno_bytes eb eo * R)%logic in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  0 <= ms <= 3000 -> eb <> b -> private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  delay_completed run n stop pid parent ep b k P (WorkerDelay.ns_ms ms).
Proof. 
  intros ep P L E H T D V R0 A F O C.
  destruct (deadline_delay_ms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) V R0 A F O C)
    as (j & after & B & Post). exists j,after. split; [|exact Post].
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact (proj2 (proj2 (proj2 (proj2 (Post)))))). lia.
 Qed.
