From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List Relation_Operators ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Events Integers Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSequential ProductionControl ProductionDelayMemory
  ProductionDelayStack ProductionExecution ProductionParent ProductionWorkerBound ProductionWorkerDispatch WorkerClight.
From SemFlow Require ClightLocal ProcessPrivateStore ProductionComposition ProductionDiagnostics ProgramLink
  TraceRecordWrite WorkerDelay WorkerEntry.

Local Open Scope Z_scope.
Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.
From SemFlow Require Import ProductionInterruptible ProductionDelayInit ProductionDelayControl.

Lemma cut_now program ext run pid n stop (Q : ProductionState -> Prop) : (n <= stop)%nat -> Q (at_state run n) ->
  private_cut program ext run pid n stop Q.
Proof.
  intros Time Here. exists n. split; [lia|]. split; [split; [intros j e B|intros i B];lia|now left].
Qed.

Lemma interruptible_control points program call run n stop pid parent ep b base c d :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  control_path (globalenv program) c d -> at_control pid parent ep b base c (at_state run n) ->
  private_cut program (linux points) run pid n stop (at_control pid parent ep b base d).
Proof.
  intros Link Exec Time Path At. exact (interruptible_path points program call run n stop _ _ _ _ _ _ _ (fun _ => True)
    Link Exec Time (fun _ _ _ => I) (control_path_guard _ _ _ _ Path) At).
Qed.

Definition delay_target pid parent ep b k ms (P : mpred) s :=
  exists after, Mem.valid_block (m_dry after) b /\
  ((ms = 0 /\ (P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) (call_cont k)) s) \/
   (0 < ms /\ exists slot, slot <> b /\
    (timer_frame slot (ticks (seconds ms)) (ticks (nanos ms)) P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (sleep_head k slot (delay_temps ms)) s)).

Theorem interruptible_delay_start points program call run n stop pid parent ep b base k ms P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> (n <= stop)%nat ->
  Mem.valid_block (m_dry base) b -> 0 <= ms <= 3000 -> private_to b P -> (P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (delay_call k ms) (at_state run n) ->
  private_cut program (linux points) run pid n stop (delay_target pid parent ep b k ms P).
Proof.
  intros Link Exec Time Live Range Private Owned At.
  destruct (delay_entry_effect points program pid parent ep b base k ms P Link Live Private Owned) as [Cert Step].
  eapply cut_bind; [exact (interruptible_step _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Time At Cert Step)|].
  intros t Bounds (slot & Fresh & stack & Entry & Frame & Valid).
  destruct (Z.eq_dec ms 0) as [->|Positive].
  - eapply cut_bind; [exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Bounds)
      (delay_zero_path _ k slot) Entry)|].
    intros u Order Return.
    destruct (delay_return_effect points program pid parent ep b stack (Kseq delay_tail k) slot (delay_temps 0) P
      Link Fresh Private Frame) as [Free Release].
    eapply cut_bind; [exact (interruptible_step _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Order) Return Free Release)|].
    intros v End (after & Next & Post & Kept). apply cut_now; [lia|]. exists after. split; [exact (Kept (Valid Live))|].
    left. exact (conj eq_refl (conj Post Next)).
  - unfold delay_frame in Frame. rewrite timer_cells_empty in Frame.
    eapply cut_bind; [exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Bounds)
      (delay_nonzero_path _ k slot ms ltac:(lia)) Entry)|].
    intros u Order First.
    destruct (timer_store_effect points program pid parent ep b stack (seconds_cont k) ms slot false P
      Link ltac:(lia) Fresh Private Frame) as [Sec Store].
    eapply cut_bind; [exact (interruptible_step _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Order) First Sec Store)|].
    intros v StepTime (middle & One & Partial & Kept).
    eapply cut_bind; [exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 StepTime)
      (delay_middle_path _ k slot ms) One)|].
    intros w Next Second.
    destruct (timer_store_effect points program pid parent ep b middle (tail_cont k) ms slot true P
      Link ltac:(lia) Fresh Private Partial) as [Nano Last].
    eapply cut_bind; [exact (interruptible_step _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Next) Second Nano Last)|].
    intros x Later (after & Two & Both & Final).
    eapply cut_bind; [exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Later)
      (delay_final_path _ k slot ms) Two)|].
    intros y Init Ready.
    eapply cut_bind; [exact (interruptible_control _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec (proj2 Init)
      (sleep_first_path _ k slot (delay_temps ms)) Ready)|].
    intros z End Head. apply cut_now; [lia|]. exists after. split; [exact (Final (Kept (Valid Live)))|].
    right. split; [lia|]. exists slot. exact (conj Fresh (conj Both Head)).
Qed.
