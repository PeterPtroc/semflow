From Coq Require Import Arith Lia List PArith.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionConcurrentFork ProductionControl
  ProductionExecution ProductionRootKernel ProductionWorkerInterval ProductionWorkerExit
  ProductionWorkerBase ProductionCommitSpan ProductionDelayCut MainForkReturn.
From SemFlow Require MmapGuard ProductionDiagnostics ProductionKill ProgramLink SharedProjection.
Import ListNotations.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* Both ways of terminating a worker apply the kernel's exit semantics
   before another process can observe the wait status. *)
Definition death_at run pid event status j :=
  let before := host_of (at_state run j) in let after := host_of (at_state run (S j)) in
  action_at run j = Some event /\
  (exists p, current_process (at_state run (S j)) pid = Some p /\ life p = Zombie status) /\
  semaphore_set after = semaphore_set (exit_semantics before pid) /\
  adjustments after = PTree.remove pid (adjustments before) /\
  PTree.get pid (pending_sleeps (runtime (at_state run (S j)))) = None.

Definition exited_at run pid code t := exists j, t = S j /\
  death_at run pid (KernelEvent (ProcessAction pid (Exited code))) (encoded_exit_status code) j.
Definition quit_request code k := Callstate exit_external [Vint code] k.

Local Lemma quit_schedule ge w pid parent ep code k archived op after :
  let p := process parent ep (Running (quit_request code k archived)) in
  PTree.get pid (processes w) = Some p -> schedule MmapGuard.linux_step ge w pid op after ->
  op = Exited code /\ after = update_life (exit_semantics w pid) pid p (Zombie (encoded_exit_status code)).
Proof.
  intros p Found Step.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Imported Reduce Export]; subst.
  assert (proc = p) as -> by congruence.
  change (Running (quit_request code k archived) = Running original) in Live. injection Live as <-.
  change (reduce MmapGuard.linux_step ge pid p w (quit_request code k synchronized) op next reduced) in Reduce.
  unfold quit_request, exit_external in Reduce. inversion Reduce; subst;
    try solve [match goal with H : local_c_state _ |- _ => inversion H end].
  cbn [reconcile] in Export. injection Export as <-. split; reflexivity.
Qed.

Theorem interruptible_exit points program call run n stop pid parent ep b base code k :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> n <= stop ->
  at_control pid parent ep b base (quit_request code k) (at_state run n) ->
  worker_cut program (linux points) run pid n stop (exited_at run pid code).
Proof.
  intros Link Exec Time At. eapply worker_selection; [exact Exec|exact Time|exact At|apply at_control_peer| |].
  - intros i Range Here. split; [exact (control_running _ _ _ _ _ _ _ Here)|]. left.
    destruct Here as (old & bytes & archived & Found & Idle & Map & Size & Import).
    unfold visible_mapping in Map. destruct (uses_shared_view _ _) eqn:Uses; [|discriminate].
    destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
    eapply attached_schedule_enabled; [exact Link|exact Uses|exact Idle|].
    eapply Scheduled with (synchronized := fresh) (l := Zombie (encoded_exit_status code))
      (w' := exit_semantics _ pid) (region := mapping (host_of (at_state run i))).
    + exact Found.
    + reflexivity.
    + rewrite Map. exact Refresh.
    + apply ReduceExit.
    + reflexivity.
  - intros j event Range (old & bytes & archived & Found & Idle & Map & Size & Import) Act Sel Step Other.
    unfold visible_mapping in Map. destruct (uses_shared_view _ _) eqn:Uses; [|discriminate].
    assert (Kernel : kernel_control (quit_request code k archived)) by (do 3 right; now left).
    destruct (kernel_unless_killed _ _ _ _ _ _ _ _ Link Found eq_refl Idle Uses Kernel Step Sel Other)
      as (op & next & -> & Schedule & Project).
    destruct (quit_schedule _ _ pid parent ep code k archived _ _ Found Schedule) as (-> & ->).
    split; [intros batch Eq;discriminate|]. split; [exact I|]. exists j. split; [reflexivity|].
    unfold death_at. rewrite Project. split; [exact Act|]. split.
    + eexists. split; [apply PTree.gss|reflexivity].
    + exact (conj eq_refl (conj eq_refl Idle)).
Qed.

Theorem worker_cut_outcome program ext call run pid n stop Q :
  execution program ext call run -> worker_cut program ext run pid n stop Q ->
  exists t, n <= t <= stop /\ worker_interval program ext run pid n t /\
    (Q t \/ (t = stop /\ worker_progress program ext pid (at_state run t)) \/
     exists j, t = S j /\ death_at run pid (SigkillDelivered pid) sigkill_wait_status j).
Proof.
  intros Exec (t & Time & Interval & [Here|(Live & Ready & [End|Kill])]).
  - exists t. exact (conj Time (conj Interval (or_introl Here))).
  - exists t. exact (conj Time (conj Interval (or_intror (or_introl (conj End Ready))))).
  - destruct (Nat.eq_dec t stop) as [End|Before].
    + exists t. exact (conj Time (conj Interval (or_intror (or_introl (conj End Ready))))).
    + pose proof (proj2 Exec t) as Step. rewrite Kill in Step.
      destruct (ProductionKill.sigkill_delivery_cancels_sleep_and_sets_wait_status _ _ _ _ _ (proj2 Step))
        as (_ & Cancel & p & Found & Parent & Z).
      destruct (ProductionKill.sigkill_delivery_applies_exit_semantics _ _ _ _ _ (proj2 Step))
        as (Undo & Removed & _).
      exists (S t). split; [lia|]. split.
      * destruct Interval as (Quiet & Trace & Safe). split.
        -- intros j batch Bounds Action. destruct (Nat.eq_dec j t) as [->|Ne]; [congruence|exact (Quiet j batch ltac:(lia) Action)].
        -- split.
           ++ intros i e Bounds Act Sel. destruct (Nat.eq_dec i t) as [->|Ne].
              ** assert (e = SigkillDelivered pid) as -> by congruence. exact I.
              ** exact (Trace i e ltac:(lia) Act Sel).
           ++ intros i Bounds. destruct (Nat.eq_dec i t) as [->|Ne]; [exact Ready|apply Safe;lia].
      * right;right. exists t. split; [reflexivity|]. split; [exact Kill|].
        split; [exists p; now split|exact (conj Undo (conj Removed Cancel))].
Qed.
