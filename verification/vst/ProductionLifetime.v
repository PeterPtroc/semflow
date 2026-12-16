From Coq Require Import Arith Lia PArith Classical_Prop.
From compcert Require Import Clight Integers Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionCommitSpan ProductionControl ProductionExecution
  ProductionMutexInterval ProductionOwnerInduction ProductionPermitInterval ProductionPrivateSteps ProductionSemop ProductionWorkerBase
  ProductionWorkerExit SysV.
From SemFlow Require ProductionApply MainClight MainForkReturn ProductionComposition ProductionDiagnostics ProgramLink.

Definition live_through run pid born target :=
  forall j, born <= j <= target -> running_at pid (at_state run j).

Local Definition alive w pid := exists p st, PTree.get pid (processes w) = Some p /\ life p = Running st.

Local Lemma schedule_source transition ge w pid op after child :
  schedule transition ge w pid op after -> alive after child -> alive w child \/ op = Forked child.
Proof.
  intros Step (c & st & Found & Live).
  inversion Step as [before reduced self proc original synchronized event next region Present RunningNow Import Reduction Export]; subst.
  destruct (Pos.eq_dec child pid) as [->|Other]; [left; exists proc,original; now split|].
  cbn [update_life replace_processes processes] in Found. rewrite PTree.gso in Found by exact Other.
  inversion Reduction; subst; try solve [left; exists c,st; exact (conj Found Live)].
  - cbn [after_fork processes] in Found. destruct (Pos.eq_dec child child0) as [->|Ne]; [now right|].
    rewrite PTree.gso in Found by exact Ne. left. exists c,st. now split.
  - cbn [after_reap replace_processes processes] in Found. destruct (Pos.eq_dec child child0) as [->|Ne].
    + rewrite PTree.grs in Found. discriminate Found.
    + rewrite PTree.gro in Found by exact Ne. left. exists c,st. now split.
Qed.

Local Lemma timed_source transition rt op after child : timed_step transition rt op after ->
  alive (timed_process_host after) child -> alive (timed_process_host rt) child \/
  exists parent, op = ProcessAction parent (Forked child).
Proof.
  destruct 1; cbn [timed_process_host]; intro Live; try solve [now left].
  - destruct H0 as (prog & _ & Step). destruct (schedule_source _ _ _ _ _ _ _ Step Live) as [Old| ->];
      [now left|right; now exists pid].
  - left. destruct (Pos.eq_dec child pid) as [->|Ne]; [exists p,s; now split|].
    unfold alive in *. cbn [update_life replace_processes processes] in Live. now rewrite PTree.gso in Live.
Qed.

Lemma action_running program ext call run j pid op : execution program ext call run ->
  action_at run j = Some (KernelEvent (ProcessAction pid op)) -> running_at pid (at_state run j).
Proof. exact (ProductionApply.deadline_action_running _ _ _ _ _ _ _). Qed.

Lemma deadline_exit program ext call run j pid status : execution program ext call run ->
  action_at run j = Some (KernelEvent (ProcessAction pid (Exited status))) ->
  ~ running_at pid (at_state run (S j)).
Proof.
  intros Exec Event (p & st & Found & Live). pose proof (proj2 Exec j) as Step.
  rewrite Event in Step. destruct Step as [_ Move]. inversion Move; subst.
  match goal with Eq : project_kernel _ _ _ _ = _ |- _ => rewrite <- Eq in Found end.
  match goal with H : timed_step _ _ _ _ |- _ => inversion H; subst end.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & _ & Schedule) end.
  inversion Schedule as [w w' self proc orig fresh ev l region Present RunningNow Import Reduction Export]; subst.
  inversion Reduction; subst. unfold current_process in Found. cbn in Found.
  rewrite PTree.gss in Found. injection Found as <-. discriminate Live.
Qed.

(* A finite scan need not extend to the worker's eventual reap. If the
   owner can affect the permit, its commit or exit supplies a local cut. *)
Theorem deadline_owner program ext call run first horizon pid : execution program ext call run ->
  permit_interval run (Some pid) (S first) horizon \/
  exists stop, first < stop <= horizon /\ private_deadline run pid stop /\
    (running_at pid (at_state run stop) -> stop < horizon).
Proof.
  intro Exec. destruct (classic (exists stop, first < stop <= horizon /\ private_deadline run pid stop /\
    (running_at pid (at_state run stop) -> stop < horizon))) as [Cut|NoneSuch]; [now right|].
  left. intros j who op Range Event. destruct (Pos.eq_dec pid who) as [->|Other].
  - destruct op; cbn [uninterrupted]; try exact I.
    + exfalso. apply NoneSuch. exists (S j). pose proof (deadline_exit _ _ _ _ _ _ _ Exec Event) as End.
      split; [lia|]. split; [now left|contradiction].
    + destruct ret; cbn [uninterrupted]; try exact I. exfalso. apply NoneSuch. exists j.
      split; [lia|]. split; [right; exact (commit_boundary _ _ _ _ Event)|lia].
  - destruct op; cbn [uninterrupted]; try exact I; [congruence|].
    destruct ret; cbn [uninterrupted]; try exact I. now exists pid.
Qed.

(* Track only the current incarnation. Earlier processes may have used
   the same PID and may already have been reaped. *)
Theorem running_source program ext call run b start target pid :
  execution program ext call run -> client_interval program b run start target -> start <= target ->
  running_at pid (at_state run target) -> live_through run pid start target \/
  exists j parent, start <= j < target /\ action_at run j = Some (KernelEvent (ProcessAction parent (Forked pid))) /\
    live_through run pid (S j) target.
Proof.
  intros Exec Client Time. induction Time as [|t Time IH]; intro Alive.
  - left. intros j B. replace j with start by lia. exact Alive.
  - assert (Origin : running_at pid (at_state run t) \/
        exists parent, action_at run t = Some (KernelEvent (ProcessAction parent (Forked pid)))).
    { pose proof (proj2 Exec t) as Step. destruct (action_at run t) as [e|] eqn:At.
      - destruct (Client t e ltac:(lia) At) as (op & -> & _). destruct Step as [_ Move]. inversion Move; subst.
        match goal with Eq : project_kernel _ _ _ _ = _ |- _ => rewrite <- Eq in Alive end.
        match goal with H : timed_step _ _ _ _ |- _ =>
          destruct (timed_source _ _ _ _ pid H Alive) as [Old|(parent & Eq)] end.
        + left. unfold runtime_for in Old. destruct uses_shared_view in Old; exact Old.
        + right. exists parent. now rewrite Eq.
      - left. now rewrite (proj1 Step) in Alive. }
    destruct Origin as [Old|(parent & Fork)].
    + destruct (IH ltac:(intros j e B; apply Client; lia) Old) as [Earlier|(j & parent & R & Fork & Earlier)].
      * left. intros k B. destruct (Nat.eq_dec k (S t)) as [->|Ne]; [exact Alive|apply Earlier; lia].
      * right. exists j,parent. split; [lia|]. split; [exact Fork|]. intros k B.
        destruct (Nat.eq_dec k (S t)) as [->|Ne]; [exact Alive|apply Earlier; lia].
    + right. exists t,parent. split; [lia|]. split; [exact Fork|]. intros k B. replace k with (S t) by lia. exact Alive.
Qed.

Theorem boundary_before_worker_return points program call run pid parent ep b born target k ve te n dry :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  ProductionComposition.fault_free run -> live_through run pid born target -> born <= n <= target ->
  PTree.get MainClight.__exit ve = None ->
  worker_boundary run pid target ->
  ~ at_control pid parent ep b dry (Returnstate (Vint Int.zero) (MainForkReturn.worker_cont k ve te)) (at_state run n).
Proof.
  intros Linked Exec Healthy Alive Time Free Event At.
  destruct (deadline_worker_exit _ _ _ _ n target _ _ _ _ _ k ve te Linked Exec Healthy ltac:(lia)
    (or_intror Event) Free At)
    as (exit & T & Quiet & _ & Dead & _).
  destruct (Alive (S exit) ltac:(lia)) as (p & st & Here & Live).
  unfold current_process in Here. rewrite Dead, PTree.gss in Here. injection Here as <-. discriminate Live.
Qed.

Theorem deadline_before_worker_return points program call run pid parent ep b born target sid ac k ve te n dry :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  ProductionComposition.fault_free run -> live_through run pid born target -> born <= n <= target ->
  PTree.get MainClight.__exit ve = None ->
  batch_event run target pid sid ac Committed ->
  ~ at_control pid parent ep b dry (Returnstate (Vint Int.zero) (MainForkReturn.worker_cont k ve te)) (at_state run n).
Proof.
  intros Linked Exec Healthy Alive Time Free Event.
  exact (boundary_before_worker_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Alive Time Free
    (commit_boundary _ _ _ _ (proj1 Event))).
Qed.

Theorem before_worker_return points program call run pid parent ep b born target stop sid ac k ve te n dry :
  ProgramLink.linked = Some program -> execution program (ProductionDiagnostics.linux_integration points) call run ->
  ProductionComposition.fault_free run -> live_through run pid born target -> born <= n <= target -> target < stop ->
  ~ running_at pid (at_state run stop) -> PTree.get MainClight.__exit ve = None ->
  batch_event run target pid sid ac Committed ->
  ~ at_control pid parent ep b dry (Returnstate (Vint Int.zero) (MainForkReturn.worker_cont k ve te)) (at_state run n).
Proof.
  intros L E H Alive Time _ _ Free Event.
  eapply deadline_before_worker_return; eauto.
Qed.
