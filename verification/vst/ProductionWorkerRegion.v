From Coq Require Import Lia PArith Relation_Operators.
From compcert Require Import Clight Maps.
From SemFlow Require Import ClightCallRegion ClightControl ProcessCore ProcessSleep ProductionCallRegion
  ProductionControl ProductionExecution ProductionLifetime ProductionMutexInterval ProductionOrdinary
  ProductionPrivateSteps ProductionSpawn ProductionWorkerEntry.
From SemFlow Require MainChildEntry MainForkReturn ProductionComposition ProductionDiagnostics ProgramLink WorkerSpawnResources.

Local Notation linux := ProductionDiagnostics.linux_integration.

Lemma child_locals children producers status : unshadowed MainForkReturn.code
  (MainChildEntry.child_env children producers status).
Proof.
  intros id Free. unfold MainChildEntry.child_env.
  repeat rewrite PTree.gso by (intro Eq; subst id; apply Free; vm_compute; tauto).
  apply PTree.gempty.
Qed.

Local Lemma worker_calls : match ProgramLink.linked with Some program =>
  let ge := globalenv program in
  let f := MainForkReturn.linked_worker_run in
  check_statement (direct ge (check_function ge 12) f) no_labels false false (fn_body f) = true /\
  check_statement (direct ge (check_function ge 12) MainForkReturn.code) no_labels true false
    MainForkReturn.worker_success_test = true /\
  check_statement (direct ge (check_function ge 12) MainForkReturn.code) no_labels true true
    MainForkReturn.worker_error_tail = true
  | None => False end.
Proof. vm_compute. repeat split. Qed.

Theorem worker_region program k children producers status te rb cfg i m :
  ProgramLink.linked = Some program -> in_region (globalenv program)
    (WorkerSpawnResources.worker_body_at k (MainChildEntry.child_env children producers status) te rb cfg i m).
Proof.
  intro Linked. pose proof worker_calls as Checks. rewrite Linked in Checks. destruct Checks as (Body & Test & Tail).
  split; [intros id _; apply PTree.gempty|]. exists no_labels,false,false. split; [|now exists 12].
  unfold MainForkReturn.worker_cont. eapply Caller with (jumps:=no_labels) (mode:=true).
  - intros id Bad. discriminate Bad.
  - apply child_locals.
  - apply Pending with (last:=false); [now exists 12|]. apply Pending with (last:=true); [now exists 12|constructor].
Qed.

(* At a putative second fork, the child must already have taken each
   ordinary step of the known dispatch path. This argument also applies
   to an arbitrarily delayed child with no observed exit or parent wait. *)
Local Lemma dispatch_before_fork points program call run pid parent ep b base c d n target child :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  n <= target -> action_at run target = Some (KernelEvent (ProcessAction pid (Forked child))) ->
  control_path (globalenv program) c d -> at_control pid parent ep b base c (at_state run n) ->
  exists u, n <= u <= target /\ at_control pid parent ep b base d (at_state run u).
Proof.
  intros Linked Exec Healthy Time Fork Path. apply (control_path_guard _ (fun _ => True)) in Path. revert n Time.
  induction Path as [c|c mid d Step Tail IH]; intros n Time Start; [exists n; auto|].
  destruct (prefix_selection _ _ _ _ n (S target) pid _ Exec ltac:(lia) Start (at_control_peer points program _ _ _ _ _ _))
    as [(Wait & _)|(j & e & Bound & _ & At & Action & Own & Move)].
  { contradiction (Wait target _ ltac:(lia) Fork eq_refl). }
  destruct (guarded_private_step program (linux points) pid parent ep b base c mid (fun _ => True)
    (fun _ _ _ => I) Step _ At) as (p & source & next & Here & Live & Idle & Local & Post).
  assert (Clean : ~ fault_event e) by (intro Bad; apply Healthy; exists j,e; now split).
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Here Live Idle Local Move Own Clean) as (-> & After).
  assert (Ne : j <> target) by (intro Eq; subst j; congruence).
  rewrite <- After in Post. destruct (IH (S j) ltac:(lia) Post) as (u & Order & End). exists u. split; [lia|exact End].
Qed.

Theorem launched_worker_no_fork points program call run ep b k children producers status rb cfg reaped actors tasks
    i pid born target child :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  worker_launch call run ep b k (MainChildEntry.child_env children producers status) rb cfg reaped actors tasks i pid born ->
  client_interval program b run (S born) target -> born < target -> live_through run pid (S born) target ->
  action_at run target <> Some (KernelEvent (ProcessAction pid (Forked child))).
Proof.
  intros Linked Exec Healthy (_ & _ & _ & te & jm & (Run & Config & _ & Index) & _ & _ & Start & _) Client Time Alive Fork.
  pose proof (fork_to_worker_body program k (MainChildEntry.child_env children producers status) te rb cfg i
    Linked eq_refl Run Config Index) as Path.
  destruct (dispatch_before_fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time Fork Path Start) as (u & Bounds & At).
  eapply region_excludes_fork; [exact Linked|exact Exec| |exact (proj2 Bounds)| |exact At| |exact Fork].
  - intros j e B. apply Client. lia.
  - intros j B. apply Alive. lia.
  - intro m. now apply worker_region.
Qed.
