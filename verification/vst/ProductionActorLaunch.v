From Coq Require Import Lia PArith Relation_Operators.
From compcert Require Import Clight Maps Integers Values.
From SemFlow Require Import ProductionActorStack ProductionActorTimer ProductionWorkerRegion ClightCallRegion ClightControl ProcessCore ProcessSleep ProductionCallRegion
  ProductionControl ProductionExecution ProductionLifetime ProductionMutexInterval ProductionOrdinary
  ProductionPrivateSteps ProductionSpawn ProductionWorkerEntry.
From SemFlow Require MainClight MainChildEntry MainForkEntry MainForkReturn ProductionComposition ProductionDiagnostics ProgramLink WorkerSpawnResources.

Local Notation linux := ProductionDiagnostics.linux_integration.

Local Lemma tail_checked : match ProgramLink.linked with Some program =>
  finish (globalenv program) MainForkReturn.code false MainForkReturn.worker_success_test = true /\
  finish (globalenv program) MainForkReturn.code true MainForkReturn.worker_error_tail = true
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Lemma worker_frame program k children producers status te rb cfg i m :
  ProgramLink.linked = Some program -> caller_at k = MainOnly -> saved cfg i te ->
  framed (globalenv program) cfg i
    (WorkerSpawnResources.worker_body_at k (MainChildEntry.child_env children producers status) te rb cfg i m).
Proof.
  intros Linked Tail [Config Index]. pose proof tail_checked as Checks. rewrite Linked in Checks.
  destruct Checks as [Test Error]. left. right. split; [reflexivity|]. unfold returning.
  split; [exact Tail|]. split.
  { unfold saved, MainForkReturn.fork_temps. repeat rewrite PTree.gso by discriminate. auto. } split; [apply child_locals|].
  eapply More; [exact Test|]. eapply More; [exact Error|constructor].
Qed.

Local Lemma dispatch_before_action points program call run pid parent ep b base c d n target op :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  n <= target -> op <> CStep -> action_at run target = Some (KernelEvent (ProcessAction pid op)) ->
  control_path (globalenv program) c d -> at_control pid parent ep b base c (at_state run n) ->
  exists u, n <= u <= target /\ at_control pid parent ep b base d (at_state run u).
Proof.
  intros Linked Exec Healthy Time Other Fork Path. apply (control_path_guard _ (fun _ => True)) in Path. revert n Time.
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

Lemma external_source points program s after pid op p st :
  production_step program (linux points) s (KernelEvent (ProcessAction pid op)) after -> op <> CStep ->
  current_process s pid = Some p -> life p = Running st ->
  match st with State _ _ _ _ _ _ => False | _ => True end.
Proof.
  intros Move Other Here Live. inversion Move as [before event next Timer| | |]; subst.
  inversion Timer as [|w now requests action who dest Idle (prog & Link & Schedule)| |]; subst.
  destruct Schedule as [w reduced self proc source sync event result view Found Active Imported Reduction Written].
  apply (f_equal timed_process_host) in H. cbn [timed_process_host] in H. rewrite H in Found.
  unfold runtime_for in Found. destruct uses_shared_view in Found;
    change (current_process s self = Some proc) in Found; rewrite Here in Found; injection Found as <-;
    rewrite Live in Active; injection Active as <-; destruct st; try exact I;
    inversion Reduction; subst; contradiction.
Qed.

Theorem launched_frame points program call run ep b k children producers status rb cfg reaped actors tasks
    i pid born target op :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  worker_launch call run ep b k (MainChildEntry.child_env children producers status) rb cfg reaped actors tasks i pid born ->
  caller_at k = MainOnly -> client_interval program b run (S born) target -> born < target ->
  live_through run pid (S born) target -> op <> CStep -> action_at run target = Some (KernelEvent (ProcessAction pid op)) ->
  exists p st, current_process (at_state run target) pid = Some p /\ life p = Running st /\ has_worker cfg i (stack_at st).
Proof.
  intros Linked Exec Healthy (_ & _ & _ & te & jm & (Run & Config & _ & Index) & _ & _ & Start & _) Tail Client Time Alive Other Act.
  pose proof (fork_to_worker_body program k (MainChildEntry.child_env children producers status) te rb cfg i
    Linked eq_refl Run Config Index) as Path.
  destruct (dispatch_before_action _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time Other Act Path Start) as (u & Bounds & At).
  pose proof (frame_interval cfg i points program call run pid _ _ b _ _ u target Linked Exec
    ltac:(intros j e B; apply Client; lia) (proj2 Bounds) ltac:(intros j B; apply Alive; lia) At
    (fun m => worker_frame _ _ _ _ _ _ _ _ _ m Linked Tail (conj Config Index))) as [Track _].
  destruct (Alive target ltac:(lia)) as (p & st & Here & Live). exists p,st. split; [exact Here|]. split; [exact Live|].
  apply (framed_call _ _ _ _ (Track p st Here Live)). pose proof (proj2 Exec target) as Step. rewrite Act in Step.
  exact (external_source _ _ _ _ _ _ _ _ (proj2 Step) Other Here Live).
Qed.
