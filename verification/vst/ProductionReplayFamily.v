From Coq Require Import Lia List PArith.
From compcert Require Import Clight Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionCollectLoop ProductionExecution ProductionFairCollection
  ProductionFamily ProductionLifetime ProductionMutexInterval ProductionPrivateSteps ProductionRootKernel
  ProductionSpawn ProductionWorkerBase.
From SemFlow Require ProductionComposition ProductionDiagnostics ProgramLink.
Local Notation linux := ProductionDiagnostics.linux_integration.

(* A process with no parent at the end cannot have been born in the
   intervening prefix. Propagate its original process entry as a witness. *)
Local Lemma root_parent program ext call run start last b i ep st :
  execution program ext call run -> client_interval program b run start last ->
  root_forks run (root_pid call) start last -> start <= i <= last ->
  root_alone call ep st (host_of (at_state run last)) ->
  exists p, current_process (at_state run i) (root_pid call) = Some p /\ parent_pid p = None.
Proof.
  intros Exec Client Fork [Lower Upper] Alone.
  set (R := fun pid (parent : option positive) (_ : val) => parent = None ->
    exists p, current_process (at_state run i) pid = Some p /\ parent_pid p = None).
  assert (Copy : forall child parent ptr, R (root_pid call) parent ptr -> R child (Some (root_pid call)) ptr).
  { intros child parent ptr _ E. discriminate E. }
  assert (All : forall j, i <= j <= last -> inherited R (host_of (at_state run j))).
  { intros j [Le End]. induction Le as [|j Le IH].
    - intros pid p Found Parent. exists p. exact (conj Found Parent).
    - specialize (IH ltac:(lia)). pose proof (proj2 Exec j) as Step. destruct (action_at run j) as [e|] eqn:At.
      + destruct (Client j e ltac:(lia) At) as (op & -> & _). destruct Step as [_ Move].
        inversion Move as [before event next Tick| | |]; subst.
        assert (Root : forall pid child, op = ProcessAction pid (Forked child) -> pid = root_pid call).
        { intros pid child ->. exact (Fork j pid child ltac:(lia) At). }
        unfold runtime_for in Tick. destruct uses_shared_view in Tick;
          exact (ProductionFamily.family_timed R _ Copy _ _ _ _ Tick IH Root).
      + now rewrite (proj1 Step). }
  apply (All last ltac:(lia) (root_pid call) (process None ep (Running st))); [|reflexivity].
  unfold root_alone in Alone. rewrite Alone. apply PTree.gss.
Qed.

Theorem family_safety points program call run conf records c start finish n sid actors tasks ids last st :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  launched program call run conf records c start finish n sid actors tasks ids ->
  pool_origin call conf records (at_state run start) (shared_addr c) sid ->
  client_interval program (shared_addr c) run start last ->
  root_alone call (collector_errno c) st (host_of (at_state run last)) -> start <= last ->
  forall i, start <= i <= last ->
    (exists p src, current_process (at_state run i) (root_pid call) = Some p /\ parent_pid p = None /\ life p = Running src) /\
    forall pid, aligned_errno (at_state run i) pid.
Proof.
  intros Link Exec Healthy Launch (_ & _ & _ & bytes & jm & ep & src & Only & _) Client Alone Bound.
  pose proof (actual_fork_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Exec Healthy Launch Client) as Window.
  assert (Fork : root_forks run (root_pid call) start last) by
    (intros j p q B A; exact (proj1 (Window j p q ltac:(lia) A))).
  assert (Found : current_process (at_state run last) (root_pid call) = Some (process None (collector_errno c) (Running st))).
  { unfold current_process. unfold root_alone in Alone. now rewrite Alone, PTree.gss. }
  assert (Live : running_at (root_pid call) (at_state run last)) by
    (eexists _,_; exact (conj Found eq_refl)).
  destruct (running_launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ Exec Launch Bound Client
    ltac:(intros z p q Z; apply Window; lia) Live) as [(_ & Alive)|(k & birth & At & Early & Less & Born & Alive)].
  2: { exfalso. exact ((proj1 (proj2 Born)) eq_refl). }
  pose proof (deadline_inherited _ _ _ _ _ _ _ _ _ (fun _ _ ptr => ptr = ep)
    Exec Only Client Fork eq_refl (fun _ _ _ H => H)) as Err.
  pose proof (Err last ltac:(lia) _ _ Found) as Eq.
  change (collector_errno c = ep) in Eq. subst ep.
  intros i Time. split.
  - destruct (root_parent _ _ _ _ _ _ _ i _ _ Exec Client Fork Time Alone) as (p & At & Parent).
    destruct (Alive i Time) as (q & s & Here & Running). rewrite At in Here. injection Here as <-.
    exists p,s. exact (conj At (conj Parent Running)).
  - intros pid p eb eo At Addr. pose proof (Err i Time _ _ At) as Cell.
    rewrite Cell in Addr. unfold collector_errno in Addr. injection Addr as <- <-.
    destruct Launch as [_ _ (_ & _ & _ & _ & Align) _ _ _ _ _ _ _ _ _ _ _]. exact Align.
Qed.
