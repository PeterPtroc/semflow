From Coq Require Import Arith Lia List PArith.
From compcert Require Import Maps Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionBirth ProductionExecution ProductionLedger
  ProductionMutexInterval ProductionRootKernel ProductionSpawn.

(* Track zombies as well as running processes. In particular a wait may
   only remove a member of the root's own ledger. *)
Definition family root w := forall pid p, PTree.get pid (processes w) = Some p ->
  parent_pid p = Some root \/ (pid = root /\ parent_pid p = None).

Definition root_forks run root start stop := forall j pid child,
  start <= j < stop -> action_at run j = Some (KernelEvent (ProcessAction pid (Forked child))) -> pid = root.

(* A fork copies the errno pointer while installing a new parent link.
   Reaping removes an entry and all other moves retain both fields. *)
Definition inherited (R : positive -> option positive -> Values.val -> Prop) w :=
  forall pid p, PTree.get pid (processes w) = Some p -> R pid (parent_pid p) (errno_cell p).

Section Inheritance.
Variable R : positive -> option positive -> Values.val -> Prop.
Variable root : positive.
Hypothesis Copy : forall child parent ep, R root parent ep -> R child (Some root) ep.

Local Lemma family_schedule transition ge w pid op after :
  schedule transition ge w pid op after -> inherited R w -> (forall child, op = Forked child -> pid = root) ->
  inherited R after.
Proof.
  intros Step All Fork who p Found.
  inversion Step as [before reduced self proc original synchronized event next region Present Live Import Reduction Export]; subst.
  cbn [update_life replace_processes processes] in Found.
  destruct (Pos.eq_dec who pid) as [->|Other].
  - rewrite PTree.gss in Found. injection Found as <-. exact (All _ _ Present).
  - rewrite PTree.gso in Found by exact Other. inversion Reduction; subst; try solve [exact (All _ _ Found)].
    + cbn [after_fork processes] in Found. destruct (Pos.eq_dec who child) as [->|Away].
      * rewrite PTree.gss in Found. injection Found as <-. cbn. rewrite (Fork child eq_refl). eapply Copy. rewrite <- (Fork child eq_refl). exact (All _ _ Present).
      * rewrite PTree.gso in Found by exact Away. exact (All _ _ Found).
    + cbn [after_reap replace_processes processes] in Found. destruct (Pos.eq_dec who child) as [->|Away].
      * rewrite PTree.grs in Found. discriminate Found.
      * rewrite PTree.gro in Found by exact Away. exact (All _ _ Found).
Qed.

Local Lemma family_timed transition rt op after : timed_step transition rt op after ->
  inherited R (timed_process_host rt) -> (forall pid child, op = ProcessAction pid (Forked child) -> pid = root) ->
  inherited R (timed_process_host after).
Proof.
  destruct 1; cbn [timed_process_host]; intros All Fork; try exact All.
  - destruct H0 as (prog & _ & Step). eapply family_schedule; [exact Step|exact All|].
    intros child ->. exact (Fork pid child eq_refl).
  - intros who q Found. cbn [update_life replace_processes processes] in Found.
    destruct (Pos.eq_dec who pid) as [->|Away].
    + rewrite PTree.gss in Found. injection Found as <-. apply (All pid p). assumption.
    + rewrite PTree.gso in Found by exact Away. exact (All _ _ Found).
Qed.

End Inheritance.

Theorem deadline_inherited program ext call run start stop b ep st (R : positive -> option positive -> val -> Prop) :
  execution program ext call run -> root_alone call ep st (host_of (at_state run start)) ->
  client_interval program b run start stop -> root_forks run (root_pid call) start stop ->
  R (root_pid call) None ep ->
  (forall child parent ptr, R (root_pid call) parent ptr -> R child (Some (root_pid call)) ptr) ->
  forall j, start <= j <= stop -> inherited R (host_of (at_state run j)).
Proof.
  intros Exec Only Client Fork Base Copy j [Lower Upper].
  induction Lower as [|j Lower IH].
  - intros pid p Found. unfold root_alone in Only. rewrite Only in Found.
    destruct (Pos.eq_dec pid (root_pid call)) as [->|Away]; [rewrite PTree.gss in Found; injection Found as <-; exact Base|].
    rewrite PTree.gso in Found by exact Away. rewrite PTree.gempty in Found. discriminate Found.
  - specialize (IH ltac:(lia)). pose proof (proj2 Exec j) as Step. destruct (action_at run j) as [e|] eqn:At.
    + destruct (Client j e ltac:(lia) At) as (op & -> & _). destruct Step as [_ Move].
      inversion Move as [before event next Tick| | |]; subst.
      assert (Root : forall pid child, op = ProcessAction pid (Forked child) -> pid = root_pid call).
      { intros pid child ->. exact (Fork j pid child ltac:(lia) At). }
      unfold runtime_for in Tick. destruct uses_shared_view in Tick; exact (family_timed R _ Copy _ _ _ _ Tick IH Root).
    + now rewrite (proj1 Step).
Qed.

Theorem deadline_family program ext call run start stop b conf records sid :
  execution program ext call run -> pool_origin call conf records (at_state run start) b sid ->
  client_interval program b run start stop -> root_forks run (root_pid call) start stop ->
  forall j, start <= j <= stop -> family (root_pid call) (host_of (at_state run j)).
Proof.
  intros Exec (_ & _ & _ & bytes & jm & ep & st & Only & _) Client Fork j [Lower Upper].
  exact (deadline_inherited _ _ _ _ _ _ _ _ _
    (fun pid parent _ => parent = Some (root_pid call) \/ (pid = root_pid call /\ parent = None))
    Exec Only Client Fork (or_intror (conj eq_refl eq_refl)) (fun _ _ _ _ => or_introl eq_refl) j (conj Lower Upper)).
Qed.

Lemma deadline_family_wait program ext call run j pid child raw :
  execution program ext call run -> family (root_pid call) (host_of (at_state run j)) ->
  action_at run j = Some (KernelEvent (ProcessAction pid (Reaped child raw))) -> pid = root_pid call.
Proof.
  intros Exec All Act. pose proof (proj2 Exec j) as Step. rewrite Act in Step. destruct Step as [_ Move].
  inversion Move as [before event next Tick| | |]; subst.
  assert (Before : family (root_pid call) (timed_process_host (runtime_for (at_state run j) (Some pid)))).
  { unfold runtime_for. destruct uses_shared_view; exact All. }
  cbn [timed_actor] in Tick.
  remember (runtime_for (at_state run j) (Some pid)) as rt in Tick, Before. clear Heqrt.
  inversion Tick; subst.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & _ & Schedule) end.
  inversion Schedule as [w w' self proc orig fresh ev l region Present Live Import Reduction Export]; subst.
  inversion Reduction; subst. cbn [timed_process_host] in Before.
  match goal with H : PTree.get child (processes _) = Some ?c |- _ =>
    destruct (Before _ _ H) as [Parent|[_ Parent]]; congruence end.
Qed.

Theorem deadline_family_spawn program ext call run start finish n b conf records sid ids :
  execution program ext call run -> pool_origin call conf records (at_state run start) b sid ->
  client_interval program b run start finish -> root_forks run (root_pid call) start finish ->
  finish <= n -> launch_projection run (root_pid call) start finish n ids -> spawning run start finish.
Proof.
  intros Exec Origin Client Fork Time Trace j pid child raw Range Act.
  pose proof (deadline_family _ _ _ _ _ _ _ _ _ _ Exec Origin Client Fork j ltac:(lia)) as All.
  pose proof (deadline_family_wait _ _ _ _ _ _ _ _ Exec All Act) as ->.
  destruct (Trace j _ ltac:(lia) Act eq_refl) as [[Bad _]|(p & _ & _ & Bad & _)]; discriminate Bad.
Qed.

Lemma deadline_family_empty call s ep st : family (root_pid call) (host_of s) ->
  ledger (root_pid call) nil s -> current_process s (root_pid call) = Some (process None ep (Running st)) ->
  root_alone call ep st (host_of s).
Proof.
  intros All Empty Found. unfold current_process in Found. unfold root_alone. apply PTree.extensionality. intro pid.
  destruct (Pos.eq_dec pid (root_pid call)) as [->|Away]; [now rewrite PTree.gss|].
  rewrite PTree.gso by exact Away.
  rewrite PTree.gempty. destruct (PTree.get pid (processes (host_of s))) as [p|] eqn:At; [|reflexivity].
  destruct (All _ _ At) as [Parent|[Same _]]; [|contradiction]. exfalso. apply (proj1 (Empty pid)). now exists p.
Qed.
