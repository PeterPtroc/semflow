From Coq Require Import Arith Bool Lia List PArith ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionAfterChildren ProductionExecution
  ProductionExecutionTimeline ProductionLedgerSlice ProductionMainChildren ProductionMainTrace ProductionMonitor
  ProductionRootKernel ProductionRuntimeInvariant ProductionRejection ProductionTimeline.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics.
Import ListNotations.
Local Open Scope nat_scope.

Lemma private_sample : respects_view points.
Proof.
  intros before pid after Same. unfold points. destruct (semaphore_set _); [|reflexivity].
  unfold active_points. now rewrite Same,Nat.ltb_irrefl,andb_false_r.
Qed.

Definition idle_host w := semaphore_set w = None \/ locked w = false.
Definition setup_action event := match event with
  | CStep | Mapped _ _ | SemaphoreCreated _ | SemaphoreConfigured _ | SemaphoreRemoved => True
  | _ => False end.
Definition setup_timer op := match op with
  | Tick => True | ProcessAction _ event => setup_action event | _ => False end.

Local Lemma idle_timer rt op after :
  timed_step MmapGuard.linux_step rt op after -> setup_timer op ->
  idle_host (timed_process_host rt) -> idle_host (timed_process_host after).
Proof.
  destruct 1 as [w t r future Later|w t r event pid next Free (program & Link & Step)| |];
    cbn [setup_timer timed_process_host]; intros Kind Idle; try contradiction; [exact Idle|].
  destruct Step as [w reduced caller p st synced op l region Found Running Import Move Export].
  inversion Move; subst; cbn [setup_action] in Kind; try contradiction; try exact Idle; right; reflexivity.
Qed.

Local Lemma idle_step program s op after :
  production_step program linux s (KernelEvent op) after -> setup_timer op ->
  idle_host (host_of s) -> idle_host (host_of after).
Proof.
  intros Move Kind Idle. inversion Move as [before event next Step| | |]; subst.
  unfold runtime_for in Step. destruct (uses_shared_view s (timed_actor op));
    exact (idle_timer _ _ _ Step Kind Idle).
Qed.

Lemma setup_silent program call run lo hi :
  execution program linux call run -> lo <= hi -> idle_host (host_of (at_state run lo)) ->
  (forall z, lo <= z < hi -> exists op, action_at run z = Some (KernelEvent op) /\ setup_timer op) ->
  timeline (at_state run hi) = timeline (at_state run lo).
Proof.
  intros Exec Bound Idle Steps. cut (idle_host (host_of (at_state run hi)) /\
    timeline (at_state run hi) = timeline (at_state run lo)); [intros [_ E]; exact E|].
  induction Bound as [|i Bound IH]; [now split|].
  destruct (IH ltac:(intros z Z; apply Steps; lia)) as [Before Eq].
  destruct (Steps i ltac:(lia)) as (op & Act & Kind).
  pose proof (proj2 Exec i) as Move. rewrite Act in Move. split; [exact (idle_step _ _ _ _ (proj2 Move) Kind Before)|].
  rewrite (step_timeline _ _ _ _ _ Exec),Eq. unfold kernel_sample. rewrite Act.
  destruct op as [|pid event| |]; try contradiction; [apply app_nil_r|].
  unfold points. unfold idle_host,host_of in Before.
  destruct (semaphore_set _) eqn:Sem; [|apply app_nil_r].
  destruct Before as [E|E]; [discriminate E|]. destruct event; try contradiction; try apply app_nil_r.
  unfold active_points. rewrite E. apply app_nil_r.
Qed.

Lemma absent_silent program call run lo hi :
  execution program linux call run -> lo <= hi ->
  (forall i, lo <= i < hi -> semaphore_set (host_of (at_state run i)) = None) ->
  timeline (at_state run hi) = timeline (at_state run lo).
Proof.
  intros Exec Bound. induction Bound as [|i Bound IH]; [reflexivity|]. intro Empty.
  rewrite (step_timeline _ _ _ _ _ Exec),IH by (intros z Z; apply Empty; lia).
  pose proof (Empty i ltac:(lia)) as Sem. unfold kernel_sample.
  destruct (action_at run i) as [[op| | |]|]; try apply app_nil_r.
  unfold host_of in Sem. destruct op; unfold points; rewrite ?Sem; apply app_nil_r.
Qed.

Local Lemma ordinary_setup call run lo hi z : root_moves call run lo hi -> lo <= z < hi ->
  exists op, action_at run z = Some (KernelEvent op) /\ setup_timer op.
Proof. intros Moves Time. destruct (Moves z Time) as [Act|Act]; eexists; exact (conj Act I). Qed.

Theorem startup_silent program call run start : execution program linux call run ->
  startup call run start -> timeline (at_state run start) = [].
Proof.
  intros Exec (a & b & c & base & sid & sem & Order & Later & Ledger & Map & Create & Configure & A & B & C).
  assert (Empty : forall i, i <= a -> semaphore_set (host_of (at_state run i)) = None).
  { intros i Time. refine (proj2 (proj2 (no_ipc_state_shape call (at_state run i) _))).
    intros r Listed Kind. apply (Ledger r); [|exact Kind].
    destruct (linux_run_acquisition_suffix _ _ _ _ i a Exec Time) as [rest App]. rewrite App. apply in_or_app. left.
    apply in_app_or in Listed as [Found|Live]; [exact Found|].
    eapply linux_reachable_registers_live_ipc; [exact (execution_reaches_states _ _ _ _ Exec i)|exact Live|exact Kind]. }
  rewrite (setup_silent _ _ _ a start Exec ltac:(lia) (or_introl (Empty a ltac:(lia)))).
  - rewrite (absent_silent _ _ _ 0 a Exec ltac:(lia) ltac:(intros i T; apply Empty; lia)),
      (execution_timeline _ _ _ _ _ Exec). reflexivity.
  - intros z Time. destruct (Nat.eq_dec z a) as [->|Na]; [eexists;exact (conj Map I)|].
    destruct (lt_eq_lt_dec z b) as [[Lt| ->]|Gt].
    + eapply ordinary_setup; [exact A|lia].
    + eexists; exact (conj Create I).
    + destruct (lt_eq_lt_dec z c) as [[Before| ->]|After].
      * eapply ordinary_setup; [exact B|lia].
      * eexists; exact (conj Configure I).
      * eapply ordinary_setup; [exact C|lia].
Qed.

Theorem cleanup_silent program call run last u finish :
  execution program linux call run -> u < finish ->
  action_at run u = Some (KernelEvent (ProcessAction (root_pid call) SemaphoreRemoved)) ->
  cleanup_span points call run last u (at_state run finish) -> locked (host_of (at_state run last)) = false ->
  timeline (at_state run finish) = timeline (at_state run last).
Proof.
  intros Exec End Remove ((t & Time & Quiet & _ & Adj & Moves) & (ep & st & Only) & Empty & Ledger) Free.
  assert (NoIPC : forall i, S u <= i < finish -> semaphore_set (host_of (at_state run i)) = None).
  { intros i At. refine (proj2 (no_new_children_or_set points program call run (S u) finish Exec
      (stable_ledger_slice points program call run (S u) finish Exec Ledger) _ Empty i ltac:(lia))).
    intros pid p Found. exact (proj1 (ProductionRootKernel.only_running_root _ _ _ _ _ _ Only Found)). }
  rewrite (absent_silent _ _ _ _ _ Exec End NoIPC).
  assert (Idle : idle_host (host_of (at_state run t))) by (right; unfold locked in *; now rewrite Adj).
  rewrite (setup_silent _ _ _ t (S u) Exec ltac:(lia) Idle); [exact (Quiet private_sample)|].
  intros z Z. destruct (Nat.eq_dec z u) as [->|Other]; [eexists;exact (conj Remove I)|].
  eapply ordinary_setup; [exact Moves|lia].
Qed.
