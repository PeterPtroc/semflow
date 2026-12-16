From Coq Require Import Arith Bool Lia List PArith ZArith.
From compcert Require Import Integers Maps.
From SemFlow Require Import ProcessCore ProcessSleep ProductionAfterChildren ProductionExecution
  ProductionLedgerSlice ProductionMainChildren ProductionMainTrace ProductionMonitor ProductionQuiet
  ProductionRootKernel ProductionRuntimeInvariant ProductionRejection ProductionSingleProcessSafety
  ProductionSoloSafety ProductionSoloView.
From SemFlow Require Observation ProductionComposition ProductionDiagnostics.
Import ListNotations.
Local Open Scope nat_scope.

Definition without_fork event := match event with
  | KernelEvent (ProcessAction _ (Forked _)) => False | _ => True end.

Local Lemma solo_without_fork program call s event after :
  production_step program linux s event after -> without_fork event ->
  only_root_process call s -> only_root_process call after.
Proof.
  intros Step NoFork Only.
  set (ledger := (match mapping (host_of s) with
    | Some v => [Observation.resource Observation.SharedMapping (Pos.to_nat (shared_block v))]
    | None => [] end) ++ (match semaphore_set (host_of s) with
    | Some (sid,_) => [Observation.resource Observation.SemaphoreSet (Z.to_nat (Int.unsigned sid))]
    | None => [] end)).
  assert (Frame : ipc_registered (root_pid call) ledger (host_of s)).
  { constructor.
    - intros pid p Ne At. contradiction (Ne (Only _ _ At)).
    - intros sid sem SetAt. unfold ledger. apply in_or_app. right. rewrite SetAt. now left.
    - intros v At. unfold ledger. apply in_or_app. left. rewrite At. now left. }
  assert (Free : forall pid, ~ In (Observation.resource Observation.ChildProcess pid) ledger).
  { intros pid Listed. unfold ledger in Listed. apply in_app_or in Listed as [Left|Right].
    - destruct (mapping _) in Left; simpl in Left; intuition discriminate.
    - destruct (semaphore_set _) as [[a b]|] in Right; simpl in Right; intuition discriminate. }
  intros pid p Found. destruct (Pos.eq_dec pid (root_pid call)) as [E|Ne]; [exact E|].
  destruct event as [op| | |].
  - inversion Step as [before e next Timed| | |]; subst.
    pose proof (ProductionRuntimeInvariant.ipc_registered_timed _ _ _ _ _ _ Timed
      (ProductionRuntimeInvariant.ipc_registered_runtime_for _ _ _ _ Frame)) as Kept.
    pose proof (registered_child _ _ _ Kept pid p Ne Found) as Listed.
    apply in_app_or in Listed as [Old|New]; [contradiction (Free _ Old)|].
    destruct op as [|who action| |]; try contradiction. destruct action; cbn [without_fork] in NoFork; simpl in New; try contradiction; (destruct New as [Bad|Bad]; [discriminate Bad|contradiction]).
  - exact (False_rect _ (Free _ (registered_child _ _ _ (registered_slice_step _ _ _ _ _ _ _ Step I Frame) pid p Ne Found))).
  - exact (False_rect _ (Free _ (registered_child _ _ _ (registered_slice_step _ _ _ _ _ _ _ Step I Frame) pid p Ne Found))).
  - exact (False_rect _ (Free _ (registered_child _ _ _ (registered_slice_step _ _ _ _ _ _ _ Step I Frame) pid p Ne Found))).
Qed.

Lemma sole_root_interval program call run lo hi :
  execution program linux call run -> only_root_process call (at_state run lo) ->
  (forall j event, lo <= j < hi -> action_at run j = Some event -> without_fork event) ->
  forall n, lo <= n <= hi -> only_root_process call (at_state run n).
Proof.
  intros Exec Only Quiet n [First End]. induction First as [|i First IH]; [exact Only|].
  pose proof (proj2 Exec i) as Step. specialize (IH ltac:(lia)). destruct (action_at run i) as [event|] eqn:Act.
  - exact (solo_without_fork _ _ _ _ _ (proj2 Step) (Quiet i event ltac:(lia) Act) IH).
  - now rewrite (proj1 Step).
Qed.

Local Lemma solo_ordinary call run lo hi j event : root_moves call run lo hi -> lo <= j < hi ->
  action_at run j = Some event -> without_fork event.
Proof. intros Moves Time Act. destruct (Moves j Time) as [E|E]; rewrite E in Act; injection Act as <-; exact I. Qed.

Local Lemma solo_stable event : no_new event -> without_fork event.
Proof. destruct event as [[|pid op| |]| | |]; try exact (fun _ => I). destruct op; try exact (fun _ => I). discriminate. Qed.

Lemma startup_only program call run start : execution program linux call run -> startup call run start ->
  forall i, 0 <= i <= start -> only_root_process call (at_state run i).
Proof.
  intros Exec (a & b & c & base & sid & sem & Order & Later & Ledger & Map & Create & Configure & A & B & C).
  assert (Empty : forall i, i <= a -> only_root_process call (at_state run i)).
  { intros i Time. refine (proj1 (no_ipc_state_shape call (at_state run i) _)).
    intros r Listed Kind. apply (Ledger r); [|exact Kind].
    destruct (linux_run_acquisition_suffix _ _ _ _ i a Exec Time) as [rest App]. rewrite App. apply in_or_app. left.
    apply in_app_or in Listed as [Found|Live]; [exact Found|].
    eapply linux_reachable_registers_live_ipc; [exact (execution_reaches_states _ _ _ _ Exec i)|exact Live|exact Kind]. }
  intros i Range. destruct (Nat.le_ge_cases i a) as [Before|After]; [exact (Empty i Before)|].
  eapply (sole_root_interval program call run a start Exec (Empty a ltac:(lia))); [|lia].
  intros z event Time Act. destruct (Nat.eq_dec z a) as [->|Na]; [rewrite Map in Act; injection Act as <-; exact I|].
  destruct (lt_eq_lt_dec z b) as [[Lt| ->]|Gt].
  - eapply (solo_ordinary _ _ _ _ z); [exact A|lia|exact Act].
  - rewrite Create in Act. injection Act as <-. exact I.
  - destruct (lt_eq_lt_dec z c) as [[Earlier| ->]|Late].
    + eapply (solo_ordinary _ _ _ _ z); [exact B|lia|exact Act].
    + rewrite Configure in Act. injection Act as <-. exact I.
    + eapply (solo_ordinary _ _ _ _ z); [exact C|lia|exact Act].
Qed.

Lemma cleanup_only program call run last u finish :
  execution program linux call run -> only_root_process call (at_state run last) ->
  action_at run u = Some (KernelEvent (ProcessAction (root_pid call) SemaphoreRemoved)) ->
  cleanup_span points call run last u (at_state run finish) ->
  forall n, last <= n <= finish -> only_root_process call (at_state run n).
Proof.
  intros Exec Only Remove ((t & Time & Quiet & Eq & Adj & Moves) & _ & _ & Ledger).
  apply (sole_root_interval _ _ _ _ _ Exec Only). intros z event Bound Act.
  destruct (Nat.lt_ge_cases z t) as [Early|Late].
  - exact (solo_stable _ (stable_ledger_slice _ _ _ _ last t Exec Eq z event ltac:(lia) Act)).
  - destruct (lt_eq_lt_dec z u) as [[Lt| ->]|Gt].
    + eapply (solo_ordinary _ _ _ _ z); [exact Moves|lia|exact Act].
    + rewrite Remove in Act. injection Act as <-. exact I.
    + exact (solo_stable _ (stable_ledger_slice _ _ _ _ (S u) finish Exec Ledger z event ltac:(lia) Act)).
Qed.
