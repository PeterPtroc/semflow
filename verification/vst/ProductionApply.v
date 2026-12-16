From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_base juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ClightControl MainReapReturn ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionFairSemop ProductionParent ProductionPrivateSteps ProductionSemop ProductionStartupFrame ProductionWorkerBound ProductionWorkerIdentity SysV.
From SemFlow Require ProductionWaitReturn Ipc IpcApply ProductionComposition ProductionDiagnostics ProgramLink SemopMemory SemopOracle.

Local Transparent mpred Nveric Sveric.
Local Notation linux := ProductionDiagnostics.linux_integration.

Theorem deadline_errno_path points program call run n stop pid parent ep b base c d P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> refresh_guard b base P ->
  errno_control_path (globalenv program) ep P c d -> at_control pid parent ep b base c (at_state run n) ->
  exists j, (n <= j <= stop)%nat /\ private_span run pid n j /\ at_control pid parent ep b base d (at_state run j).
Proof.
  intros Linked Exec Healthy Time End Guard Path. revert n Time.
  induction Path as [c|c mid d Step Tail IH]; intros n Time Start.
  - exists n. split; [|split; [intros j e B; lia|exact Start]]. lia.
  - assert (Progress : exists j, (n <= j < stop)%nat /\ private_span run pid n (S j) /\ at_control pid parent ep b base mid (at_state run (S j))).
    { destruct Step as [c mid LocalStep|k].
      - exact (deadline_private_step _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start
          (guarded_source _ _ _ _ _ _ _ _ P Guard LocalStep) (guarded_private_step program (linux points) pid parent ep b base c mid P Guard LocalStep)).
      - destruct (deadline_identity_reply _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End
          (errno_reply _ pid parent ep k) Start) as (j & Later & _ & Next). exists j. exact (conj Later Next). }
    destruct Progress as (j & Later & L & Next). destruct (IH (S j) (proj2 Later) Next) as (t & Order & R & At).
    exists t. split; [lia|exact (conj (span_join _ _ _ _ _ L R) At)].
Qed.

Theorem bounded_errno_path points program call run n stop pid parent ep b base c d P :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> refresh_guard b base P ->
  errno_control_path (globalenv program) ep P c d -> at_control pid parent ep b base c (at_state run n) ->
  exists j, (n <= j < stop)%nat /\ private_span run pid n j /\ at_control pid parent ep b base d (at_state run j).
Proof. 
  intros L E H T D G Path A.
  destruct (deadline_errno_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) G Path A) as (j & B & Span & At).
  assert (j <> stop) by (intro Eq; subst j; apply D; eapply control_running; exact At).
  exists j. split; [lia|exact (conj Span At)].
 Qed.

(* Both schedulers have a cutoff for interruptions. The cut predicate
   additionally tracks the observed lifetime when the caller is a worker. *)
Theorem retry_to_commit program run start pid parent eb eo b k sid slot batch P (cut post : nat -> Prop) limit :
  let ep := Vptr eb eo in let ptr := Vptr slot Ptrofs.zero in
  ProgramLink.linked = Some program -> eb <> b -> is_call_cont k ->
  (forall n base te, (start <= n)%nat -> private_span run pid start n -> cut n -> Mem.valid_block (m_dry base) b ->
    (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
    at_control pid parent ep b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
    exists j result after, (n <= j)%nat /\ (result = Committed -> post j) /\ (result = Interrupted -> cut (S j) /\ (j < limit)%nat) /\
      batch_event run j pid sid batch result /\ not_selected run pid n j /\
      visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid) /\
      (result = Committed \/ (result = Interrupted /\ Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg 4))) /\
      Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (semop_reply k te result) (at_state run (S j))) ->
  (forall n base c d G, cut n -> refresh_guard b base G -> errno_control_path (globalenv program) ep G c d ->
    at_control pid parent ep b base c (at_state run n) -> exists t, (n <= t)%nat /\ cut t /\ private_span run pid n t /\
      at_control pid parent ep b base d (at_state run t)) ->
  forall n base te, (start <= n)%nat -> private_span run pid start n -> cut n -> Mem.valid_block (m_dry base) b ->
  IpcApply.apply_operands te sid ptr (Zlength batch) ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j after regs, (n <= j)%nat /\ post j /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    IpcApply.apply_operands regs sid ptr (Zlength batch) /\
    at_control pid parent ep b (m_dry after) (semop_reply k regs Committed) (at_state run (S j)).
Proof.
  intros ep ptr Linked Err Caller Request Resume n base te Since Prefix Time Live Params Owned Start.
  remember (limit - n)%nat as fuel. revert n base te Since Prefix Time Live Params Owned Start Heqfuel.
  induction fuel as [fuel IH] using lt_wf_ind. intros n base te Since Prefix Time Live Params Owned Start Budget.
  destruct (Request n base te Since Prefix Time Live Owned Start)
    as (j & result & after & Bounds & Limit & Early & Event & Wait & Same & Result & Valid & Frame & At).
  destruct Result as [-> | [-> Load]].
  { exists j,after,te. exact (conj Bounds (conj (Limit eq_refl) (conj Event (conj (span_wait _ _ _ _ Wait)
      (conj Valid (conj Frame (conj Params At))))))). }
  destruct (Early eq_refl) as [Bound InterruptedAt].
  set (r := Int.repr (SemopOracle.semop_code Interrupted)).
  assert (Guard : refresh_guard b (m_dry after) (IpcApply.apply_guard ep r (Int.repr 4))).
  { intros bytes m Import Failed. change (Mem.load Mint32 m eb (Ptrofs.unsigned eo) = Some (int_arg 4)).
    now rewrite (Mem.load_storebytes_other _ _ _ _ _ Import Mint32 eb _ (or_introl Err)). }
  destruct (IpcApply.apply_reply_path program ep k te sid ptr (Zlength batch) r (Int.repr 4) Linked Caller I Params)
    as (next & Path & Route).
  destruct (Resume _ _ _ _ _ Bound Guard Path At)
    as (t & Order & BoundT & Reply & Next).
  change (exists te', IpcApply.apply_operands te' sid ptr (Zlength batch) /\
    next = semop_request k te' sid slot batch) in Route.
  destruct Route as (te' & Params' & ->).
  assert (Attempt : private_span run pid n (S j)).
  { intros h e B A Sel. destruct (Nat.eq_dec h j) as [->|Ne].
    - split; [right; exists batch; destruct Event as (Eq & v & a & _ & _ & _ & Replay); split; [congruence|exact Replay]|exact Same].
    - contradiction (Wait h e ltac:(lia) A Sel). }
  destruct (IH (limit - t)%nat ltac:(lia) t after te' ltac:(lia)
    (span_join _ _ _ _ _ Prefix (span_join _ _ _ _ _ Attempt Reply)) BoundT Valid Params' Frame Next eq_refl)
    as (u & final & regs & Later & Finish & Commit & Retry & Post).
  exists u,final,regs. split; [lia|]. exact (conj Finish (conj Commit
    (conj (span_join _ _ _ _ _ Attempt (span_join _ _ _ _ _ Reply Retry)) Post))).
Qed.

Theorem apply_retry_induction program run start pid parent eb eo b k sid slot batch P (cut : nat -> Prop) limit :
  let ep := Vptr eb eo in let ptr := Vptr slot Ptrofs.zero in
  ProgramLink.linked = Some program -> eb <> b -> is_call_cont k ->
  (forall n base te, (start <= n)%nat -> private_span run pid start n -> cut n -> Mem.valid_block (m_dry base) b ->
    (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
    at_control pid parent ep b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
    exists j result after, (n <= j)%nat /\ cut (S j) /\ (result = Interrupted -> (j < limit)%nat) /\
      batch_event run j pid sid batch result /\ not_selected run pid n j /\
      visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid) /\
      (result = Committed \/ (result = Interrupted /\ Mem.load Mint32 (m_dry after) eb (Ptrofs.unsigned eo) = Some (int_arg 4))) /\
      Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (semop_reply k te result) (at_state run (S j))) ->
  (forall n base c d G, cut n -> refresh_guard b base G -> errno_control_path (globalenv program) ep G c d ->
    at_control pid parent ep b base c (at_state run n) -> exists t, (n <= t)%nat /\ cut t /\ private_span run pid n t /\
      at_control pid parent ep b base d (at_state run t)) ->
  forall n base te, (start <= n)%nat -> private_span run pid start n -> cut n -> Mem.valid_block (m_dry base) b ->
  IpcApply.apply_operands te sid ptr (Zlength batch) ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j t after, (n <= j < t)%nat /\ cut t /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep ptr Linked Err Caller Request Resume n base te Since Prefix Time Live Params Owned Start.
  destruct (retry_to_commit program run start pid parent eb eo b k sid slot batch P cut (fun j => cut (S j)) limit
    Linked Err Caller ltac:(intros u stack temps U Before C V F A;
      destruct (Request u stack temps U Before C V F A) as (j & result & after & B & D & Early & Rest);
      exists j,result,after; exact (conj B (conj (fun _ => D) (conj (fun Eq => conj D (Early Eq)) Rest))))
    Resume n base te Since Prefix Time Live Params Owned Start)
    as (j & after & regs & Bounds & Limit & Event & Left & Valid & Frame & Operands & At).
  - set (r := Int.repr (SemopOracle.semop_code Committed)).
    assert (Guard : refresh_guard b (m_dry after) (IpcApply.apply_guard ep r (Int.repr 4))).
    { intros bytes m Import Failed. discriminate Failed. }
    destruct (IpcApply.apply_reply_path program ep k regs sid ptr (Zlength batch) r (Int.repr 4) Linked Caller I Operands)
      as (next & Path & Route).
    destruct (Resume _ _ _ _ _ Limit Guard Path At) as (t & Order & BoundT & Reply & Next).
    change (next = Returnstate (Vint Int.zero) k) in Route. subst next. exists j,t,after.
    split; [lia|]. exact (conj BoundT (conj Event (conj Left (conj Reply (conj Valid (conj Frame Next)))))).
Qed.

Lemma deadline_action_running program ext call run j pid op : execution program ext call run ->
  action_at run j = Some (KernelEvent (ProcessAction pid op)) -> running_at pid (at_state run j).
Proof.
  intros Exec Event. pose proof (proj2 Exec j) as Step. rewrite Event in Step. destruct Step as [_ Move].
  inversion Move; subst. match goal with H : timed_step _ _ _ _ |- _ => inversion H; subst end.
  match goal with H : production_fragment_step _ _ _ _ _ |- _ => destruct H as (prog & _ & Schedule) end.
  inversion Schedule as [w w' self p orig fresh ev l region Found Live Import Reduction Export]; subst.
  exists p,orig. split; [|exact Live].
  match goal with H : timed_host _ _ _ = runtime_for _ _ |- _ =>
    apply (f_equal timed_process_host) in H; cbn [timed_process_host] in H; rewrite H in Found end.
  unfold runtime_for in Found. destruct uses_shared_view in Found; exact Found.
Qed.

(* A successful semop is visible to peers before the caller can take
   even its first return step. Obtain that step only under a later cut. *)
Definition after_commit run pid j (Q : nat -> Prop) := forall limit,
  (j < limit)%nat -> private_deadline run pid limit -> exists t,
  (j < t <= limit)%nat /\ private_span run pid (S j) t /\ Q t.

Theorem deadline_apply_loop points program call run n stop pid parent eb eo b base k te sid slot batch P :
  let ep := Vptr eb eo in let ptr := Vptr slot Ptrofs.zero in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  is_call_cont k -> IpcApply.apply_operands te sid ptr (Zlength batch) ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j, (n <= j <= stop)%nat /\ batch_event run j pid sid batch Committed /\ private_span run pid n j /\
    after_commit run pid j (fun t => exists after, Mem.valid_block (m_dry after) b /\
      (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
      at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
Proof.
  intros ep ptr Linked Exec Healthy Time End Live Slot Err Private Range Deltas Caller Params Owned Start.
  assert (Commit : exists j after regs, (n <= j)%nat /\ (j <= stop)%nat /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    IpcApply.apply_operands regs sid ptr (Zlength batch) /\
    at_control pid parent ep b (m_dry after) (semop_reply k regs Committed) (at_state run (S j))).
  { refine (retry_to_commit program run n pid parent eb eo b k sid slot batch P (fun t => (t <= stop)%nat)
      (fun j => (j <= stop)%nat) stop Linked Err Caller _ _ n base te (le_n _) ltac:(intros j e B; lia) Time Live Params Owned Start).
    - intros t jm regs _ _ Bound Valid Frame At.
      destruct (deadline_semop_attempt _ _ _ _ t stop _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Bound End Valid Slot Err
        Private Range Deltas Frame At) as (j & result & after & Bounds & Early & Post).
      exists j,result,after. split; [lia|]. split; [lia|]. split; [intros Eq; specialize (Early Eq); lia|exact Post].
    - intros t m c d G Bound Guard Path At.
      destruct (deadline_errno_path _ _ _ _ t stop _ _ _ _ _ _ _ _ Linked Exec Healthy Bound End Guard Path At)
        as (u & [Order Limit] & Rest). exists u. exact (conj Order (conj Limit Rest)). }
  destruct Commit as (j & after & regs & B & Bound & Event & Left & Valid & Frame & Operands & At).
  exists j. split; [lia|]. split; [exact Event|]. split; [exact Left|]. intros limit Later Done.
  set (r := Int.repr (SemopOracle.semop_code Committed)).
  assert (Guard : refresh_guard b (m_dry after) (IpcApply.apply_guard ep r (Int.repr 4))).
  { intros bytes m Import Failed. discriminate Failed. }
  destruct (IpcApply.apply_reply_path program ep k regs sid ptr (Zlength batch) r (Int.repr 4) Linked Caller I Operands)
    as (next & Path & Route).
  destruct (deadline_errno_path _ _ _ _ (S j) limit _ _ _ _ _ _ _ _ Linked Exec Healthy Later Done Guard Path At)
    as (t & TimeT & Reply & Next).
  change (next = Returnstate (Vint Int.zero) k) in Route. subst next. exists t. split; [lia|]. split; [exact Reply|].
  exists after. exact (conj Valid (conj Frame Next)).
Qed.

(* The bound is an observed endpoint of this worker's execution, not a
   bound on contention, on the number of signals or on peer activity. *)
Theorem bounded_apply_loop points program call run n stop pid parent eb eo b base k te sid slot batch P :
  let ep := Vptr eb eo in let ptr := Vptr slot Ptrofs.zero in
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  is_call_cont k -> IpcApply.apply_operands te sid ptr (Zlength batch) ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid parent ep b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j t after, (n <= j < t)%nat /\ (t < stop)%nat /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid parent ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros ep ptr Linked Exec Healthy Time End Live Slot Err Private Range Deltas Caller Params Owned Start.
  assert (Before : (n < stop)%nat).
  { assert (n <> stop) by (intro Eq; subst n; apply End; eapply control_running; exact Start). lia. }
  refine (apply_retry_induction program run n pid parent eb eo b k sid slot batch P (fun t => (t < stop)%nat) stop
    Linked Err Caller _ _ n base te (le_n _) ltac:(intros j e B; lia) Before Live Params Owned Start).
  - intros t jm regs _ _ Bound Valid Frame At.
    destruct (bounded_semop_attempt _ _ _ _ t stop _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Valid Slot Err
      Private Range Deltas Frame At) as (j & result & after & Bounds & Event & Wait & Same & Outcome & V & Own & Here).
    assert (S j <> stop) by (intro Eq; subst stop; apply End; eapply control_running; exact Here).
    exists j,result,after. split; [lia|]. split; [lia|]. split; [lia|].
    exact (conj Event (conj Wait (conj Same (conj Outcome (conj V (conj Own Here)))))).
  - intros t m c d G Bound Guard Path At.
    destruct (bounded_errno_path _ _ _ _ t stop _ _ _ _ _ _ _ _ Linked Exec Healthy ltac:(lia) End Guard Path At)
      as (u & [Order Limit] & Rest). exists u. exact (conj Order (conj Limit Rest)).
Qed.

Theorem fair_apply_loop points program call run n eb eo b base k te sid slot batch P :
  let pid := root_pid call in let ep := Vptr eb eo in let ptr := Vptr slot Ptrofs.zero in
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  allowed_schedule program (linux points) call run -> ProductionComposition.fault_free run ->
  private_set run pid n sid -> (Memdata.align_chunk Mint32 | Ptrofs.unsigned eo)%Z -> Mem.valid_block (m_dry base) b ->
  slot <> b -> eb <> b -> private_to b (errno_bytes eb eo * P)%logic -> Ipc.request_good batch -> Forall SemopMemory.delta_fits batch ->
  is_call_cont k -> IpcApply.apply_operands te sid ptr (Zlength batch) ->
  (batch_frame slot batch eb eo P * TT)%logic (m_phi base) ->
  at_control pid None ep b (m_dry base) (semop_request k te sid slot batch) (at_state run n) ->
  exists j t after, (n <= j < t)%nat /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid None ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t).
Proof.
  intros pid ep ptr Linked Exec [Fair [_ [limit Finite]]] Healthy Sets Align Live Slot Err Private Range Deltas Caller Params Owned Start.
  assert (Loop : exists j t after, (n <= j < t)%nat /\ True /\ batch_event run j pid sid batch Committed /\
    private_span run pid n j /\ private_span run pid (S j) t /\
    Mem.valid_block (m_dry after) b /\ (batch_frame slot batch eb eo P * TT)%logic (m_phi after) /\
    at_control pid None ep b (m_dry after) (Returnstate (Vint Int.zero) k) (at_state run t)).
  { refine (apply_retry_induction program run n pid None eb eo b k sid slot batch P (fun _ => True) limit
      Linked Err Caller _ _ n base te (le_n _) ltac:(intros j e B; lia) I Live Params Owned Start).
    - intros t jm regs Later Prefix _ Valid Frame At.
      destruct (fair_semop_attempt _ _ _ _ t eb eo b jm k regs sid slot batch P Linked Exec Fair Healthy
        (private_set_suffix _ _ _ _ _ Sets Later Prefix) Valid Align Slot Err Private Range Deltas Frame At)
        as (j & result & after & Time & Event & Post).
      exists j,result,after. refine (conj Time (conj I (conj _ (conj Event Post)))).
      intros ->. destruct (le_lt_dec limit j); [exfalso; exact (Finite j _ l (proj1 Event) I)|assumption].
    - intros t m c d G _ Guard Path At.
      destruct (ProductionWaitReturn.fair_errno_control_path _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Fair Healthy
        (fun _ _ _ _ _ _ => I) I Guard Path At) as (u & Time & Span & _ & Next).
      exists u. exact (conj Time (conj I (conj Span Next))). }
  destruct Loop as (j & t & after & Time & _ & Post). exists j,t,after. exact (conj Time Post).
Qed.
