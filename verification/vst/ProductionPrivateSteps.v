From SemFlow Require Export ProductionActionSpan ProductionCFrame.
From Coq Require Import Arith Lia PArith ZArith.
From compcert Require Import Integers Memdata AST Clight Maps Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProcessSleep ProductionControl ProductionExecution
  ProductionOrdinary ProductionParent ProductionWorkerBase SysV.
From SemFlow Require ProcessProjectionLifecycle ProcessSequential ProductionComposition ProductionDiagnostics
  ProgramLink SharedProjection.

Local Notation linux := ProductionDiagnostics.linux_integration.

Definition aligned_errno s pid := forall p eb eo, current_process s pid = Some p ->
  errno_cell p = Vptr eb eo -> Z.divide (align_chunk Mint32) (Ptrofs.unsigned eo).
Definition batch_replay s pid := forall program ext before, ProgramLink.linked = Some program ->
  replay_context s pid before -> aligned_errno s pid ->
  (forall sid values, semaphore_set (host_of s) = Some (sid, values) ->
    exists old, semaphore_set (host_of before) = Some (sid, old)) -> pid_enabled program ext pid before.
Definition sleep_replay s pid req := forall before p st, replay_context s pid before ->
  current_process before pid = Some p -> life p = Running st ->
  Z.le (began req) (monotonic_now (runtime before)) -> kernel_waiting before pid p st.

(* The owner may retry an interrupted semop. Only its own selected actions
   are constrained here. No restriction is imposed on the time between them. *)
Definition private_span run pid n u := forall j event,
  n <= j < u -> action_at run j = Some event -> event_process event = Some pid ->
  ((event = KernelEvent (ProcessAction pid CStep) /\ c_ticket (at_state run j) pid) \/
    exists batch, event = KernelEvent (ProcessAction pid (SemopEnded batch Interrupted)) /\ batch_replay (at_state run j) pid) /\
  visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid).

Lemma span_join run pid n t u : private_span run pid n t -> private_span run pid t u -> private_span run pid n u.
Proof. intros L R j e B. destruct (Nat.lt_ge_cases j t); [apply L|apply R]; lia. Qed.

Lemma span_wait run pid n u : not_selected run pid n u -> private_span run pid n u.
Proof. intros Wait j e B A Sel. contradiction (Wait j e B A Sel). Qed.

Lemma span_tick run pid n j : not_selected run pid n j ->
  action_at run j = Some (KernelEvent (ProcessAction pid CStep)) ->
  c_ticket (at_state run j) pid ->
  visible_mapping (at_state run (S j)) (Some pid) = visible_mapping (at_state run j) (Some pid) ->
  private_span run pid n (S j).
Proof.
  intros Wait Action Cert Same t e B A Sel. destruct (Nat.eq_dec t j) as [->|Ne].
  - split; [left; split; [congruence|exact Cert]|exact Same].
  - contradiction (Wait t e ltac:(lia) A Sel).
Qed.

(* A worker can take private C steps, sleep, retry and exit. Stop at
   the first selected action outside these classes, including a commit.
   No classification of that action as a kernel event is assumed. *)
(* The aliased nanosleep destination is a local of the suspended
   function. It stays in the saved environment until the wake event. *)
Definition stack_ticket req := exists dst f e te k id slot ty ofs,
  continuation req = Kcall dst f e te k /\ List.length (fn_vars f) = 1 /\
  PTree.get id e = Some (slot,ty) /\ timespec_address req = Vptr slot ofs.

Definition worker_local s event := match event with
  | KernelEvent (ProcessAction pid CStep) => c_ticket s pid
  | KernelEvent (ProcessAction _ (Exited _)) => True
  | KernelEvent (ProcessAction who (SemopEnded _ Interrupted)) => batch_replay s who
  | KernelEvent (EnteredSleep who) => can_replay s who
  | KernelEvent (LeftSleep who _) => forall req, PTree.get who (pending_sleeps (runtime s)) = Some req -> stack_ticket req /\ sleep_replay s who req
  | _ => False end.
Definition worker_boundary run pid stop := exists event,
  action_at run stop = Some event /\ event_process event = Some pid /\ ~ worker_local (at_state run stop) event.
Definition private_deadline run pid stop := ~ running_at pid (at_state run stop) \/ worker_boundary run pid stop.

Lemma commit_boundary run pid stop batch :
  action_at run stop = Some (KernelEvent (ProcessAction pid (SemopEnded batch Committed))) ->
  worker_boundary run pid stop.
Proof. intro Act. eexists. exact (conj Act (conj eq_refl (fun H => H))). Qed.

Lemma deadline_selection program ext call run n stop pid (P : ProductionState -> Prop) :
  execution program ext call run -> n <= stop -> private_deadline run pid stop -> P (at_state run n) ->
  (forall s event s', P s -> production_step program ext s event s' -> event_process event <> Some pid -> P s') ->
  (forall s, P s -> running_at pid s) ->
  exists j event, n <= j <= stop /\ not_selected run pid n j /\ P (at_state run j) /\
    action_at run j = Some event /\ event_process event = Some pid /\
    production_step program ext (at_state run j) event (at_state run (S j)) /\
    (worker_local (at_state run j) event -> j < stop).
Proof.
  intros Exec Time End Start Peer Live.
  destruct (prefix_selection _ _ _ _ _ _ _ _ Exec Time Start Peer) as [(Wait & Here)|(j & e & Bounds & Rest)].
  - destruct End as [Gone|(event & Action & Actor & Bad)]; [contradiction (Gone (Live _ Here))|].
    pose proof (proj2 Exec stop) as Step. rewrite Action in Step.
    eexists stop,_. split; [lia|]. refine (conj Wait (conj Here (conj Action (conj Actor (conj (proj2 Step) _))))).
    intro Other. contradiction (Bad Other).
  - exists j,e. destruct Rest as (Wait & Here & Act & Own & Step). split; [lia|].
    refine (conj Wait (conj Here (conj Act (conj Own (conj Step _))))). lia.
Qed.

Theorem deadline_private_step points program call run n stop pid parent ep b base c Q :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  n <= stop -> private_deadline run pid stop -> at_control pid parent ep b base c (at_state run n) ->
  source_frame program pid (at_control pid parent ep b base c) ->
  private_step program (linux points) pid (at_control pid parent ep b base c) Q ->
  exists j, n <= j < stop /\ private_span run pid n (S j) /\ Q (at_state run (S j)).
Proof.
  intros Linked Exec Healthy Time End Start Cert Contract.
  destruct (deadline_selection _ _ _ _ _ _ _ _ Exec Time End Start (at_control_peer points program _ _ _ _ _ _)
    ltac:(intros s H; eapply control_running; exact H)) as (j & event & Bounds & Wait & Here & Action & Selected & Move & Limit).
  destruct (Contract _ Here) as (p & source & next & Found & Live & Idle & Step & Post).
  assert (Clean : ~ fault_event event) by (intro Bad; apply Healthy; exists j,event; now split).
  destruct (selected_ordinary_view_step _ _ _ _ _ _ _ _ _ _ Linked Found Live Idle Step Move Selected Clean) as (-> & After).
  exists j. split; [split; [exact (proj1 Bounds)|exact (Limit (contract_ticket _ _ _ _ _ _ Linked Cert (private_step_local _ _ _ _ _ Contract) Here))]|].
  split; [apply span_tick; [exact Wait|exact Action|exact (contract_ticket _ _ _ _ _ _ Linked Cert (private_step_local _ _ _ _ _ Contract) Here)|]|now rewrite After].
  destruct Here as (old & bytes & archived & _ & _ & View & _). rewrite After, View.
  apply resumed_visible. unfold visible_mapping in View. destruct uses_shared_view; [reflexivity|discriminate View].
Qed.

Theorem bounded_private_step points program call run n stop pid parent ep b base c Q :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  n <= stop -> ~ running_at pid (at_state run stop) -> at_control pid parent ep b base c (at_state run n) ->
  source_frame program pid (at_control pid parent ep b base c) ->
  private_step program (linux points) pid (at_control pid parent ep b base c) Q ->
  exists j, n <= j < stop /\ private_span run pid n (S j) /\ Q (at_state run (S j)).
Proof. intros L E H T D. exact (deadline_private_step _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D)). Qed.

Lemma guarded_private_step program ext pid parent ep b base c d G :
  refresh_guard b base G -> guarded_step (globalenv program) G c d ->
  private_step program ext pid (at_control pid parent ep b base c) (at_control pid parent ep b base d).
Proof.
  intros Guard (Step & Source & Target) s (old & bytes & m & Found & Idle & Map & Size & Import).
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Size Import) as (fresh & Direct & Refresh).
  exists (process parent ep (Running (c m))), (c m), (d fresh). rewrite Map.
  refine (conj Found (conj eq_refl (conj Idle (conj _ _)))).
  - eapply ProcessSequential.OrdinaryViewStep with (synchronized := fresh).
    + now rewrite (proj1 (Source m)).
    + rewrite (proj2 (Source m) fresh). apply Step. exact (Guard _ _ Direct).
    + rewrite (proj1 (Target fresh)). exact (shared_snapshot_round_trip _ _ _ Refresh).
  - exists bytes,bytes,fresh. split; [apply ordinary_resume_process|]. split.
    + unfold ordinary_resume, runtime_for. cbn [project_kernel merge_runtime pending_sleeps runtime].
      destruct (uses_shared_view s (Some pid)); exact Idle.
    + split; [|now split]. apply resumed_visible. unfold visible_mapping in Map.
      destruct uses_shared_view; [reflexivity|discriminate Map].
Qed.

Theorem deadline_private_guarded_path points program call run n stop pid parent ep b base c d G :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  n <= stop -> private_deadline run pid stop -> refresh_guard b base G -> guarded_path (globalenv program) G c d ->
  at_control pid parent ep b base c (at_state run n) ->
  exists u, n <= u <= stop /\ private_span run pid n u /\ at_control pid parent ep b base d (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Guard Path. revert n Time.
  induction Path as [c|c mid d Step Tail IH]; intros n Time Start.
  - exists n. split; [lia|split; [intros j e B; lia|exact Start]].
  - destruct (deadline_private_step _ _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Healthy Time End Start
      (guarded_source _ _ _ _ _ _ _ _ G Guard Step) (guarded_private_step _ _ _ _ _ _ _ _ _ G Guard Step)) as (j & B & L & Next).
    destruct (IH (S j) (proj2 B) Next) as (t & T & R & At). exists t. split; [lia|].
    exact (conj (span_join _ _ _ _ _ L R) At).
Qed.

Theorem bounded_private_guarded_path points program call run n stop pid parent ep b base c d G :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  n <= stop -> ~ running_at pid (at_state run stop) -> refresh_guard b base G -> guarded_path (globalenv program) G c d ->
  at_control pid parent ep b base c (at_state run n) ->
  exists u, n <= u < stop /\ private_span run pid n u /\ at_control pid parent ep b base d (at_state run u).
Proof. 
  intros L E H T D Gd Path At.
  destruct (deadline_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ L E H T (or_introl D) Gd Path At)
    as (u & B & Span & Next). exists u. split; [|now split].
  assert (u <> stop) by (intro Eq; subst u; apply D; eapply control_running; exact Next). lia.
 Qed.

Theorem bounded_private_path points program call run n stop pid parent ep b base c d :
  ProgramLink.linked = Some program -> execution program (linux points) call run -> ProductionComposition.fault_free run ->
  n <= stop -> ~ running_at pid (at_state run stop) -> control_path (globalenv program) c d ->
  at_control pid parent ep b base c (at_state run n) ->
  exists u, n <= u < stop /\ private_span run pid n u /\ at_control pid parent ep b base d (at_state run u).
Proof.
  intros Linked Exec Healthy Time End Path.
  exact (bounded_private_guarded_path _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => True) Linked Exec Healthy Time End
    (fun _ _ _ => I) (control_path_guard _ _ _ _ Path)).
Qed.

