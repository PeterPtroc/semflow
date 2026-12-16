From SemFlow Require Import ProductionCommitSpan ProductionPrivateSteps.
From Coq Require Import Lia List PArith ZArith.
From compcert Require Import AST Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProcessSleep ProductionControl ProductionDelayControl
  ProductionExecution ProductionPeer ProductionRootKernel ProductionWorkerBound.
From SemFlow Require MmapGuard ProcessLinuxFile ProcessWritev ProductionComposition ProductionDiagnostics
  SharedProjection WorkerDelay.

Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.

Definition timer_at pid parent ep b base k slot te ticket s :=
  exists old current archived,
    current_process s pid = Some (process parent ep (Running (sleep_request k slot te archived))) /\
    PTree.get pid (pending_sleeps (runtime s)) = ticket /\
    visible_mapping s (Some pid) = Some (shared_view b current) /\ length old = length current /\
    import_shared (Some (shared_view b old)) base = Some archived.

Lemma timer_peer points program pid parent ep b base k slot te ticket s event s' :
  timer_at pid parent ep b base k slot te ticket s -> production_step program (linux points) s event s' ->
  event_process event <> Some pid -> timer_at pid parent ep b base k slot te ticket s'.
Proof.
  intros (old & current & m & Found & Idle & Map & Size & Import) Step Other.
  destruct (linux_step_frames_running_peer _ _ _ _ _ _ _ _ Step Other Found eq_refl) as (At & Sleeps).
  destruct (linux_step_frames_peer_backing _ _ _ _ _ _ _ _ Step Other Found eq_refl b current Map) as (next & View & Len).
  exists old, next, m. rewrite Sleeps. exact (conj At (conj Idle (conj View (conj (eq_trans Size Len) Import)))).
Qed.

Local Lemma selected_timer points program s pid parent ep k slot te archived event after :
  current_process s pid = Some (process parent ep (Running (sleep_request k slot te archived))) ->
  uses_shared_view s (Some pid) = true -> production_step program (linux points) s event after ->
  event_process event = Some pid -> event <> SigkillDelivered pid ->
  exists op next, event = KernelEvent op /\ timed_actor op = Some pid /\
    timed_step MmapGuard.linux_step (runtime s) op next /\ after = project_kernel (linux points) s op next.
Proof.
  intros Found Visible Step Selected Healthy.
  destruct Step as [s op next Timed | s file next file' result Open Write |
    s after who reply pr ef args ret cc operands c m Present At Free Clock External |
    s who pr source Signal Other Present Parent At].
  - change (timed_actor op = Some pid) in Selected. rewrite Selected in Timed.
    unfold runtime_for in Timed. rewrite Visible in Timed. exists op, next. auto.
  - cbn [event_process] in Selected. injection Selected as Owner. rewrite Owner in Write.
    unfold runtime_for in Write. rewrite Visible in Write. unfold current_process, host_of in Found.
    inversion Write as [|w now sleeps out pr src synced answer dest bytes region Free Present At Import Call Export]; subst.
    match goal with Eq : timed_host _ _ _ = runtime s |- _ => rewrite <- Eq in Found end.
    cbn [timed_process_host] in Found. rewrite Found in Present. injection Present as <-.
    injection At as <-. inversion Call.
  - cbn [event_process] in Selected. injection Selected as ->. exfalso.
    eapply linux_external_excludes_timed_control; [|exact External]. intros proc source Here Run.
    rewrite Found in Here. injection Here as <-. injection Run as <-. right. left. reflexivity.
  - exfalso. apply Healthy. cbn [event_process] in Selected. injection Selected as ->. reflexivity.
Qed.

Definition run_time run n := monotonic_now (runtime (at_state run n)).

(* A ticket fixes the continuation and the copied duration. The shared
   bytes, unlike the private request, can change while the caller waits. *)
Definition timer_effect pid parent ep b base k slot te ticket s event after :=
  exists bytes fresh, import_shared (Some (shared_view b bytes)) base = Some fresh /\
  match ticket with
  | None => exists req, event = KernelEvent (EnteredSleep pid) /\
      enter_sleep (monotonic_now (runtime s)) (sleep_request k slot te fresh) req /\
      timer_at pid parent ep b base k slot te (Some req) after
  | Some req => exists wake next archived, event = KernelEvent (LeftSleep pid wake) /\
      wake_sleep (process parent ep (Running (sleep_request k slot te archived))) req
        (monotonic_now (runtime s)) fresh wake next /\
      (forall v c out, next = Returnstate v c out -> import_shared (Some (shared_view b bytes)) out = Some out ->
        at_control pid parent ep b out (Returnstate v c) after)
  end.

Lemma timer_step points program pid parent ep b base k slot te ticket s event after :
  timer_at pid parent ep b base k slot te ticket s -> production_step program (linux points) s event after ->
  event_process event = Some pid -> event <> SigkillDelivered pid -> timer_effect pid parent ep b base k slot te ticket s event after.
Proof.
  intros (old & current & m & Found & Idle & Map & Size & Import) Step Selected Clean.
  pose proof Map as View. unfold visible_mapping in Map.
  destruct (uses_shared_view s (Some pid)) eqn:Uses; [|discriminate].
  destruct (selected_timer _ _ _ _ _ _ _ _ _ _ _ _ Found Uses Step Selected Clean) as (op & next & -> & Actor & Timed & ->).
  destruct (SharedProjection.import_new_backing b old current base m Size Import) as (fresh & Direct & Refresh).
  exists current, fresh. split; [exact Direct|]. unfold current_process, host_of in Found. unfold host_of in Map.
  remember (runtime s) as rt eqn:Runtime in *.
  destruct Timed as [w now sleeps future Advance | w now sleeps kind who w' Free Move |
    w now sleeps who pr src synced req Free Present At Read Enter |
    w now sleeps who pr src synced req wake out region Waiting Present At Read Wake Export];
    try discriminate Actor; injection Actor as ->;
    cbn [timed_process_host pending_sleeps monotonic_now] in Found, Idle, Map |- *.
  - destruct Move as (linked & Link & Move). inversion Move as [h h' pid' pr src synced action l region Present At Read Reduced Export]; subst.
    rewrite Found in Present. injection Present as <-. injection At as <-.
    pose proof (ProductionRootKernel.has_kernel_control _ _ _ _ _ _ _ _ Reduced) as Control.
    simpl in Control. intuition discriminate.
  - rewrite Free in Idle. subst ticket. rewrite Found in Present. injection Present as <-. injection At as <-.
    change (import_shared (mapping w) m = Some synced) in Read. rewrite Map, Refresh in Read. injection Read as <-.
    exists req. split; [reflexivity|]. split; [exact Enter|].
    set (r := timed_host w now (PTree.set pid req sleeps)).
    assert (Frame : backing_frame (visible_mapping s (Some pid)) (mapping (timed_process_host r))).
    { rewrite View. cbn [r timed_process_host]. rewrite Map. apply ProductionPeer.backing_refl. }
    destruct (ProductionPeer.merge_frame s (Some pid) r pid _ _ Frame Found eq_refl b current View)
      as (bytes & Visible & Len).
    exists old, bytes, m. refine (conj Found (conj _ (conj Visible (conj (eq_trans Size Len) Import)))). apply PTree.gss.
  - rewrite Waiting in Idle. subst ticket. rewrite Found in Present. injection Present as <-. injection At as <-.
    change (import_shared (mapping w) m = Some synced) in Read. rewrite Map, Refresh in Read. injection Read as <-.
    exists wake, out, m. split; [reflexivity|]. split; [exact Wake|]. intros v c result -> Sync.
    cbn [state_mem] in Export. rewrite Map, (shared_snapshot_round_trip _ _ _ Sync) in Export. injection Export as <-.
    exists current, current, result. split; [apply PTree.gss|]. split; [apply PTree.grs|].
    split; [|now split].
    pose proof (resumed_visible (linux points) s pid (process parent ep (Running (sleep_request k slot te m)))
      (Returnstate v c result) b current Uses) as Visible.
    unfold ProductionOrdinary.ordinary_resume, runtime_for in Visible. rewrite Uses, <- Runtime in Visible. exact Visible.
Qed.

Theorem deadline_timer_step points program call run n stop pid parent ep b base k slot te ticket :
  execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> private_deadline run pid stop ->
  (~ running_at pid (at_state run stop) \/ forall s, timer_at pid parent ep b base k slot te ticket s ->
    match ticket with None => can_replay s pid | Some req => stack_ticket req /\ sleep_replay s pid req end) -> timer_at pid parent ep b base k slot te ticket (at_state run n) ->
  exists j event, (n <= j < stop)%nat /\ not_selected run pid n j /\ action_at run j = Some event /\
    timer_effect pid parent ep b base k slot te ticket (at_state run j) event (at_state run (S j)).
Proof.
  intros Exec Healthy Time End Ticket Start.
  destruct (deadline_selection _ _ _ _ _ _ _ _ Exec Time End Start
    (timer_peer points program pid parent ep b base k slot te ticket)
    ltac:(intros s (old & current & m & Found & _); eexists _, _; exact (conj Found eq_refl)))
    as (j & event & Order & Wait & At & Action & Actor & Step & Limit).
  pose proof (timer_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ At Step Actor
    ltac:(intro Bad; subst event; apply Healthy; exists j,(SigkillDelivered pid); exact (conj Action I))) as Effect.
  exists j,event. split; [split; [lia|]|exact (conj Wait (conj Action Effect))].
  destruct (Nat.eq_dec j stop) as [Eq|Other]; [|lia].
  pose proof At as (old & current & m & Found & Pending & _).
  destruct Ticket as [Gone|Stack].
  { subst j. exfalso. apply Gone. eexists _,_. exact (conj Found eq_refl). }
  specialize (Stack _ At). apply Limit. destruct Effect as (bytes & fresh & Import & Kind).
  destruct ticket; [destruct Kind as (wake & next & archived & -> & _)|destruct Kind as (req & -> & _); exact Stack].
  intros req Lookup. rewrite Lookup in Pending. injection Pending as ->. exact Stack.
Qed.

Theorem bounded_timer_step points program call run n stop pid parent ep b base k slot te ticket :
  execution program (linux points) call run -> ProductionComposition.fault_free run ->
  (n <= stop)%nat -> ~ running_at pid (at_state run stop) -> timer_at pid parent ep b base k slot te ticket (at_state run n) ->
  exists j event, (n <= j < stop)%nat /\ not_selected run pid n j /\ action_at run j = Some event /\
    timer_effect pid parent ep b base k slot te ticket (at_state run j) event (at_state run (S j)).
Proof. intros E H T D. exact (deadline_timer_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E H T (or_introl D) (or_introl D)). Qed.
