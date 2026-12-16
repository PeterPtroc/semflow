From Coq Require Import List ZArith Lia Strings.String.
From compcert Require Import AST Clight Values Memory Integers Maps.
From SemFlow Require Import ProcessCore.
From SemFlow Require WorkerDelay.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

(* This fragment covers the aliased request and remainder arguments of
   delay_ms. It copies the duration on entry and leaves the caller at its
   external Callstate until timeout, interruption, or error. *)
Record SleepRequest := sleeping {
  timespec_address : val;
  sec : Z;
  nsec : Z;
  began : Z;
  continuation : Clight.cont
}.
Definition deadline req := began req + WorkerDelay.ts_duration (sec req) (nsec req).

Definition add_byte_offset (address : val) (n : Z) : val :=
  match address with
  | Vptr b ofs => Vptr b (Ptrofs.add ofs (Ptrofs.repr n))
  | _ => Vundef
  end.
Definition read_timespec m ptr : option (Z * Z) :=
  match Mem.loadv Mint64 m ptr, Mem.loadv Mint64 m (add_byte_offset ptr 8) with
  | Some (Vlong s), Some (Vlong ns) => Some (Int64.signed s, Int64.signed ns)
  | _, _ => None
  end.

Definition write_timespec m ptr sec nsec : option mem :=
  match Mem.storev Mint64 m ptr (Vlong (Int64.repr sec)) with
  | Some m' => Mem.storev Mint64 m' (add_byte_offset ptr 8) (Vlong (Int64.repr nsec))
  | None => None
  end.

Inductive enter_sleep time : Clight.state -> SleepRequest -> Prop :=
| ReadDuration sg args ret cc ptr k m s ns :
    read_timespec m ptr = Some (s, ns) -> WorkerDelay.ts_norm s ns ->
    enter_sleep time (syscall "nanosleep" sg args ret cc [ptr; ptr] k m) (sleeping ptr s ns time k).

Inductive SleepWake := DeadlineReached | SignalDelivered (rem_sec rem_ns : Z) | SleepFailed (err : Z).
Inductive wake_sleep p req time m : SleepWake -> Clight.state -> Prop :=
| Expired :
    began req <= time -> deadline req <= time ->
    wake_sleep p req time m DeadlineReached (Returnstate (int_arg 0) (continuation req) m)
| InterruptedBySignal s ns m' m'' :
    began req <= time -> WorkerDelay.ts_norm s ns ->
    (* Remaining time can round up. It cannot leave a gap in the duration
       budget used by the delay_ms partial-correctness proof. *)
    deadline req <= time + WorkerDelay.ts_duration s ns ->
    write_timespec m (timespec_address req) s ns = Some m' -> set_errno p m' 4 = Some m'' ->
    wake_sleep p req time m (SignalDelivered s ns) (Returnstate (int_arg (-1)) (continuation req) m'')
| ErrorBeforeWake err m' :
    began req <= time -> (err = 14 \/ err = 22) -> set_errno p m err = Some m' ->
    wake_sleep p req time m (SleepFailed err) (Returnstate (int_arg (-1)) (continuation req) m').

Definition wake_code wake :=
  match wake with DeadlineReached => 0 | _ => -1 end.
Definition wake_errno wake before :=
  match wake with DeadlineReached => before | SignalDelivered _ _ => Int.repr 4 | SleepFailed err => Int.repr err end.
Definition wake_timespec wake req :=
  match wake with SignalDelivered s ns => (s, ns) | _ => (sec req, nsec req) end.

Theorem sleep_budget_matches_delay_contract p req time m wake st old_errno :
  wake_sleep p req time m wake st ->
  WorkerDelay.sleep_call (wake_code wake) (wake_errno wake old_errno) (sec req) (nsec req)
      (fst (wake_timespec wake req)) (snd (wake_timespec wake req)) (began req) time.
Proof.
  intro W; destruct W; unfold WorkerDelay.sleep_call, deadline in *;
    cbn [wake_code wake_errno wake_timespec fst snd] in *.
  - intuition lia.
  - intuition lia.
  - split; [assumption |]. split; [right; reflexivity |]. split; [lia |].
    intros _ Bad. destruct H0 as [-> | ->]; vm_compute in Bad; discriminate.
Qed.

(* A timer queue layered on the existing production fragment. Ticks do not
   execute C; blocking keeps the program at its actual external Callstate. *)
Record TimedHost := timed_host {
  timed_process_host : Host;
  monotonic_now : Z;
  pending_sleeps : PTree.t SleepRequest
}.
Inductive TimedEvent :=
| Tick | ProcessAction (pid : positive) (action : KernelEvent)
| EnteredSleep (pid : positive) | LeftSleep (pid : positive) (reason : SleepWake).

Section TimerSchedule.
Variable c_transition : Clight.genv -> Clight.state -> Clight.state -> Prop.

Inductive timed_step : TimedHost -> TimedEvent -> TimedHost -> Prop :=
| TickTime m now requests future :
    now < future -> timed_step (timed_host m now requests) Tick (timed_host m future requests)
| ScheduleOrdinary m now requests prod pid next :
    PTree.get pid requests = None ->
    production_fragment_step c_transition m pid prod next ->
    timed_step (timed_host m now requests) (ProcessAction pid prod) (timed_host next now requests)
| ScheduleBegin m now requests pid p s memory req :
    PTree.get pid requests = None -> PTree.get pid (processes m) = Some p -> life p = Running s ->
    import_shared (mapping m) (state_mem s) = Some memory ->
    enter_sleep now (with_mem s memory) req ->
    timed_step (timed_host m now requests) (EnteredSleep pid)
      (timed_host m now (PTree.set pid req requests))
| ScheduleWake m now requests pid p s memory req wake next region :
    PTree.get pid requests = Some req -> PTree.get pid (processes m) = Some p -> life p = Running s ->
    import_shared (mapping m) (state_mem s) = Some memory ->
    wake_sleep p req now memory wake next ->
    export_shared (mapping m) (state_mem next) = Some region ->
    timed_step (timed_host m now requests) (LeftSleep pid wake)
      (timed_host
        (update_life (host (processes m) region (semaphore_set m) (adjustments m)) pid p (Running next))
        now (PTree.remove pid requests)).

Theorem timed_step_monotone m e m' : timed_step m e m' -> monotonic_now m <= monotonic_now m'.
Proof. destruct 1; cbn; lia. Qed.

Theorem cannot_schedule_during_sleep w w' pid req op :
  PTree.get pid (pending_sleeps w) = Some req -> ~ timed_step w (ProcessAction pid op) w'.
Proof. intros Waiting Step; inversion Step; subst; cbn in Waiting; congruence. Qed.

Definition pending_sleeps_live w :=
  forall pid req, PTree.get pid (pending_sleeps w) = Some req ->
  began req <= monotonic_now w /\
  exists p s, PTree.get pid (processes (timed_process_host w)) = Some p /\ life p = Running s.

Lemma initial_timer_queue_live w now : pending_sleeps_live (timed_host w now (PTree.empty _)).
Proof. intros pid req; cbn. rewrite PTree.gempty. discriminate. Qed.

Theorem timed_step_preserves_live_sleepers w e w' :
  timed_step w e w' -> pending_sleeps_live w -> pending_sleeps_live w'.
Proof.
  destruct 1 as [m now requests future Later
                |m now requests op pid next Idle Step
                |m now requests pid p s mem req Idle Lookup Active Import Enter
                |m now requests pid p s mem req wake next region Waiting Lookup Active Import Wake Export];
    intros Live peer ticket Pending; unfold pending_sleeps_live in Live; cbn in *.
  - destruct (Live peer ticket Pending) as [Start Process]; split; [lia | exact Process].
  - destruct (Live peer ticket Pending) as [Start (p & s & Present & Active)].
    split; [exact Start |]. exists p, s; split; [|exact Active].
    destruct Step as (program & Linked & Step).
    eapply schedule_preserves_running_peer; [exact Step | congruence | exact Present | exact Active].
  - destruct (Pos.eq_dec peer pid) as [-> | Other].
    + rewrite PTree.gss in Pending. injection Pending as <-.
      split; [inversion Enter; reflexivity |]. eauto.
    + rewrite PTree.gso in Pending by exact Other. exact (Live peer ticket Pending).
  - assert (peer <> pid) as Other.
    { intro Eq; subst peer; rewrite PTree.grs in Pending; discriminate. }
    rewrite PTree.gro in Pending by exact Other.
    destruct (Live peer ticket Pending) as [Start (p' & s' & Present & Active')].
    split; [exact Start |]. exists p', s'.
    cbn [update_life replace_processes processes]. now rewrite PTree.gso.
Qed.

Lemma shared_snapshot_round_trip region mem ready :
  import_shared region mem = Some ready -> export_shared region ready = Some region.
Proof. apply ProcessCore.shared_snapshot_round_trip. Qed.

Theorem expired_waiter_can_return w pid req p s mem :
  PTree.get pid (pending_sleeps w) = Some req ->
  PTree.get pid (processes (timed_process_host w)) = Some p ->
  life p = Running s ->
  began req <= monotonic_now w -> deadline req <= monotonic_now w ->
  import_shared (mapping (timed_process_host w)) (state_mem s) = Some mem ->
  exists w', timed_step w (LeftSleep pid DeadlineReached) w'.
Proof.
  destruct w as [w now requests]; cbn.
  intros Wait Proc State Beg Expired Import.
  eexists. eapply ScheduleWake; try eassumption.
  - constructor; assumption.
  - cbn [state_mem]. eapply shared_snapshot_round_trip; eassumption.
Qed.

End TimerSchedule.

Definition timed_clight_fragment := timed_step clight_internal_step.
