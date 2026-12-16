From Coq Require Import List ZArith Lia Strings.String Numbers.DecimalString Sorting.Permutation.
From SemFlow Require Import Protocol Input.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Internal milestones carry monotonic time in nanoseconds. Only the six
   course events have CSV rows. The PID belongs to the actor even for REAP. *)
Inductive Milestone :=
| Spawn | RequestPut (j : Task) | Enqueue (j : Task) (na nb : nat) | PublishPut
| RequestGet | Dequeue (j : Task) (na nb : nat) | ReleaseSlot
| Result (j : Task) (value : Z) | Exit (status : Z) | Reaped (status : Z).
Record Point := point { at_ns : Z; who : ActorKey; pid : Z; event : Milestone }.
Definition nanos ms := 1000000 * ms.

Inductive ordered_times : list Point -> Prop :=
| NoTimes : ordered_times []
| OneTime p : ordered_times [p]
| NextTime p q rest : at_ns p <= at_ns q -> ordered_times (q :: rest) -> ordered_times (p :: q :: rest).
Definition stamp a p t op := point t a p op.

Inductive producer_history (a : ActorKey) (p : Z) (d : Delay) :
  Z -> list Task -> list Point -> Prop :=
| ProducerFinishes earliest exit reap : earliest <= exit ->
    producer_history a p d earliest [] [stamp a p exit (Exit 0); stamp a p reap (Reaped 0)]
| ProducerPutsLast earliest j request put publish na nb exit reap : earliest <= request ->
    producer_history a p d earliest [j]
      [stamp a p request (RequestPut j); stamp a p put (Enqueue j na nb); stamp a p publish PublishPut;
       stamp a p exit (Exit 0); stamp a p reap (Reaped 0)]
| ProducerContinues earliest j j' rest request put publish na nb history :
    earliest <= request -> producer_history a p d (publish + nanos (work_ms d)) (j' :: rest) history ->
    producer_history a p d earliest (j :: j' :: rest)
      (stamp a p request (RequestPut j) :: stamp a p put (Enqueue j na nb) ::
       stamp a p publish PublishPut :: history).

Inductive consumer_history (a : ActorKey) (p : Z) (d : Delay) : Z -> list Point -> Prop :=
| ConsumerFinishes earliest request exit reap : earliest <= request ->
    consumer_history a p d earliest
      [stamp a p request RequestGet; stamp a p exit (Exit 0); stamp a p reap (Reaped 0)]
| ConsumerProcesses earliest j request get release finish na nb history :
    kind a = task_kind j -> earliest <= request -> release + nanos (work_ms d) <= finish ->
    consumer_history a p d finish history ->
    consumer_history a p d earliest
      (stamp a p request RequestGet :: stamp a p get (Dequeue j na nb) :: stamp a p release ReleaseSlot ::
       stamp a p finish (Result j (process_task j)) :: history).

Definition actor_history rs a p timeline :=
  let d := effective_delay rs a in
  exists spawn history,
    filter (fun e => actor_key_eqb (who e) a) timeline = stamp a p spawn Spawn :: history /\
    match role a with
    | Produces => producer_history a p d (spawn + nanos (startup_ms d)) (tasks_for (kind a) (ordinal a) rs) history
    | Consumes => consumer_history a p d (spawn + nanos (startup_ms d)) history
    end.

Record Queues := queues { qa : list Task; qb : list Task }.
Definition pick t q := match t with A => qa q | B => qb q end.
Definition replace t q tape := match t with A => queues tape (qb q) | B => queues (qa q) tape end.
Definition snapshot_ok k q na nb :=
  na = List.length (qa q) /\ nb = List.length (qb q) /\
  Z.of_nat na <= k - 1 /\ Z.of_nat nb <= k - 1 /\ Z.of_nat (na + nb) <= k.
Definition exited_producer a e := who e = a /\ event e = Exit 0.

(* Replay the observed queue updates. Final exit checks use the prefix of
   producer exits, including producers with zero tasks. *)
Definition observation_step conf (past : list Point) q e q' : Prop :=
  match event e with
  | Enqueue j na nb =>
      q' = replace (task_kind j) q (pick (task_kind j) q ++ [j])%list /\
      snapshot_ok (capacity conf) q' na nb
  | Dequeue j na nb =>
      exists rest, pick (task_kind j) q = j :: rest /\ q' = replace (task_kind j) q rest /\
      snapshot_ok (capacity conf) q' na nb
  | Exit _ =>
      q' = q /\ (role (who e) = Consumes -> pick (kind (who e)) q = [] /\
        forall a, actor_exists conf a -> role a = Produces -> kind a = kind (who e) ->
          Exists (exited_producer a) past)
  | _ => q' = q
  end.
Inductive replay (conf : Configuration) : list Point -> Queues -> Prop :=
| ReplayEmpty : replay conf [] (queues [] [])
| ReplayNext past e q q' : replay conf past q -> observation_step conf past q e q' ->
    replay conf (past ++ [e])%list q'.

Definition results timeline :=
  fold_right (fun e rest => match event e with Result j _ => j :: rest | _ => rest end) [] timeline.
Definition normal_timeline conf rs timeline :=
  ordered_times timeline /\ replay conf timeline (queues [] []) /\ Permutation (results timeline) (tasks rs) /\
  (forall e, In e timeline -> actor_exists conf (who e)) /\
  exists pid_for : ActorKey -> Z,
    (forall a, actor_exists conf a -> 0 < pid_for a /\ actor_history rs a (pid_for a) timeline) /\
    (forall a b, actor_exists conf a -> actor_exists conf b -> pid_for a = pid_for b -> a = b).

Definition decimal_text z := NilZero.string_of_int (Z.to_int z).
Definition csv_header := "seq,event,actor,pid,id,type,na,nb,value".
Definition unused := "-".
Definition csv_fields (e : Point) : option (string * (string * string * string * string * string)) :=
  match event e with
  | RequestPut j => Some ("REQ_PUT", (decimal_text (task_id j), type_name (task_kind j), unused, unused, unused))
  | RequestGet => Some ("REQ_GET", (unused, type_name (kind (who e)), unused, unused, unused))
  | Enqueue j na nb => Some ("PUT", (decimal_text (task_id j), type_name (task_kind j),
                                   decimal_text (Z.of_nat na), decimal_text (Z.of_nat nb), unused))
  | Dequeue j na nb => Some ("GET", (decimal_text (task_id j), type_name (task_kind j),
                                   decimal_text (Z.of_nat na), decimal_text (Z.of_nat nb), unused))
  | Result j v => Some ("DONE", (decimal_text (task_id j), type_name (task_kind j), unused, unused, decimal_text v))
  | Reaped status => Some ("REAP", (unused, unused, unused, unused, decimal_text status))
  | _ => None
  end.
Definition csv_row seq e : option (list string) :=
  match csv_fields e with
  | None => None
  | Some (name, (id, ty, na, nb, value)) =>
      Some [decimal_text (Z.of_nat seq); name; actor_name (who e); decimal_text (pid e); id; ty; na; nb; value]
  end.
Fixpoint csv_rows seq timeline : list (list string) :=
  match timeline with
  | [] => []
  | e :: tail =>
      match csv_row seq e with
      | Some row => row :: csv_rows (S seq) tail
      | None => csv_rows seq tail
      end
  end.
(* Course acceptance allows file lines to be physically permuted. The header
   stays first. Fields in this alphabet need no quoting. *)
Definition correct_csv conf rs timeline header rows := normal_timeline conf rs timeline /\
  header = csv_header /\ Permutation rows (csv_rows 1 timeline).

Theorem csv_nine_fields seq timeline : Forall (fun row => List.length row = 9%nat) (csv_rows seq timeline).
Proof.
  revert seq; induction timeline as [|e tail IH]; intro seq; cbn [csv_rows]; [constructor |].
  unfold csv_row, csv_fields; destruct (event e); cbn; try apply IH;
    (constructor; [reflexivity | apply IH]).
Qed.

Theorem producer_trace_rows a p d earliest jobs history :
  producer_history a p d earliest jobs history ->
  forall seq, List.length (csv_rows seq history) = (2 * List.length jobs + 1)%nat.
Proof.
  intro H; induction H; intro seq.
  - reflexivity.
  - reflexivity.
  - change ((2 + List.length (csv_rows (S (S seq)) history)) =
            (2 * S (List.length (j' :: rest)) + 1))%nat.
    rewrite IHproducer_history; lia.
Qed.

Theorem consumer_trace_rows a p d earliest history : consumer_history a p d earliest history ->
  forall seq, List.length (csv_rows seq history) = (3 * List.length (results history) + 2)%nat.
Proof.
  intro H; induction H; intro seq.
  - reflexivity.
  - change ((3 + List.length (csv_rows (S (S (S seq))) history)) =
            (3 * S (List.length (results history)) + 2))%nat.
    rewrite IHconsumer_history; lia.
Qed.

(* Exact row counts for the finite completed event accounting. The link to the
   concrete logging sites is a separate proof obligation. *)
Definition event_count (task_count producers consumers : nat) :=
  (5 * task_count + producers + 2 * consumers)%nat.
Theorem course_trace_capacity task_count producers consumers :
  (task_count <= 100)%nat -> (producers <= 16)%nat -> (consumers <= 16)%nat ->
  (event_count task_count producers consumers <= 548)%nat.
Proof. unfold event_count; lia. Qed.

(* These predicates state outcome obligations. Their input is an observation of
   a completed process run, so they do not supply a C execution semantics. *)
Inductive ResourceKind := ChildProcess | SemaphoreSet | SharedMapping | FileHandle | HeapAllocation.
Record Resource := resource {
  resource_kind : ResourceKind;
  acquisition_id : nat
}.
Record Outcome := outcome {
  status : Z;
  input_before : list Ascii.ascii;
  input_after : list Ascii.ascii;
  output_before : option (list Ascii.ascii);
  output_after : option (list Ascii.ascii);
  acquired : list Resource;
  outstanding : list Resource
}.
Definition is_child_or_ipc r :=
  resource_kind r = ChildProcess \/ resource_kind r = SemaphoreSet \/ resource_kind r = SharedMapping.
Definition invalid_input_outcome o :=
  status o <> 0 /\ input_before o = input_after o /\ output_before o = output_after o /\
  (forall r, In r (acquired o) -> ~ is_child_or_ipc r) /\ outstanding o = [].
Definition recoverable_failure_outcome (cleanup_succeeds : Prop) o :=
  status o <> 0 /\ input_before o = input_after o /\ (cleanup_succeeds -> outstanding o = []).
