From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionAdmission ProductionBufferAppend
  ProductionBufferRemove ProductionExecution ProductionPoolPath ProductionQueuePool ProductionSemop
  ProductionTraceFields Protocol SysV.
From SemFlow Require Buffer ConfigTask Input TraceRecordProof.
Local Open Scope Z_scope.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition flags_kept m b next := forall t, flagged m b t -> flagged next b t.

Lemma peer_flags m b bytes raw base peer :
  import_shared (backing b bytes) raw = Some m -> import_shared (backing b bytes) base = Some peer ->
  786 <= Z.of_nat (length bytes) -> flags_kept m b peer.
Proof.
  intros From To Size t Read. unfold flagged in *. eapply peer_load; [exact From|exact To| | |exact Read];
    destruct t; cbn [ConfigTask.lane_index size_chunk]; lia.
Qed.

(* Counts refer to the free states on either side of the critical section.
   A closed consumer releases only the mutex, not a slot or lane quota. *)
Inductive settlement b next na nb : list SemOp -> list SemOp -> Z -> Z -> Prop :=
| put_settled t : settlement b next na nb (begin_put_batch t) (publish_batch t 1)
    (bumped na (lane_bit t) false) (bumped nb (lane_bit t) true)
| get_settled t : settlement b next na nb (begin_get_batch t) (finish_get_batch t)
    (reduced na (lane_bit t) false) (reduced nb (lane_bit t) true)
| empty_settled t : lane_count (lane_bit t) na nb = 0 ->
    settlement b next na nb (begin_get_batch t) unlock_batch na nb
| log_settled : settlement b next na nb lock_batch unlock_batch na nb
| close_settled t n : 0 <= n -> flagged next b t -> settlement b next na nb lock_batch (publish_batch t n) na nb.

Theorem settled_balance m b cap na nb v next acquire release xa xb :
  balanced m b cap na nb v -> flags_kept m b next ->
  set_in_range (sum_batch acquire v) -> settlement b next na nb acquire release xa xb ->
  balanced next b cap xa xb (sum_batch release (sum_batch acquire v)).
Proof.
  intros (E & Qa & Qb & Ra & Rb & Fa & Fb) Keep Bounds Done.
  pose proof (bounded_set_nonnegative _ Bounds) as Range. unfold nonnegative in Range.
  pose proof (fun H => Keep A (Fa H)) as Aflag. pose proof (fun H => Keep B (Fb H)) as Bflag.
  destruct Done as [[]|[]|[] Zero| |[] n Count Closed]; unfold balanced;
    cbn [lane_bit lane_count] in *; unfold bumped, reduced, Buffer.count_delta in *; cbn in Range |- *;
    repeat split; first [lia | intros; assumption | intros; apply Aflag; lia | intros; apply Bflag; lia].
Qed.

Theorem release_free_view conf tasks run first last pid b sid na nb live i acquire release
    xa xb out index bytes raw next owner :
  free_view conf tasks (at_state run first) b sid na nb live i -> mutex_refines (host run first) sid owner ->
  batch_event run first pid sid acquire Committed -> batch_event run last pid sid release Committed ->
  semaphore_set (host run last) = semaphore_set (host run (S first)) ->
  mapping (host run (S last)) = backing b bytes -> import_shared (backing b bytes) raw = Some next ->
  queue_view conf tasks b bytes (Input.capacity conf) xa xb out ->
  Mem.load Mint32 next b 788 = Some (TraceRecordProof.vint index) ->
  (forall old base m, mapping (host run first) = backing b old ->
    import_shared (backing b old) base = Some m -> flags_kept m b next) ->
  settlement b next na nb acquire release xa xb ->
  free_view conf tasks (at_state run (S last)) b sid xa xb out index.
Proof.
  intros (old & base & m & v & Map & Import & _ & _ & Values & Balance)
    (w & Sem & Range & _) Begin End Same View Direct Queue Count Keep Done.
  rewrite Values in Sem. injection Sem as <-.
  destruct (committed_values _ _ _ _ _ _ Values Begin) as (Middle & Check).
  rewrite <- Same in Middle. destruct (committed_values _ _ _ _ _ _ Middle End) as (Final & _).
  exists bytes, raw, next, (sum_batch release (sum_batch acquire v)).
  refine (conj View (conj Direct (conj Queue (conj Count (conj Final _))))).
  eapply settled_balance; [exact Balance|exact (Keep _ _ _ Map Import)|
    exact (checked_batch_range _ _ _ Check Range)|exact Done].
Qed.
