From Coq Require Import Lia List ZArith.
From compcert Require Import AST Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProcessMutex ProductionBufferAppend ProductionBufferRemove
  ProductionConsumerClose ProductionExecution ProductionInitialPool ProductionLockedPool ProductionPoolPath
  ProductionQueuePool ProductionSemop ProductionTraceFields Protocol SysV.
From SemFlow Require Buffer ConfigActors ConfigTask Input SharedInit TraceRecordProof.

Import ListNotations.
Local Open Scope Z_scope.
Local Notation host run t := (host_of (at_state run t)).
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation kind a := (Input.kind (ConfigActors.actor_key a)).

(* At a free mutex, only close broadcasts can have contributed tokens
   beyond the number of tasks. A consumer that takes a real task removes
   one from both quantities. An empty take burns only a broadcast token. *)
Definition flagged m b t := Mem.load Mbool m b (784 + ConfigTask.lane_index t) = Some (Vint Int.one).
Definition balanced m b cap na nb v :=
  empty v = cap - na - nb /\ quota_a v = cap - 1 - na /\ quota_b v = cap - 1 - nb /\
  na <= ready_a v /\ nb <= ready_b v /\
  (na < ready_a v -> flagged m b A) /\ (nb < ready_b v -> flagged m b B).

Definition free_view conf tasks s b sid na nb live i := exists bytes raw m v,
  mapping (host_of s) = backing b bytes /\ import_shared (backing b bytes) raw = Some m /\
  queue_view conf tasks b bytes (Input.capacity conf) na nb live /\
  Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint i) /\
  semaphore_set (host_of s) = Some (sid,v) /\ balanced m b (Input.capacity conf) na nb v.

Lemma initial_free_view conf records tasks s b sid : initial_pool conf records tasks s b sid ->
  free_view conf tasks s b sid 0 0 [] 0.
Proof.
  intros (_ & Sem & _ & bytes & m & Map & Size & Import & Queue & Flags & _).
  exists bytes, m, m, (permits (Input.input_initial conf records)).
  refine (conj Map (conj Import (conj Queue (conj (proj2 (proj2 (Flags m m Import))) (conj Sem _))))).
  unfold balanced. cbn [Input.input_initial initial permits empty quota_a quota_b ready_a ready_b].
  repeat split; lia.
Qed.

Lemma peer_balance m b cap na nb v bytes raw base peer :
  import_shared (backing b bytes) raw = Some m -> import_shared (backing b bytes) base = Some peer ->
  786 <= Z.of_nat (length bytes) -> balanced m b cap na nb v -> balanced peer b cap na nb v.
Proof.
  intros From To Size (E & Qa & Qb & Ra & Rb & Fa & Fb).
  refine (conj E (conj Qa (conj Qb (conj Ra (conj Rb _))))). split; intro More;
    unfold flagged; eapply peer_load; [exact From|exact To| | |apply Fa; exact More|
    exact From|exact To| | |apply Fb; exact More]; cbn [ConfigTask.lane_index size_chunk]; lia.
Qed.

Lemma committed_values run j pid sid batch v :
  semaphore_set (host run j) = Some (sid,v) -> batch_event run j pid sid batch Committed ->
  semaphore_set (host run (S j)) = Some (sid,sum_batch batch v) /\
  checked_batch batch v = Some (sum_batch batch v).
Proof.
  intros Values (_ & before & after & Old & New & Finish & _). rewrite Values in Old. injection Old as <-.
  inversion Finish; subst. match goal with Check : checked_batch _ _ = Some _ |- _ =>
    pose proof (checked_batch_exact _ _ _ Check) as Eq; subst after; auto end.
Qed.

Definition admission_batch op := match op with
  | PutOn side => begin_put_batch (if side then B else A)
  | GetFor a => begin_get_batch (kind a)
  | LogAt _ => lock_batch
  end.

Theorem committed_admission op m b cap na nb v :
  balanced m b cap na nb v -> set_in_range v ->
  checked_batch (admission_batch op) v = Some (sum_batch (admission_batch op) v) ->
  (forall i, op = LogAt i -> 0 <= i < TraceRecordProof.trace_cap /\
    Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint i)) -> admitted_access op m b cap na nb.
Proof.
  intros (E & Qa & Qb & Ra & Rb & Fa & Fb) Bounds Check Log.
  pose proof (bounded_set_nonnegative _ (checked_batch_range _ _ _ Check Bounds)) as Range.
  destruct op as [i|lane|a]; [exact (Log i eq_refl)| |].
  - destruct lane; cbn in Range; cbn [admitted_access lane_count]; unfold nonnegative in Range; cbn in Range; lia.
  - cbn [admission_batch] in Range. cbn [admitted_access]. unfold closed_load. destruct (kind a); cbn [lane_bit lane_count];
      intros Zero; [apply Fa|apply Fb]; unfold nonnegative in Range; cbn in Range; lia.
Qed.

Theorem free_view_access conf tasks run j pid b sid na nb live i op owner :
  free_view conf tasks (at_state run j) b sid na nb live i -> mutex_refines (host run j) sid owner ->
  batch_event run j pid sid (admission_batch op) Committed ->
  (forall r, op = LogAt r -> r = i /\ 0 <= i < TraceRecordProof.trace_cap) ->
  exists bytes raw m, mapping (host run j) = backing b bytes /\
    queue_view conf tasks b bytes (Input.capacity conf) na nb live /\
    import_shared (backing b bytes) raw = Some m /\ admitted_access op m b (Input.capacity conf) na nb.
Proof.
  intros (bytes & raw & m & v & Map & Import & Queue & Read & Values & Balance)
    (old & Before & Range & _) Event Log. rewrite Values in Before. injection Before as <-.
  exists bytes, raw, m. refine (conj Map (conj Queue (conj Import _))).
  eapply committed_admission; [exact Balance|exact Range|exact (proj2 (committed_values _ _ _ _ _ _ Values Event))|].
  intros r Eq. destruct (Log _ Eq) as [-> Bound]. now split.
Qed.
