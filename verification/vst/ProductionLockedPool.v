From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Memdata Memory Values.
From SemFlow Require Import ClightControl ProcessCore ProductionBufferAppend ProductionConsumerBegin
  ProductionConsumerClose ProductionConsumerLog ProductionConsumerRun ProductionConsumerStart ProductionControl
  ProductionExecution ProductionLockedView ProductionPoolPath ProductionProducerBuffer ProductionProducerRecord
  ProductionPutReturn ProductionQueueImage ProductionTraceAcquire ProductionTraceFields ProductionTraceGuard.
From SemFlow Require ConfigActors ConfigTask ConfigTaskRefinement Input SharedInit SharedProjection
  TraceLockedEntry TraceRecordProof.

#[local] Existing Instance ConfigActors.actor_cell_default.
#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).
Local Notation side a := (lane_bit (Input.kind (ConfigActors.actor_key a))).

Inductive access := LogAt (index : Z) | PutOn (lane : bool) | GetFor (a : ConfigActors.ActorCell).

(* The arguments and the control are taken from the process table. The
   index and task bounds exclude aliases introduced by machine arithmetic. *)
Inductive worker_entry conf tasks b cfg : control -> access -> Prop :=
| log_entry k rb ev actor who task code i : 0 <= i <= Int.max_unsigned ->
    worker_entry conf tasks b cfg (TraceLockedEntry.at_trace_count_guard k rb ev actor who task code b i) (LogAt i)
| put_entry k te j job : 0 <= j < Zlength tasks ->
    ConfigTaskRefinement.entry_matches (Input.pa_count conf) (Znth j tasks) job ->
    worker_entry conf tasks b cfg (buffer_entry k te b cfg j) (PutOn (lane_bit (Input.task_kind job)))
| get_entry_point k x te a : worker_entry conf tasks b cfg (get_entry k x te b a) (GetFor a).

Definition admitted_access op m b cap na nb := match op with
  | LogAt i => 0 <= i < TraceRecordProof.trace_cap /\ Mem.load Mint32 m b 788 = Some (TraceRecordProof.vint i)
  | PutOn lane => na + nb < cap /\ lane_count lane na nb < cap - 1
  | GetFor a => lane_count (side a) na nb = 0 -> closed_load b a m
  end.

(* One representative of the current bytes suffices. No quantification over
   private VST snapshots, previous reads, or speculative future writes. *)
Definition locked_pool run stop pid parent ep b cfg conf tasks :=
  forall t c op archived, (t < stop)%nat -> worker_entry conf tasks b cfg c op ->
    current_process (at_state run t) pid = Some (process parent ep (Running (c archived))) ->
    protected_view run pid t stop /\ Mem.range_perm archived b 0 SharedInit.shared_size Cur Freeable /\
    exists bytes raw m cap na nb live, visible_mapping (at_state run t) (Some pid) = backing b bytes /\
      Zlength bytes = SharedInit.shared_size /\ import_shared (backing b bytes) raw = Some m /\
      queue_image conf tasks m b cap na nb live /\ admitted_access op m b cap na nb.

Lemma peer_access op b bytes raw m base peer cap na nb :
  import_shared (backing b bytes) raw = Some m -> import_shared (backing b bytes) base = Some peer ->
  792 <= Z.of_nat (length bytes) -> admitted_access op m b cap na nb -> admitted_access op peer b cap na nb.
Proof.
  intros From To Size. destruct op as [i|lane|a]; cbn [admitted_access].
  - intros (Bound & Read). split; [exact Bound|]. eapply peer_load; [exact From|exact To|lia|cbn [size_chunk]; lia|exact Read].
  - auto.
  - unfold closed_load. intros Read Empty. eapply peer_load; [exact From|exact To| | |exact (Read Empty)];
      destruct (Input.kind (ConfigActors.actor_key a)); cbn [ConfigTask.lane_index size_chunk]; lia.
Qed.

Theorem locked_snapshot run stop pid parent ep b cfg conf tasks t c op base :
  locked_pool run stop pid parent ep b cfg conf tasks -> (t < stop)%nat -> worker_entry conf tasks b cfg c op ->
  at_control pid parent ep b base c (at_state run t) ->
  protected_view run pid t stop /\ exists bytes synced cap na nb live,
    visible_mapping (at_state run t) (Some pid) = backing b bytes /\
    import_shared (backing b bytes) base = Some synced /\ Z.of_nat (length bytes) = 18328 /\
    Mem.range_perm synced b 0 (Zlength bytes) Cur Freeable /\
    queue_image conf tasks synced b cap na nb live /\ admitted_access op synced b cap na nb.
Proof.
  intros Pool Limit Entry (old & current & archived & Found & _ & Visible & Len & Import).
  destruct (Pool t c op archived Limit Entry Found)
    as (Stable & Full & bytes & raw & m & cap & na & nb & live & Map & Size & From & Queue & Permit).
  rewrite Map in Visible. inversion Visible; subst current.
  destruct (SharedProjection.import_new_backing _ _ _ _ _ Len Import) as (synced & Direct & Refresh).
  assert (N : Z.of_nat (length bytes) = 18328) by (rewrite <- Zlength_correct, Size; reflexivity).
  split; [exact Stable|]. exists bytes, synced, cap, na, nb, live. refine (conj Map (conj Direct (conj N (conj _ (conj _ _))))).
  - rewrite Size. intros z Range. eapply Mem.perm_storebytes_1; [exact Refresh|now apply Full].
  - eapply peer_queue_image; [exact From|exact Direct|lia|exact Queue].
  - eapply peer_access; [exact From|exact Direct|lia|exact Permit].
Qed.

Lemma locked_trace run stop pid parent ep b cfg conf tasks read t base k rb ev actor who task code i :
  locked_pool run stop pid parent ep b cfg conf tasks -> (t < stop)%nat -> count_read run read pid b base i ->
  at_control pid parent ep b base (TraceLockedEntry.at_trace_count_guard k rb ev actor who task code b i) (at_state run t) ->
  current_trace_pool run t stop pid b base i.
Proof.
  intros Pool Limit (_ & Range & _) At.
  destruct (locked_snapshot _ _ _ _ _ _ _ _ _ t _ _ _ Pool Limit
    (log_entry _ _ _ _ k rb ev actor who task code i Range) At)
    as (Stable & bytes & synced & cap & na & nb & live & Map & Direct & Size & Full &
        (Ok & (_ & A & B) & _) & Space & Count).
  destruct (proj1 Ok) as (Cap & Na & Nb & _).
  refine (conj Stable (conj Space _)). exists bytes, synced, na, nb.
  refine (conj Map (conj Direct (conj _ (conj Full (conj Count (conj _ (conj _ (conj A B))))))));
    unfold TraceRecordProof.trace_cap in Space; rewrite ?Zlength_correct; lia.
Qed.

Theorem locked_producer run stop pid parent ep b rb cfg i actors tasks conf records :
  locked_pool run stop pid parent ep b cfg conf tasks ->
  producer_guard_invariant run stop pid parent ep b rb cfg i actors tasks conf records /\
  producer_buffer_invariant run stop pid parent ep b rb cfg i actors tasks conf records.
Proof.
  intro Pool. split.
  - intros t base j job k sid index lock read put J Match Job Owner Lane Caller Times Limit Lock Read Snapshot Load At.
    unfold producer_guard in At. eapply locked_trace; [exact Pool|exact Limit|exact Read|exact At].
  - intros t base j job k te sid begin J Match Job Owner Lane Time Lock Snapshot Load At.
    destruct (locked_snapshot _ _ _ _ _ _ _ _ _ t _ _ _ Pool (proj2 Time)
      (put_entry _ _ _ _ k te j job J Match) At)
      as (Stable & bytes & synced & cap & na & nb & live & Map & Direct & Size & Full & (Ok & Words & _) & Room).
    split; [exact Stable|]. exists bytes, synced, cap, na, nb.
    refine (conj Map (conj Direct (conj _ (conj (proj1 Ok) (conj Words Room))))). lia.
Qed.

Theorem locked_consumer call run ep b k ve rb cfg reaped actors tasks i child stop conf :
  locked_pool run stop child (Some (root_pid call)) ep b cfg conf tasks ->
  consumer_invariants call run ep b k ve rb cfg reaped actors tasks i child stop conf.
Proof.
  intros Pool te x Regs Apart. split.
  - intros lock read t base sid index Times Limit Lock Read Snapshot Load At.
    unfold ProductionConsumerRequest.request_guard, logged_guard in At.
    eapply locked_trace; [exact Pool|exact Limit|exact Read|exact At].
  - intro sid. split.
    + intros read t base index cont task ev result Times Event Caller Read Snapshot Load At.
      eapply locked_trace; [exact Pool|exact (proj2 Times)|exact Read|exact At].
    + intros begin t base regs Times Lock (_ & _ & _ & At).
      destruct (locked_snapshot _ _ _ _ _ _ _ _ _ t _ _ _ Pool (proj2 Times)
        (get_entry_point _ _ _ _ _ x regs (Znth i actors)) At)
        as (Stable & bytes & synced & cap & na & nb & live & Map & Direct & Size & Full &
            (Ok & Words & Slots & Origins) & Closed).
      split; [exact Stable|]. exists bytes, synced, cap, na, nb, live.
      refine (conj Map (conj Direct (conj _ (conj Ok (conj Words (conj Slots (conj Origins Closed))))))). lia.
Qed.
