From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From VST.veric Require Import juicy_mem.
From compcert Require Import Clight Integers Maps Memory Values.
From SemFlow Require Import ProcessCore ProductionConsumerRecord ProductionExecution ProductionIntervalPool
  ProductionProducerRecord ProductionPublicImage ProductionQueueImage ProductionRunningTrace ProductionTraceFields
  ProductionTraceProjection ProductionTraceRecord ProductionTraceRelease ProductionWorkerDispatch TraceRecordProof.
From SemFlow Require ConfigOwned ConfigTask ProductionDiagnostics ProgramLink.

#[local] Existing Instance ConfigTask.entry_default.
Local Open Scope Z_scope.
Local Notation linux := ProductionDiagnostics.linux_integration.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition projected_write program run t event pid b cfg i tasks id index final :=
  let j := public_pool program b cfg tasks in let actor := actor_at cfg i in
  exists bytes next, (t < event)%nat /\ visible_mapping (at_state run t) (Some pid) = backing b bytes /\
    mapping (host_of (at_state run (S event))) = backing b next /\ length next = length bytes /\
    forall common, projected_state j b bytes b common (at_state run t) ->
      public_interval program b cfg tasks run t (S event) ->
      exists updated, projected_state j b next b updated (at_state run (S event)) /\
        trace_effect b index actor id common updated /\ Mem.load Mint32 updated b 788 = Some (vint (index+1)) /\
        Mem.unchanged_on (outside_record b index) common updated /\ Mem.inject (j pid) (m_dry final) updated /\
        (forall conf cap na nb live, queue_image conf tasks common b cap na nb live ->
          queue_image conf tasks updated b cap na nb live).

Definition projected_row program run event pid b cfg i tasks id index final :=
  0 <= index < trace_cap /\ trace_publication run event pid b index final /\
  row_write run event pid b index (actor_at cfg i) id final /\
  exists t, projected_write program run t event pid b cfg i tasks id index final.

Theorem public_row_at points program call run t event pid b cfg i tasks id index final :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  0 <= index < trace_cap -> row_write_at run t event pid b index (actor_at cfg i) id final ->
  (forall w, running_value (public_pool program b cfg tasks) w id id) ->
  projected_write program run t event pid b cfg i tasks id index final.
Proof.
  intros Linked Exec Space Row Id.
  destruct (published_row_at _ _ _ _ _ _ _ _ _ _ _ _ Linked Exec Row Space) as (bytes & next & Time & Map & View & Len & Step).
  exists bytes, next. refine (conj Time (conj Map (conj View (conj Len _)))).
  intros common Start Interval.
  assert (At : forall p, public_pool program b cfg tasks p b <> None) by
    (intro p; unfold public_pool; rewrite public_backing; discriminate).
  destruct (Step _ _ _ _ _ At Start (public_projection _ _ _ _ _ _ _ Interval) (public_actor _ _ _ _ _ _) (Id _))
    as (updated & State & Effect & Count & Kept & Inj & Queue).
  exists updated. refine (conj State (conj Effect (conj Count (conj Kept (conj Inj _))))). intros. now apply Queue.
Qed.

Theorem public_row points program call run event pid b cfg i tasks id index final :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  0 <= index < trace_cap -> trace_publication run event pid b index final ->
  row_write run event pid b index (actor_at cfg i) id final ->
  (forall w, running_value (public_pool program b cfg tasks) w id id) ->
  projected_row program run event pid b cfg i tasks id index final.
Proof.
  intros Linked Exec Space Publish Row Id. refine (conj Space (conj Publish (conj Row _))).
  destruct Row as (t & Write). exists t. eapply public_row_at; eassumption.
Qed.

Definition task_text tasks r := ConfigOwned.id_pointer (ConfigTask.entry_location (Znth r tasks)).

Theorem public_producer_row points program call run pid b cfg i tasks conf event op :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  producer_row run pid b cfg i tasks conf event op ->
  exists r index final, 0 <= r < Zlength tasks /\
    projected_row program run event pid b cfg i tasks (task_text tasks r) index final.
Proof.
  intros Linked Exec (r & job & put & index & final & na & nb & Range & _ & _ & _ & Space & _ & _ & Publish & Row & _).
  exists r, index, final. split; [exact Range|]. eapply public_row; [exact Linked|exact Exec|exact Space|exact Publish|exact Row|].
  intro w. now apply public_text.
Qed.

Theorem public_consumer_row points program call run pid b cfg i a tasks conf event op :
  ProgramLink.linked = Some program -> execution program (linux points) call run ->
  consumer_row run pid b cfg i a tasks conf event op ->
  exists id index final,
    ((exists dash, dash_symbol program = Some dash /\ id = Vptr dash Ptrofs.zero) \/
     (exists r, 0 <= r < Zlength tasks /\ id = task_text tasks r)) /\
    projected_row program run event pid b cfg i tasks id index final.
Proof.
  intros Linked Exec (index & final & na & nb & Cases).
  destruct Cases as [(_ & code & dash & Found & Dash & Space & _ & _ & Publish & Row & _)|
    (r & job & x & Range & _ & _ & [(_ & Slot)|(_ & Slot)])].
  - rewrite Linked in Found. injection Found as <-.
    exists (Vptr dash Ptrofs.zero), index, final. split; [left; exists dash; now split|].
    eapply public_row; [exact Linked|exact Exec|exact Space|exact Publish|exact Row|].
    intro w. apply public_pointer, public_member. right. now left.
  - destruct Slot as (code & dash & Found & Dash & Space & _ & _ & Publish & Row & _).
    exists (task_text tasks r), index, final. split; [right; exists r; now split|].
    eapply public_row; [exact Linked|exact Exec|exact Space|exact Publish|exact Row|]. intro w. now apply public_text.
  - destruct Slot as (code & dash & Found & Dash & Space & _ & _ & Publish & Row & _).
    exists (task_text tasks r), index, final. split; [right; exists r; now split|].
    eapply public_row; [exact Linked|exact Exec|exact Space|exact Publish|exact Row|]. intro w. now apply public_text.
Qed.
