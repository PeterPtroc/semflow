From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import BufferCheckExecution ProcessCore ProductionBufferAppend ProductionBufferRemove
  ProductionBufferScan ProductionConsumerLog ProductionGetReturn ProductionPoolPath ProductionPutSource
  ProductionTaskImage ProductionTaskLoads ProductionTraceFields.
From SemFlow Require Buffer BufferPut ConfigActors ConfigOwned ConfigTask ConfigTaskRefinement Input.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition queue_image conf tasks m b cap na nb live :=
  Buffer.buffer_ok cap na nb live /\ buffer_words m b cap na nb /\ live_image m b live /\
  Forall (fun j => exists job, task_origin conf tasks j job) live.

Theorem peer_queue_image conf tasks b bytes raw m base peer cap na nb live :
  import_shared (backing b bytes) raw = Some m -> import_shared (backing b bytes) base = Some peer ->
  784 <= Z.of_nat (length bytes) -> queue_image conf tasks m b cap na nb live ->
  queue_image conf tasks peer b cap na nb live.
Proof.
  intros From To Size (Ok & (K & A & B) & Slots & Origins).
  refine (conj Ok (conj _ (conj _ Origins))).
  - repeat split; (eapply peer_load; [exact From|exact To|lia|cbn [size_chunk]; lia|eassumption]).
  - intros i Index. destruct (Slots i Index) as (id & Id & IdLoad & Kind & Value & Owner).
    pose proof (BufferPut.counts_sum _ _ _ _ Ok) as Total. destruct (proj1 Ok) as (Limit & _ & _ & Sum).
    exists id. split; [exact Id|]. unfold slot_pos in *.
    repeat split; (eapply peer_load; [exact From|exact To|lia|cbn [size_chunk]; lia|eassumption]).
Qed.

Lemma keep_queue_image conf tasks b m after cap na nb live :
  queue_image conf tasks m b cap na nb live -> Mem.unchanged_on (fun x z => x = b /\ 0 <= z < 784) m after ->
  queue_image conf tasks after b cap na nb live.
Proof.
  intros (Ok & (K & A & B) & Slots & Origins) Keep. refine (conj Ok (conj _ (conj _ Origins))).
  - repeat split; (eapply Mem.load_unchanged_on; [exact Keep|intros; cbn [size_chunk] in *; split; [reflexivity|lia]|eassumption]).
  - intros i Index. destruct (Slots i Index) as (id & Id & Image). exists id. split; [exact Id|].
    pose proof (BufferPut.counts_sum _ _ _ _ Ok) as Total. destruct (proj1 Ok) as (Limit & _ & _ & Sum).
    eapply keep_task_image; [exact Keep| |exact Image]. unfold slot_pos. intros. split; [reflexivity|lia].
Qed.

Definition queued_task conf tasks r job := Buffer.mk_item (ConfigOwned.id_pointer (ConfigTask.entry_location (Znth r tasks)))
  (lane_bit (Input.task_kind job)) (Int.repr (Input.task_value job)) (Int64.repr (assigned_index (Input.pa_count conf) job)).

Theorem append_queue_image conf tasks b m after cap na nb live r job :
  let lane := lane_bit (Input.task_kind job) in let pa := Input.pa_count conf in
  queue_image conf tasks m b cap na nb live -> 0 <= r < Zlength tasks -> ConfigTaskRefinement.entry_matches pa (Znth r tasks) job ->
  na + nb < cap -> lane_count lane na nb < cap - 1 ->
  appended m b na nb (id_of (Znth r tasks)) lane (Input.task_value job) (assigned_index pa job) after ->
  queue_image conf tasks after b cap (bumped na lane false) (bumped nb lane true) (live ++ [queued_task conf tasks r job]).
Proof.
  intros lane pa (Ok & Words & Slots & Origins) Index Matches Room Lane Edit.
  destruct (append_effect _ _ _ _ _ _ _ _ _ _ (proj1 Ok) Words Room Lane Edit) as (_ & Updated & New & Keep).
  pose proof (BufferPut.counts_sum _ _ _ _ Ok) as Total. set (j := queued_task conf tasks r job).
  refine (conj (BufferPut.ok_append _ _ _ _ j Ok I Room Lane) (conj Updated (conj _ _))).
  - intros p Bound. rewrite Zlength_app, Zlength_cons, Zlength_nil in Bound.
    destruct (Z_lt_dec p (Zlength live)) as [Before|Last].
    + rewrite Znth_app1 by lia. destruct (Slots p ltac:(lia)) as (id & Id & Image). exists id. split; [exact Id|].
      eapply keep_task_image; [exact Keep| |exact Image]. unfold slot_pos, away_from, lane_pos.
      intros z Inside. destruct lane; cbn [Buffer.lane_index]; split; right; [right|left|right|left]; lia.
    + assert (p = Zlength live) as -> by lia. rewrite Znth_app2 by lia. rewrite Z.sub_diag, Total.
      change (item_image after b (slot_pos (na + nb)) j). exists (id_of (Znth r tasks)). split; [reflexivity|].
      unfold j, queued_task. cbn [Buffer.item_value Buffer.item_owner Buffer.item_b].
      unfold task_image. rewrite Int.repr_signed, Int64.repr_unsigned. exact New.
  - apply Forall_app. split; [exact Origins|]. constructor; [|constructor]. exists job, r. auto.
Qed.

Theorem remove_queue_image conf tasks ge b n k x synced written after cap na nb live lane i :
  queue_image conf tasks synced b cap na nb live -> get_effect ge b n k x synced written after cap na nb live lane i ->
  (exists job, task_origin conf tasks (Znth i live) job) /\
  queue_image conf tasks after b cap (reduced na lane false) (reduced nb lane true) (remove_Znth i live).
Proof.
  intros (_ & _ & _ & Origins) ((Index & _) & _ & Ok & Words & Slots & _).
  refine (conj (proj1 (Forall_Znth _ _) Origins i Index) (conj Ok (conj Words (conj Slots _)))).
  unfold remove_Znth. apply Forall_app. split; apply Forall_sublist; assumption.
Qed.
