From Coq Require Import Lia List ZArith.
From VST.floyd Require Import proofauto.
From compcert Require Import Integers Memdata Memory Values.
From SemFlow Require Import ProcessCore ProductionAdmission ProductionBalance ProductionBufferAppend
  ProductionBufferRemove ProductionGetReturn ProductionPoolPath ProductionPutSource ProductionQueueImage
  ProductionTaskImage ProductionTaskLoads ProductionTraceFields ProductionTraceProjection ProductionTraceRecord
  SysV TraceRecordProof.
From SemFlow Require Buffer ConfigTask ConfigTaskRefinement Input Protocol TraceRecordWrite.

#[local] Existing Instance ConfigTask.entry_default.
#[local] Existing Instance Buffer.item_default.
Local Open Scope Z_scope.
Local Notation backing b bytes := (Some (shared_view b bytes)).

Definition counted conf tasks b m na nb live i :=
  queue_image conf tasks m b (Input.capacity conf) na nb live /\ Mem.load Mint32 m b 788 = Some (vint i).

Lemma counted_peer conf tasks b m na nb live i bytes raw base peer :
  import_shared (backing b bytes) raw = Some m -> import_shared (backing b bytes) base = Some peer ->
  792 <= Z.of_nat (length bytes) -> counted conf tasks b m na nb live i ->
  counted conf tasks b peer na nb live i /\ flags_kept m b peer.
Proof.
  intros From To Size (Queue & Count). split; [split|].
  - eapply peer_queue_image; [exact From|exact To|lia|exact Queue].
  - eapply peer_load; [exact From|exact To|lia|cbn [size_chunk]; lia|exact Count].
  - eapply peer_flags; [exact From|exact To|lia].
Qed.

Lemma header_frame m b after i :
  Mem.unchanged_on (fun x z => x = b /\ 784 <= z < 792) m after -> Mem.load Mint32 m b 788 = Some (vint i) ->
  Mem.load Mint32 after b 788 = Some (vint i) /\ flags_kept m b after.
Proof.
  intros Keep Read. split.
  - eapply Mem.load_unchanged_on; [exact Keep| |exact Read]. intros. cbn [size_chunk] in *. auto with zarith.
  - intros t Load. unfold flagged in *. eapply Mem.load_unchanged_on; [exact Keep| |exact Load].
    destruct t; cbn [ConfigTask.lane_index size_chunk]; intros; split; [reflexivity|lia|reflexivity|lia].
Qed.

Theorem counted_put conf tasks b m after na nb live i r job :
  let side := lane_bit (Input.task_kind job) in let pa := Input.pa_count conf in
  counted conf tasks b m na nb live i -> 0 <= r < Zlength tasks ->
  ConfigTaskRefinement.entry_matches pa (Znth r tasks) job -> na+nb < Input.capacity conf ->
  lane_count side na nb < Input.capacity conf - 1 ->
  appended m b na nb (id_of (Znth r tasks)) side (Input.task_value job) (assigned_index pa job) after ->
  counted conf tasks b after (bumped na side false) (bumped nb side true) (live ++ [queued_task conf tasks r job]) i /\
  flags_kept m b after.
Proof.
  intros side pa (Queue & Read) Range Match Room Lane Edit.
  pose proof (append_queue_image _ _ _ _ _ _ _ _ _ _ _ Queue Range Match Room Lane Edit) as Updated.
  destruct Queue as (Ok & Words & _).
  destruct (append_effect _ _ _ _ _ _ _ _ _ _ (proj1 Ok) Words Room Lane Edit) as (_ & _ & _ & Keep).
  assert (Header : Mem.unchanged_on (fun x z => x = b /\ 784 <= z < 792) m after).
  { eapply Mem.unchanged_on_implies; [exact Keep|]. intros x z [-> Bounds] Perm.
    destruct (proj1 Ok) as (Cap & Na & Nb & Total). unfold away_from, slot_pos, lane_pos.
    destruct side; cbn [Buffer.lane_index]; lia. }
  destruct (header_frame _ _ _ _ Header Read) as (Count & Flags). exact (conj (conj Updated Count) Flags).
Qed.

Theorem counted_get conf tasks b m after na nb live i ge n k x written side r :
  counted conf tasks b m na nb live i -> x <> b ->
  get_effect ge b n k x m written after (Input.capacity conf) na nb live side r ->
  counted conf tasks b after (reduced na side false) (reduced nb side true) (remove_Znth r live) i /\
  flags_kept m b after.
Proof.
  intros (Queue & Read) Apart Edit.
  destruct (remove_queue_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Queue Edit) as (_ & Updated).
  destruct Edit as (_ & (id & _ & Copy) & _ & _ & _ & Keep & _).
  destruct (task_stores_effect _ _ _ _ _ _ _ _ Copy) as (_ & Private & _).
  assert (Header : Mem.unchanged_on (fun x z => x = b /\ 784 <= z < 792) m after).
  { eapply Mem.unchanged_on_trans; eapply Mem.unchanged_on_implies; [exact Private| |exact Keep|];
      intros y z [-> Bounds] Perm; unfold away_from; lia. }
  destruct (header_frame _ _ _ _ Header Read) as (Count & Flags). exact (conj (conj Updated Count) Flags).
Qed.

Theorem counted_trace conf tasks b m after na nb live i actor id :
  counted conf tasks b m na nb live i -> 0 <= i < trace_cap -> trace_effect b i actor id m after ->
  counted conf tasks b after na nb live (i+1) /\ flags_kept m b after.
Proof.
  intros (Queue & Read) Range Edit. split.
  - split; [exact (trace_queue _ _ _ _ _ _ _ _ _ _ _ _ Range Edit Queue)|].
    destruct Edit as (filled & _ & Store). rewrite (Mem.load_store_same _ _ _ _ _ _ Store). reflexivity.
  - intros t Load. unfold flagged in *. eapply Mem.load_unchanged_on;
      [exact (trace_frame _ _ _ _ _ _ Range Edit)| |exact Load].
    unfold outside_record, TraceRecordWrite.slot_offset. destruct t; cbn [ConfigTask.lane_index size_chunk]; intros; lia.
Qed.

Theorem counted_close conf tasks b m after na nb live i t :
  counted conf tasks b m na nb live i -> Mem.store Mbool m b (784 + ConfigTask.lane_index t) (Vint Int.one) = Some after ->
  counted conf tasks b after na nb live i /\ flags_kept m b after /\ flagged after b t.
Proof.
  intros (Queue & Read) Store.
  assert (SetFlag : flagged after b t) by (unfold flagged; rewrite (Mem.load_store_same _ _ _ _ _ _ Store); reflexivity).
  split; [split|split; [|exact SetFlag]].
  - eapply keep_queue_image; [exact Queue|]. eapply Mem.store_unchanged_on; [exact Store|].
    destruct t; cbn [ConfigTask.lane_index size_chunk]; intros; lia.
  - rewrite (Mem.load_store_other _ _ _ _ _ _ Store); [exact Read|].
    destruct t; cbn [ConfigTask.lane_index size_chunk]; lia.
  - intros u Load. destruct t,u; try exact SetFlag; unfold flagged;
      rewrite (Mem.load_store_other _ _ _ _ _ _ Store); try exact Load; cbn [ConfigTask.lane_index size_chunk]; lia.
Qed.
